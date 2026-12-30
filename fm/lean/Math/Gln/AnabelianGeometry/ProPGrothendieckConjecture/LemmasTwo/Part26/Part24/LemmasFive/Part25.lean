import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Coinduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition LayerProPTower)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {G G' A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [AddCommGroup A] [TopologicalSpace A]
omit [IsTopologicalGroup G] in
theorem xa_tr (π : G →* G') (cπ : Continuous π) (sπ : Function.Surjective π) (W' : Subgroup G') [W'.FiniteIndex] [(W'.comap π).FiniteIndex] (o : IsOpen (W' : Set G')) (l' : W' →* Multiplicative A) (c : Continuous l') (g : G) :
    (l'.comp (π.subgroupComap W')).transfer g = l'.transfer (π g) := by
  obtain ⟨h1, h2⟩ := SO.V.gc_of o c ⟨Quotient.out, Quotient.out_eq⟩
  let f : G ⧸ W'.comap π → G' ⧸ W' := Quotient.map' π fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa using h
  have fm : ∀ a : G, f (a : G ⧸ W'.comap π) = (π a : G' ⧸ W') := fun _ => rfl
  have fb : Function.Bijective f := ⟨fun a b => QuotientGroup.induction_on a fun a => QuotientGroup.induction_on b fun b h => by
    rw [fm, fm, QuotientGroup.eq] at h
    exact QuotientGroup.eq.2 (by simpa using h), fun q => QuotientGroup.induction_on q fun b => let ⟨a, e⟩ := sπ b; ⟨a, e ▸ fm a⟩⟩
  have fe : ∀ (a : G) q, f (a • q) = π a • f q := fun a q => QuotientGroup.induction_on q fun b => by
    rw [MulAction.Quotient.smul_mk, fm, fm, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul, map_mul]
  refine toAdd.injective ?_
  rw [SO.V.IsCoinducedCocycle.tr (y := fun a q => (l' (SO.V.ka ⟨Quotient.out, Quotient.out_eq⟩ (π a) (f q))).toAdd) ⟨fun q => (h1.1 (f q)).comp cπ, fun a b q => by
      simp only [map_mul, fe, map_inv]
      exact h1.2 _ _ _⟩ (fun w => (h2 ⟨π w, w.2⟩).trans (by rw [fm, map_one]; rfl)) g, h1.tr h2 (π g)]
  exact finsum_comp (g := fun q' => toAdd (l' (SO.V.ka ⟨Quotient.out, Quotient.out_eq⟩ (π g) q'))) f fb
end
section
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {U : OpenSubgroup X.P} (s : LayerProPTower X U.toSubgroup)
def layersCorrespond (O : Subgroup X.P) (O' : Subgroup s.Y.Q) : Prop := O ≤ U.toSubgroup ∧ ∀ u : U.toSubgroup, u.1 ∈ O ↔ s.r u ∈ O'
variable {s} {O : Subgroup X.P} {O' : Subgroup s.Y.Q}
theorem mem_kernel_iff_tower_map_eq_one {u : U.toSubgroup} : u.1 ∈ ProPQuotientKernel p U.toSubgroup ↔ s.r u = 1 := by
  rw [← s.ok.2.2.1]
  exact ⟨fun ⟨w, a, e⟩ => Subtype.ext e ▸ a, fun a => ⟨u, a, rfl⟩⟩
theorem layersCorrespond_top : layersCorrespond s U.toSubgroup ⊤ := ⟨le_rfl, fun u => ⟨fun _ => trivial, fun _ => u.2⟩⟩
theorem layersCorrespond_map (k : ProPQuotientKernel p U.toSubgroup ≤ O) (l : O ≤ U.toSubgroup) : layersCorrespond s O ((O.subgroupOf U.toSubgroup).map s.r) :=
  ⟨l, fun u => ⟨fun m => ⟨u, m, rfl⟩, fun ⟨w, m, e⟩ => by
    have : (w⁻¹ * u).1 ∈ O := k (mem_kernel_iff_tower_map_eq_one.2 (by rw [map_mul, map_inv, e, inv_mul_cancel]))
    simpa using mul_mem (show w.1 ∈ O from m) this⟩⟩
variable (s O') in
theorem layersCorrespond_comap : layersCorrespond s ((O'.comap s.r).map U.toSubgroup.subtype) O' :=
  ⟨Subgroup.map_subtype_le _, fun u => ⟨fun ⟨_, m, e⟩ => Subtype.ext e ▸ m, fun m => ⟨u, m, rfl⟩⟩⟩
variable (h : layersCorrespond s O O')
include h
theorem layersCorrespond.kn : ProPQuotientKernel p U.toSubgroup ≤ O := fun d m => by
  have u : d ∈ U.toSubgroup := by rw [← s.ok.2.2.1] at m; exact Subgroup.map_subtype_le _ m
  exact (h.2 ⟨d, u⟩).2 (((mem_kernel_iff_tower_map_eq_one (u := ⟨d, u⟩)).1 m).symm ▸ one_mem _)
def layersCorrespond.φ : O →* O' := (s.r.comp (Subgroup.inclusion h.1)).codRestrict O' fun d => (h.2 _).1 d.2
theorem layersCorrespond.sur : Function.Surjective h.φ := fun d' => let ⟨u, e⟩ := s.ok.2.1 d'.1; ⟨⟨u.1, (h.2 u).2 (e ▸ d'.2)⟩, Subtype.ext e⟩
theorem layersCorrespond.con : Continuous h.φ := (s.ok.1.comp (continuous_inclusion h.1)).subtype_mk _
theorem layersCorrespond.eq (d : O) (a : s.T.KK) : s.ι (s.T.af (h.φ d).1 a) = X.T.af d.1 (s.ι a) := s.ok.2.2.2.2.1 _ a
theorem layersCorrespond.mf {a : s.T.KK} : a ∈ fx (Qb p) s.T.af O' ↔ s.ι a ∈ fx (Qb p) X.T.af O := by
  rw [tower_mem_fixedField_iff, tower_mem_fixedField_iff]
  exact ⟨fun k d m => by rw [← h.eq ⟨d, m⟩, k _ (h.φ ⟨d, m⟩).2], fun k d' m => by
    obtain ⟨d, e⟩ := h.sur ⟨d', m⟩
    exact s.ι.toRingHom.injective ((congrArg (fun z : O' => s.ι (s.T.af z.1 a)) e).symm.trans ((h.eq d a).trans (k d.1 d.2)))⟩
theorem layersCorrespond.rg {a : X.T.KK} (m : a ∈ fx (Qb p) X.T.af O) : ∃ a' ∈ fx (Qb p) s.T.af O', s.ι a' = a := by
  obtain ⟨a', rfl⟩ := s.ok.2.2.2.1.ge ((tower_mem_fixedField_iff X.T _ a).2 fun d k => (tower_mem_fixedField_iff X.T _ a).1 m d (h.kn k))
  exact ⟨a', h.mf.2 m, rfl⟩
theorem layersCorrespond.ker {d : O} : h.φ d = 1 ↔ d.1 ∈ ProPQuotientKernel p U.toSubgroup := (Subtype.ext_iff.trans (mem_kernel_iff_tower_map_eq_one (u := ⟨d.1, h.1 d.2⟩)).symm)
theorem layersCorrespond.dn (cO : IsClosed (O : Set X.P)) {e : O →* Multiplicative ℤ_[p]} (ce : Continuous e) (k : ∀ d : O, d.1 ∈ ProPQuotientKernel p U.toSubgroup → e d = 1) : ∃ e' : O' →* Multiplicative ℤ_[p], Continuous e' ∧ e = e'.comp h.φ := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 cO.isCompact
  have q := h.φ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h.sur) ⟨e, fun d m => k d (h.ker.1 m)⟩
  exact ⟨_, (h.con.isClosedMap.isQuotientMap h.con h.sur).continuous_iff.2 (ce.congr fun u => (q u).symm), MonoidHom.ext fun d => (q d).symm⟩
variable {ζ : ℕ → Qb p} {e' : O' →* Multiplicative ℤ_[p]} {m : ℕ}
theorem layersCorrespond.km {y : s.T.KK} : Km X.T ζ (e'.comp h.φ) m (s.ι y) ↔ Km s.T ζ e' m y :=
  ⟨fun a => ⟨fun o => a.1 (by rw [o, map_zero]), fun d' => by
    obtain ⟨d, rfl⟩ := h.sur d'
    exact s.ι.toRingHom.injective ((h.eq d y).trans ((a.2 d).trans (map_smul s.ι _ _).symm))⟩,
  fun a => ⟨fun o => a.1 (s.ι.toRingHom.injective (o.trans (map_zero _).symm)), fun d => by
    rw [← h.eq, a.2, map_smul]; rfl⟩⟩
theorem layersCorrespond.ky (z : IsPrimitiveRoot (ζ m) (p ^ m)) {y : X.T.KK} (a : Km X.T ζ (e'.comp h.φ) m y) : ∃ y', s.ι y' = y ∧ Km s.T ζ e' m y' := by
  obtain ⟨y', rfl⟩ := s.ok.2.2.2.1.ge ((tower_mem_fixedField_iff X.T _ y).2 fun d k => by
    have := a.2 ⟨d, h.kn k⟩
    rwa [MonoidHom.comp_apply, h.ker.2 k, map_one, toAdd_one, (CurveTowers.F.g2_c1 z _).2 (dvd_zero _), one_smul] at this)
  exact ⟨y', rfl, h.km.1 a⟩
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
