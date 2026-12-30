import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistenceConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open Function

namespace Layers.Riemann
open AbsoluteGrothendieck

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem image_closure_zpowers {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] (f : G →* H) (hf : Continuous f) (x : G) :
    f '' (Subgroup.zpowers x).topologicalClosure = (Subgroup.zpowers (f x)).topologicalClosure := by
  rw [Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe,
    ← hf.isClosedMap.closure_image_eq_of_continuous hf, ← MonoidHom.map_zpowers, Subgroup.coe_map]

variable [T2Space G] [TotallyDisconnectedSpace G]

theorem generators_commute {Q : Type} [Group Q] {g n : ℕ} {a b : Fin g → Q} {c : Fin n → Q}
    (h : surfaceWord a b c = 1) (hgn : 2 * g + n ≤ 2) (i j : Fin g ⊕ Fin g ⊕ Fin n) :
    Commute (Sum.elim a (Sum.elim b c) i) (Sum.elim a (Sum.elim b c) j) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ : g = 1 ∧ n = 0 ∨ g = 0 ∧ (n = 0 ∨ n = 1 ∨ n = 2) := by
    omega
  all_goals revert i j
  · have : Commute (a 0) (b 0) := by
      simpa [surfaceWord, mul_inv_eq_iff_eq_mul, commute_iff_eq] using h
    simp [this, this.symm]
  · simp
  · simp
  · have : c 0 = (c 1)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [surfaceWord] using h)
    simp [Fin.forall_fin_two, this]

theorem map_surfaceWord {P Q : Type} [Group P] [Group Q] (f : P →* Q) {g n : ℕ} (a b : Fin g → P)
    (c : Fin n → P) : f (surfaceWord a b c) = surfaceWord (f ∘ a) (f ∘ b) (f ∘ c) := by
  simp [surfaceWord, map_list_prod, comp_def]

theorem mul_comm_of_not_hyperbolic {g n : ℕ} {a b : Fin g → G} {c : Fin n → G}
    (h : IsSurfacePresentation a b c) (hgn : 2 * g + n ≤ 2) (x y : G) : x * y = y * x := by
  refine inv_mul_eq_one.1 (PuncturedLineGroup.LineFundamentalGroup.as_one _ fun N _ hN => QuotientGroup.eq.1 ?_)
  have := N.quotient_finite_of_isOpen hN
  have := QuotientGroup.discreteTopology hN
  let q := QuotientGroup.mk' N
  have hq : surfaceWord (q ∘ a) (q ∘ b) (q ∘ c) = 1 := by rw [← map_surfaceWord, h.1, map_one]
  let s := Sum.elim (q ∘ a) (Sum.elim (q ∘ b) (q ∘ c))
  have key (H : Subgroup (G ⧸ N)) (hH : ∀ i, s i ∈ H) (z : G) : q z ∈ H := by
    obtain ⟨f, ⟨hf, ha, hb, hc⟩, -⟩ := h.2 H (fun i => ⟨_, hH (.inl i)⟩)
      (fun i => ⟨_, hH (.inr (.inl i))⟩) (fun i => ⟨_, hH (.inr (.inr i))⟩)
      (Subtype.ext ((map_surfaceWord H.subtype ..).trans hq))
    have : H.subtype.comp f = q := (h.2 _ _ _ _ hq).unique
      ⟨hf.comp H.subtype, congrArg (H.subtype ∘ ·) ha, congrArg (H.subtype ∘ ·) hb,
        congrArg (H.subtype ∘ ·) hc⟩
      ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, rfl, rfl, rfl⟩
    exact this ▸ (f z).2
  have central (u) (hu : ∀ i, Commute (s i) u) (z) : Commute (q z) u :=
    Subgroup.mem_centralizer_singleton_iff.1
      (key _ (fun i => Subgroup.mem_centralizer_singleton_iff.2 (hu i)) z)
  exact central (q y) (fun i => (central _ (generators_commute hq hgn · i) y).symm) x

theorem image_decomposition {M Ω Ω' : Type} [Field M] [Field Ω] [Field Ω'] [Algebra M Ω]
    [Algebra M Ω'] (e : Ω ≃ₐ[M] Ω') {O : ValuationSubring Ω} {O' : ValuationSubring Ω'}
    (h : ∀ z, z ∈ O ↔ e z ∈ O') :
    e.autCongr '' {δ | ∀ z, z ∈ O ↔ δ z ∈ O} = {δ | ∀ z, z ∈ O' ↔ δ z ∈ O'} := by
  refine Set.ext (e.autCongr.surjective.forall.2 fun δ => ?_)
  rw [e.autCongr.injective.mem_set_image]
  exact .trans (by simp [h]) e.surjective.forall.symm

theorem exists_presentation {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M]
    [Algebra k M] [Field Ω] [IsAlgClosed Ω] [Algebra M Ω] (halg : Algebra.IsAlgebraic M Ω)
    {g n : ℕ} (hg : ProPGrothendieck.IsFunctionFieldOfGenus k M g) {p : Fin n → ResiduesAndForms.C.Res.Place k M} (hp : Injective p)
    (ρ : (Ω ≃ₐ[M] Ω) →* G) (hc : Continuous ρ) (hs : Surjective ρ)
    (hker : ∀ N : Subgroup (Ω ≃ₐ[M] Ω), IsClosed (N : Set (Ω ≃ₐ[M] Ω)) →
      (ρ.ker ≤ N ↔ ∀ V O δ, V ∉ Set.range p → CurveSurfaceGroup.Ine V O δ → δ ∈ N)) :
    ∃ (a b : Fin g → G) (c : Fin n → G), IsSurfacePresentation a b c ∧ ∀ i (I : Set G),
      (∃ O : ValuationSubring Ω, O.comap (algebraMap M Ω) = (p i).1 ∧
        I = ρ '' {δ | ∀ z, z ∈ O ↔ δ z ∈ O}) ↔
      ∃ d, I = (Subgroup.zpowers (d * c i * d⁻¹)).topologicalClosure := by
  classical
  obtain ⟨_, _, _, rfl⟩ := hg
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosure M Ω := ⟨inferInstance, halg⟩
  have : IsGalois M Ω := {}
  let e := IsAlgClosure.equiv M (AlgebraicClosure M) Ω
  let π := ρ.comp e.autCongr.toMonoidHom
  have hπ : Continuous π := hc.comp (CurveSurfaceGroup.continuous_autCongr₂ e)
  have curve : CurveGroupType.IsUnramifiedOutsideGroup (Finset.univ.image p) π := by
    refine ⟨hπ, hs.comp e.autCongr.surjective, fun γ => ⟨fun h N _ hN hI => ?_, fun h => ?_⟩⟩
    · rw [← e.autCongr.symm_apply_apply γ]
      exact (hker (N.comap e.symm.autCongr.toMonoidHom)
        ((N.isClosed_of_isOpen hN).preimage (CurveSurfaceGroup.continuous_autCongr₂ e.symm))).2
        (fun V O δ hV hδ => hI V _ _ (by simpa using hV) (ProPGrothendieck.ine_autCongr e.symm hδ)) h
    · refine PuncturedLineGroup.LineFundamentalGroup.as_one _ fun N _ hN => h (N.comap π) inferInstance (hN.preimage hπ) ?_
      exact fun V O δ hV hδ => (hker (N.comap ρ) ((N.isClosed_of_isOpen hN).preimage hc)).1
        (N.ker_le_comap ρ) V _ _ (by simpa using hV) (ProPGrothendieck.ine_autCongr e hδ)
  obtain ⟨a, b, c, habc, hI⟩ := RiemannConstants.exists_presentation ⟨hp, by simp⟩ curve
  refine ⟨a, b, c, ⟨habc.1, fun Q _ _ a' b' c' h => ?_⟩, fun i I => ?_⟩
  · simpa only [funext_iff, comp_apply] using habc.2 Q a' b' c' h
  obtain ⟨O, hO, hci⟩ := hI i
  have key (γ : Ω ≃ₐ[M] Ω) (O' : ValuationSubring Ω) (h : ∀ z, z ∈ O ↔ γ (e z) ∈ O') :
      ρ '' {δ | ∀ z, z ∈ O' ↔ δ z ∈ O'} =
        (Subgroup.zpowers (ρ γ * c i * (ρ γ)⁻¹)).topologicalClosure := by
    have : π '' {δ | ∀ z, z ∈ O ↔ δ z ∈ O} = (Subgroup.zpowers (c i)).topologicalClosure :=
      Set.ext fun x => .trans (exists_congr fun _ => and_congr_left' (and_iff_right hO).symm) (hci x)
    refine .trans ?_ (image_closure_zpowers (MulAut.conj (ρ γ)).toMonoidHom
      (IsTopologicalGroup.continuous_conj _) (c i))
    rw [← this, ← image_decomposition (e.trans γ) h, Set.image_image, Set.image_image]
    refine Set.image_congr' fun δ => ?_
    change ρ (γ * e.autCongr δ * γ⁻¹) = ρ γ * ρ (e.autCongr δ) * (ρ γ)⁻¹
    rw [map_mul, map_mul, map_inv]
  constructor
  · rintro ⟨O', hO', rfl⟩
    obtain ⟨γ, hγ⟩ := FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := M) (O.comap (e.symm : Ω →+* _)) O' fun x => by
      simpa using SetLike.ext_iff.1 (hO.trans hO'.symm) x
    exact ⟨ρ γ, key γ O' fun z => by simpa using hγ (e z)⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨γ, rfl⟩ := hs d
    refine ⟨O.comap ((e.trans γ).symm : Ω →+* _), ?_, (key γ _ (by simp)).symm⟩
    ext
    simp [← hO]

end Layers.Riemann

namespace FieldCurve
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField geometricFunctionFieldInclusion)
variable {k : Type} [Field k] (C : FieldCurve k)

def geometricCusps : Set (AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (algebraicClosure k C.Ω) (GeometricFunctionField C.F)) :=
  {P | P.1.comap (geometricFunctionFieldInclusion C.F) ∈ C.cusps}

theorem mem_places_iff_exists_geometric (V : ValuationSubring C.Ω) : V ∈ C.places ↔
    ∃ P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (algebraicClosure k C.Ω) (GeometricFunctionField C.F),
      V.comap (algebraMap (GeometricFunctionField C.F) C.Ω) = P.1 := by
  refine ⟨fun h => ⟨⟨_, fun c => h.2 _ (mem_algebraicClosure_iff.1 c.2), fun e => h.1 ?_⟩, rfl⟩,
    fun ⟨P, h⟩ => ⟨fun e => P.2.2 (by rw [← h, e]; rfl),
      fun z hz => h.ge (P.2.1 ⟨z, mem_algebraicClosure_iff.2 hz⟩)⟩⟩
  exact ProPGrothendieck.valuationSubring_eq_top_of_isAlgebraic (A := C.F) V fun a => e.ge (ValuationSubring.mem_top (geometricFunctionFieldInclusion C.F a))

variable [CharZero k]

def HasGenus (g : ℕ) : Prop :=
  haveI : IsAlgClosed (algebraicClosure k C.Ω) := IsAlgClosure.isAlgClosed k
  ProPGrothendieck.IsFunctionFieldOfGenus (algebraicClosure k C.Ω) (GeometricFunctionField C.F) g

theorem exists_hasGenus : ∃ g, C.HasGenus g :=
  have : IsAlgClosed (algebraicClosure k C.Ω) := IsAlgClosure.isAlgClosed k
  (ProPGrothendieck.geometricGroup_comparison 2 k C.Ω C.F C.cusps ⟨C.fg, C.trdeg, C.constants, C.algebraic, C.finite⟩).1

theorem finite_geometricCusps : C.geometricCusps.Finite := by
  have : IsAlgClosed (algebraicClosure k C.Ω) := IsAlgClosure.isAlgClosed k
  obtain ⟨-, -, -, -, _, S, -, -, -, hS, -⟩ :=
    ProPGrothendieck.geometricGroup_comparison 2 k C.Ω C.F C.cusps ⟨C.fg, C.trdeg, C.constants, C.algebraic, C.finite⟩
  exact S.finite_toSet.subset fun P => (hS P).2

theorem exists_surfacePresentation {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (h : C.geometric →* G)
    (hc : Continuous h) (hs : Surjective h) (hker : ∀ s, h s = 1 ↔ s.1 ∈ C.kernel) {g n : ℕ}
    (hg : C.HasGenus g) {p : Fin n → _} (hp : Injective p) (hcusps : Set.range p = C.geometricCusps) :
    ∃ (a b : Fin g → G) (c : Fin n → G), IsSurfacePresentation a b c ∧ ∀ i (I : Set G),
      (∃ V : ValuationSubring C.Ω, V.comap (algebraMap (GeometricFunctionField C.F) C.Ω) = (p i).1 ∧
        I = h '' {s | s.1 ∈ C.inertia V}) ↔
      ∃ d, I = (Subgroup.zpowers (d * c i * d⁻¹)).topologicalClosure := by
  have : IsAlgClosed (algebraicClosure k C.Ω) := IsAlgClosure.isAlgClosed k
  obtain ⟨-, halg, -, hin, ψ, -, hψ, hψ', hψx, -⟩ :=
    ProPGrothendieck.geometricGroup_comparison 2 k C.Ω C.F C.cusps ⟨C.fg, C.trdeg, C.constants, C.algebraic, C.finite⟩
  change _ ≃* C.geometric at ψ
  have inertia {V} (hV : V ∈ C.places) (δ) : (ψ δ).1 ∈ C.inertia V ↔ ∀ z, z ∈ V ↔ δ z ∈ V :=
    (hin V hV (ψ δ)).symm.trans (forall_congr' fun z => by rw [← hψx δ z]; rfl)
  have cusp {V : ValuationSubring C.Ω} {P} (e : V.comap (algebraMap (GeometricFunctionField C.F) C.Ω) = Subtype.val P) :
      P ∈ Set.range p ↔ V.comap (algebraMap C.F C.Ω) ∈ C.cusps := by
    rw [hcusps]
    exact iff_of_eq (congrArg (·.comap (geometricFunctionFieldInclusion C.F) ∈ C.cusps) e.symm)
  obtain ⟨a, b, c, habc, hI⟩ := Layers.Riemann.exists_presentation halg hg hp (h.comp ψ.toMonoidHom)
    (hc.comp hψ) (hs.comp ψ.surjective) fun N hN => by
    refine ⟨fun hle P V δ hP ⟨e, hδ⟩ => ?_, fun hI δ hδ => ?_⟩
    · have hV := (C.mem_places_iff_exists_geometric V).2 ⟨P, e⟩
      exact hle ((hker _).2 (Subgroup.le_topologicalClosure _
        (Subgroup.subset_closure ⟨V, hV, mt (cusp e).2 hP, (inertia hV δ).2 hδ⟩)))
    have : C.kernel ≤ (N.comap ψ.symm.toMonoidHom).map C.geometric.subtype := by
      refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
        (C.isClosed_geometric.isClosedMap_subtype_val _ (hN.preimage hψ'))
      rintro s ⟨V, hV, hVC, hs⟩
      obtain ⟨P, e⟩ := (C.mem_places_iff_exists_geometric V).1 hV
      exact ⟨⟨s, C.inertia_subset_geometric hV hs⟩,
        hI P V _ (mt (cusp e).1 hVC) ⟨e, (inertia hV _).1 (by simpa using hs)⟩, rfl⟩
    simpa using (Subgroup.mem_map_iff_mem C.geometric.subtype_injective).1 (this ((hker _).1 hδ))
  refine ⟨a, b, c, habc, fun i I => .trans (exists_congr fun V => and_congr_right fun e => ?_) (hI i I)⟩
  rw [← Set.image_preimage_eq {s : C.geometric | s.1 ∈ C.inertia V} ψ.surjective, Set.image_image]
  exact Eq.congr_right (congrArg _ (Set.ext (inertia ((C.mem_places_iff_exists_geometric V).2 ⟨_, e⟩))))

end FieldCurve

theorem Extension.Model.hasType {K k : Type} [Field K] [Field k] [CharZero k] [Algebra K k]
    {X : Extension K} (M : X.Model k) {g : ℕ} (hg : M.C.HasGenus g) :
    X.HasType g M.C.geometricCusps.ncard := by
  obtain ⟨n, p, hp, hcusps⟩ := M.C.finite_geometricCusps.fin_param
  rw [← hcusps, Set.ncard_range_of_injective hp, Nat.card_fin]
  let h : M.C.geometric →* X.Δ :=
    (M.f.comp M.C.geometric.subtype).codRestrict X.Δ fun s => M.map.le ⟨s, s.2, rfl⟩
  obtain ⟨a, b, c, habc, hI⟩ := M.C.exists_surfacePresentation h
    ((M.continuous.comp continuous_subtype_val).subtype_mk _)
    (fun x => let ⟨s, hs, e⟩ := M.map.ge x.2; ⟨⟨s, hs⟩, Subtype.ext e⟩)
    (fun s => M.ker ▸ Subtype.ext_iff.trans (and_iff_left s.2).symm) hg hp hcusps
  have image {V} (hV : V ∈ M.C.places) {x : X.Δ}
      (e : h '' {s | s.1 ∈ M.C.inertia V} = (Subgroup.zpowers x).topologicalClosure) :
      M.f '' M.C.inertia V = (Subgroup.zpowers (x : X.E)).topologicalClosure := by
    refine .trans ?_ (Layers.Riemann.image_closure_zpowers X.Δ.subtype continuous_subtype_val x)
    rw [← e, Set.image_image]
    exact Set.ext fun y => ⟨fun ⟨s, hs, e⟩ => ⟨⟨s, M.C.inertia_subset_geometric hV hs⟩, hs, e⟩,
      fun ⟨s, hs⟩ => ⟨s, hs⟩⟩
  refine ⟨a, b, c, habc, M.cuspGroups.trans (Set.ext fun I => ⟨?_, ?_⟩)⟩
  · rintro ⟨V, hV, hVC, hIV⟩
    obtain ⟨P, e⟩ := (M.C.mem_places_iff_exists_geometric V).1 hV
    obtain ⟨i, rfl⟩ : P ∈ Set.range p :=
      hcusps.ge ((congrArg (·.comap (ProPGrothendieck.CurvesBelowTowersStatements.geometricFunctionFieldInclusion M.C.F) ∈ M.C.cusps) e).mp hVC)
    obtain ⟨d, hd⟩ := (hI i _).1 ⟨V, e, rfl⟩
    exact ⟨i, d, SetLike.coe_injective (hIV.trans (image hV hd))⟩
  · rintro ⟨i, d, rfl⟩
    obtain ⟨V, e, hd⟩ := (hI i _).2 ⟨d, rfl⟩
    have hV := (M.C.mem_places_iff_exists_geometric V).2 ⟨_, e⟩
    exact ⟨V, hV, (congrArg (·.comap (ProPGrothendieck.CurvesBelowTowersStatements.geometricFunctionFieldInclusion M.C.F) ∈ M.C.cusps) e).mpr (hcusps.le ⟨i, rfl⟩),
      (image hV hd.symm).symm⟩

theorem typeOfModel : TypeOfModel := by
  intro K k _ _ _ _ X M ⟨x, y, hxy⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  obtain ⟨g, hg⟩ := M.C.exists_hasGenus
  obtain ⟨a, b, c, h, -⟩ := M.hasType hg
  exact ⟨g, _, not_le.1 fun hgn => hxy (Layers.Riemann.mul_comm_of_not_hyperbolic h hgn x y),
    M.hasType hg⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
