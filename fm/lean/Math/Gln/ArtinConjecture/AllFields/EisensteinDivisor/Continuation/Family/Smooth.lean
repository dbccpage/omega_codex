import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Family.Lift
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Family.Tangent
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.BaseRing
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Torus
import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPoints
import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
import Gln.ArtinConjecture.AllFields.GaloisPoints.Presentation
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinContinuation₃.FamilyConstruction
open ArtinSoluble CA Gal IsLocalRing Function Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {O A A' R R' : Type} [CommRing O] [IsCoef p O]
  [CommRing A] [CommRing A'] [CommRing R] [CommRing R'] {Th : Theory E O}

def matMap (g : R →+* R') : Mat n R →ₛₗ[g] Mat n R' := ⟨⟨(·.map g), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩

theorem span_map {G : Type} {y : G → Mat n R} {s : Set G} (h : Submodule.span R (y '' s) = ⊤) (g : R →+* R') :
    Submodule.span R' ((fun a => (y a).map g) '' s) = ⊤ := by
  have := h.ge.trans (Submodule.span_le (p := (Submodule.span R' ((fun a => (y a).map g) '' s)).comap (matMap g)).2 (by
    rintro _ ⟨a, m, rfl⟩; exact Submodule.subset_span ⟨a, m, rfl⟩))
  refine (Submodule.eq_top_iff_forall_basis_mem (Matrix.stdBasis ..)).2 fun ⟨i, l⟩ => ?_
  simpa [Matrix.stdBasis_eq_single, matMap] using @this (Matrix.single i l 1) trivial

theorem span_lift [IsLocalRing R] [Nontrivial R'] {G : Type} {y : G → Mat n R} {s : Set G} {g : R →+* R'} (su : Surjective g)
    (h : Submodule.span R' ((fun a => (y a).map g) '' s) = ⊤) : Submodule.span R (y '' s) = ⊤ := by
  have : RingHomSurjective g := ⟨su⟩
  refine top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    ((le_maximalIdeal (RingHom.ker_ne_top g)).trans (maximalIdeal_le_jacobson _)) fun a _ => ?_)
  obtain ⟨c, m, e⟩ : matMap g a ∈ (Submodule.span R (y '' s)).map (matMap g) := by rw [Submodule.map_span, Set.image_image]; exact h.ge trivial
  rw [← add_sub_cancel c a, Matrix.matrix_eq_sum_single (a - c)]
  refine Submodule.add_mem_sup m (sum_mem fun i _ => sum_mem fun l _ => ?_)
  simpa using Submodule.smul_mem_smul ((RingHom.sub_mem_ker_iff g).2 (congrFun₂ e i l).symm) (Submodule.mem_top (R := R) (x := Matrix.single i l (1 : R)))

variable [IsLocalRing R] [IsLocalRing R']

theorem mem_max (g : R →+* R') [IsLocalHom g] {a} : g a ∈ maximalIdeal R' ↔ a ∈ maximalIdeal R := map_mem_nonunits_iff g a

theorem pt_local {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [PComplete p A] (x : Pt A Γ R) (ι : A →+* R) [IsLocalHom ι]
    (e : ∀ a, x (algebraMap _ _ a) = ι a) (h : ∀ a, x (.of A a) - 1 ∈ maximalIdeal R) : IsLocalHom x := by
  refine ⟨fun μ u => (Iwasawa.isUnit_iff μ).2 (.of_map ι _ (.of_map (residue R) _ ?_))⟩
  have := (Pt.augIdeal_le_ker (x.map (residue R)) (s := .univ)).2 fun a _ => Units.ext (Ideal.Quotient.eq.2 (h a))
  rw [← Iwasawa.ker_aug] at this
  have := (RingHom.sub_mem_ker_iff _).1 (@this (μ - algebraMap _ _ (Iwasawa.aug _ _ μ)) (by simp))
  rw [Pt.map_apply, Pt.map_apply, e] at this
  exact this ▸ u.map _

variable [IsCNL A] [IsCNL A'] {P : GPt F n A} {ι : O →+* A} {f : A →+* R} {x : Pt O (S.Tor (n + 1)) R}

variable (b P ι f x) in
structure Lies : Prop where
  ok : Ok n b S
  large : S.Large
  pt : IsLocPt b S P
  seed : S.IsSeedPt x.centre
  chain : S.IsChain (S.ratios x.centre)
  t : ∀ j, f (P.t j) ∈ maximalIdeal R
  torus : P.ToTorus b S ι f x
  order : (P.map f).InOrder S x.chr (maximalIdeal R)
  spans : Submodule.span R ((fun g => (P.x g).y.map f) '' {g | F.ε g = 1}) = ⊤

theorem order_map (g : R →+* R') [IsLocalHom g] :
    (P.map (g.comp f)).InOrder S (x.map g).chr (maximalIdeal R') ↔ (P.map f).InOrder S x.chr (maximalIdeal R) :=
  forall₄_congr fun w _ _ i => by rw [← mem_max g, map_sub]; rfl

theorem lies_comp (pt : IsLocPt b S P) (φ : A →+* A') [IsLocalHom φ] {f : A' →+* R} : Lies b (P.map φ) (φ.comp ι) f x ↔ Lies b P ι (f.comp φ) x :=
  ⟨fun h => ⟨h.ok, h.large, pt, h.seed, h.chain, h.t, (pt.toTorus_comp h.ok.deep φ f).1 h.torus, h.order, h.spans⟩,
    fun h => ⟨h.ok, h.large, pt.map φ, h.seed, h.chain, h.t, (pt.toTorus_comp h.ok.deep φ f).2 h.torus, h.order, h.spans⟩⟩

namespace Lies

theorem map (h : Lies b P ι f x) (g : R →+* R') [IsLocalHom g] : Lies b P ι (g.comp f) (x.map g) :=
  ⟨h.ok, h.large, h.pt, (x.centre_map g).symm ▸ h.seed, (x.centre_map g).symm ▸ h.chain, fun j => (mem_max g).2 (h.t j), h.torus.map g, (order_map g).2 h.order,
    span_map h.spans g⟩

theorem of_map {g : R →+* R'} (h : Lies b P ι (g.comp f) (x.map g)) (su : Surjective g) (t : P.ToTorus b S ι f x) : Lies b P ι f x :=
  have := IsLocalHom.of_surjective g su
  ⟨h.ok, h.large, h.pt, x.centre_map g ▸ h.seed, x.centre_map g ▸ h.chain, fun j => (mem_max g).1 (h.t j), t, (order_map g).1 h.order, span_lift su h.spans⟩

theorem point {φ : Y n b S →+* A} [IsLocalHom φ] (h : Lies b ((upt n b S).map φ) ι f x) {z : Point (Y n b S)} (hz : z = ⟨((residue R).comp f).comp φ⟩) :
    I0 n b S ≤ z.ker ∧ (∀ w ∈ S.primes, Deep w → Injective fun i => z.pt.χ i (frob w)) ∧
      (∀ i l, i < l → z.corank i l ≤ if i.1 + 1 = l.1 then 1 else 0) ∧ ∀ j, ∃ a ∈ S.U, z.pt.tripleAt S j a ≠ 0 := by
  have h0 : I0 n b S ≤ z.ker := by
    subst hz
    refine Ideal.span_le.2 (Set.insert_subset ((residue_eq_zero_iff _).2 ?_) (Set.range_subset_iff.2 fun j => (residue_eq_zero_iff _).2 (h.t j)))
    simpa using h.seed.eis_le Fld.Lev.p_mem_eis
  have e : S.ratios x.centre = z.characterRatioPrimes := by
    subst hz
    have k := h.map (residue R)
    rw [← x.centre_map (residue R), Pt.centre, maximalIdeal_eq_bot]
    exact (torus_ker φ k.torus (maximalIdeal_eq_bot (R := ResidueField R) ▸ k.order) h.ok h0).2.1
  have free {i l} (ne : i ≠ l) := (BaseChange₃.ratios_free h.ok.full h.seed ne).2
  have link {i l : Fin (n + 1)} (a : i.1 + 1 = l.1) : BaseChange₃.IsSimple S (z.characterRatioPrimes i l) := by
    obtain ⟨k, -, li, un⟩ := h.seed.seed l (by omega)
    rw [← e, un i (by omega) (h.chain i l a)]; exact BaseChange₃.isSimple_of_isLink li
  rw [e] at free
  refine ⟨h0, fun w m dp i l c => by_contra fun ne => free ne _ (S.mem_primes.1 m) ((collides_spots h0 _).2 ?_), fun i l lt => ?_, fun j => ?_⟩
  · rw [F.prime_place]; exact collides_of_frob h0 dp c
  · obtain ⟨a, c⟩ := zeta_mem_spots h0 h.ok lt (free lt.ne)
    split_ifs with adj; exact (c.1 (link adj)).le
    obtain ⟨k, -, -, un⟩ := h.seed.seed l (by omega)
    refine not_lt.1 fun pos => adj ?_
    have := (un i lt (e ▸ a.2 pos)).trans (un ⟨l - 1, by omega⟩ (by simp only [Fin.lt_def]; omega) (h.chain _ _ (by dsimp only; omega))).symm
    simp only [Fin.ext_iff] at this; omega
  · obtain ⟨a, -, m, nz⟩ := h.seed.exists_isT h.large j.succ
    obtain ⟨u, u0, k⟩ := tripleAt_eq_dzeta h0 h.ok j (link rfl)
    refine ⟨a, m, k a m ▸ mul_ne_zero u0 fun c => nz j.castSucc Fin.castSucc_lt_succ (h.chain _ _ rfl) ?_⟩
    rw [e]; exact (Ideal.ker_quotient_lift z.f h0).le c

theorem sep (h : Lies b P ι f x) (w) (m : w ∈ S.primes) (dp : Deep w) : (P.map f).Sep w := by
  obtain ⟨φ, _, rfl⟩ := h.pt.exists_hom
  exact fun i l ne => by_contra fun u => ne ((h.point rfl).2.1 w m dp (Ideal.Quotient.eq.2 u))

theorem above (h : Lies b P ι f x) : (P.map f).Above x :=
  ⟨h.t, top_unique (h.spans.ge.trans (Submodule.span_mono (Set.image_subset_range _ _))),
    fun v w g m i => ((h.torus.chars h.pt.p_mem).1.wild v w g m i).symm, fun v m w =>
    have dp := NonSpan.deep_of_mem h.ok.deep m w
    h.pt.exists_deep_flag h.ok.deep h.torus h.t h.order m dp (h.sep v m dp), fun g i => (Ideal.Quotient.eq (I := maximalIdeal R)).1
    (CollisionDescent.chr_sum h.pt h.ok.deep (f := (residue R).comp f) (fun j => (residue_eq_zero_iff _).2 (h.t j)) (h.torus.map (residue R))
      (fun w m dp i => Ideal.Quotient.eq.2 (h.order w m dp i)) i ((BaseChange₃.hypU_of_full h.ok.full).artin_section (S.toCl g))).symm⟩

variable [IsAdicComplete (maximalIdeal R) R]

theorem unique (h : Lies b P ι f x) {y} (t : P.ToTorus b S ι f y) (o : (P.map f).InOrder S y.chr (maximalIdeal R)) : y = x :=
  (h.pt.existsUnique_inOrder h.ok.deep ι f (maximalIdeal R) h.t h.sep).unique ⟨t, o⟩ ⟨h.torus, h.order⟩

variable [IsNoetherianRing R]

theorem isOn (h : Lies b P ι f x) (I : Th.ComplexesTheorems) (fills : Th.Fills S n) : Th.IsPointOfSheet x := by
  refine ⟨.of_complete h.seed, bot_unique (AdicCompletionLimits.ideal_le_of_artinian_localHom fun C _ _ _ q _ _ => ?_)⟩
  have k := h.map q
  obtain ⟨B, _, _, j, g, δ, fin, e, -, one, hx⟩ := k.torus
  have le := Ideal.le_radical.trans (radical_map_maximalIdeal fin.to_isIntegral).le
  have : IsLocalHom j := ((local_hom_TFAE j).out 1 3).2 le
  have pt := h.pt.map j
  have := InitialPoints₂.coef_local (j.comp ι) pt.p_mem
  let _ := g.toAlgebra
  have o := (fills B _ _ k.seed k.chain ⟨.ofChr (j.comp ι) δ, pt_local _ (j.comp ι) (Pt.ofChr_algebraMap _)
    (fun a => by rw [Pt.ofChr_of _ ⟨maximalIdeal B, inferInstance, pt.p_mem, one⟩]; exact one a), fun μ => by
      rw [hx]; exact fun u => u.ne_zero (sub_self _)⟩ (by rw [← e]; exact pt.toIsFlagged.map (.id B) le_rfl g fun _ => rfl) k.above).1
  rw [← (I.atLevel h.large n).sheet_map x q (.of_complete h.seed) o.near, o.eq_bot]

theorem kills (h : Lies b P ι f x) {d} (hd : d ∈ Der (residue R) ∅) (dx : ∀ μ, d (x μ) = 0) : (∀ j, d (f (P.t j)) = 0) ∧ ∀ i g, d (f (P.χ i g)) = 0 := by
  have t0 (j) := (residue_eq_zero_iff _).2 (h.t j)
  have dt (j) : d (f (P.t j)) = 0 := by
    obtain ⟨φ, _, rfl⟩ := h.pt.exists_hom
    obtain ⟨a, m, ne⟩ := (h.point rfl).2.2.2 j
    obtain ⟨γ, e, r⟩ := h.pt.torus_cut h.ok.deep h.torus h.t h.order j m fun w dp => .inr (h.sep _ w.2 dp)
    replace e := congrArg d e
    rw [Pt.coe_chr, ← map_one x, ← map_sub, dx, hd.2.1, t0, zero_mul, zero_add, r] at e
    exact (mul_eq_zero.1 e.symm).resolve_left ne
  refine ⟨dt, fun i g => ?_⟩
  obtain ⟨C, _, _, _, q, _, su, ker⟩ := AdicCompletionLimits.exists_quot (le_maximalIdeal (RingHom.ker_ne_top (GaloisCoincidences.dual hd)))
  have := isCNL_of_surjective_of_nontrivial q su
  obtain ⟨y, t, e⟩ := CollisionDescent.exists_sum ι h.pt h.ok.deep (f := q.comp f) fun j => ker.ge (RingHom.mem_ker.2 (by ext <;> simp [t0, dt]))
  obtain rfl := (h.map q).unique t fun w m _ i => by rw [e i _ _ (S.artin_loc (S.mem_primes.1 m) _ (frob_mem w)), GPt.χ_map, sub_self]; exact zero_mem _
  have := congrArg TrivSqZeroExt.snd ((RingHom.sub_mem_ker_iff _).1 (ker.le ((RingHom.sub_mem_ker_iff q).2 (e i _ g ((BaseChange₃.hypU_of_full h.ok.full).artin_section _)))))
  rw [GaloisCoincidences.snd_dual, GaloisCoincidences.snd_dual] at this
  exact this.symm.trans (dx _)

theorem submersion {φ : Y n b S →+* A} [IsLocalHom φ] (h : Lies b ((upt n b S).map φ) ι f x) (std : b.ψ = 0) (et : PEtale p (f.comp φ))
    {κ : Type} [Fintype κ] (w : κ → R) (card : Fintype.card κ + n = (n + 1) * finrank ℤ_[p] (S.homs ℤ_[p]))
    (det : ∀ d, Sheet.IsDer (residue R) d → (∀ i, d (w i) = 0) → ∀ μ, d (x μ) = 0) :
    Smooth p R ∧ ∀ c : κ → ResidueField R, ∃ d, Sheet.IsDer (residue R) d ∧ ∀ i, d (w i) = c i := by
  let ζ := ((residue R).comp f).comp φ
  obtain ⟨h0, sep, co, -⟩ := h.point (z := ⟨ζ⟩) rfl
  have pm := h0 (Ideal.subset_span (.inl rfl))
  have fin (s) : FiniteDimensional (ResidueField R) (Der ζ s) := finite_Der pm s
  let res : Der (residue R) ∅ →ₗ[ResidueField R] Der ζ (⊥ : Ideal (Y n b S)) := ⟨⟨fun d => ⟨fun a => d.1 (f (φ a)), by simp [d.2.1],
    by simp [d.2.2.1, ζ], by simp [GaloisCoincidences.d_zero d.2]⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have : PComplete p (ResidueField R) := .of_isNilpotent ⟨1, (pow_one _).trans ((map_natCast ζ p).symm.trans pm)⟩
  have bij : Bijective res := (bijective_iff_existsUnique _).2 fun d => by
    obtain ⟨D, ⟨a, e⟩, un⟩ := Sheet.IsDer.extend (z := residue R) et (D := d.1) ⟨d.2.1, d.2.2.1⟩
    exact ⟨⟨D, a.1, a.2, nofun⟩, Subtype.ext (funext e), fun D' e => Subtype.ext (un _ ⟨⟨D'.2.1, D'.2.2.1⟩, fun a => congrArg (·.1 a) e⟩)⟩
  have := FiniteDimensional.of_injective res bij.1
  let ev : Der (residue R) ∅ →ₗ[ResidueField R] κ → ResidueField R := ⟨⟨fun d i => d.1 (w i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let inc : ev.ker →ₗ[ResidueField R] Der ζ (ts n b S ∪ {a | ∃ i g, (upt n b S).χ i g = a}) := ⟨⟨fun d => ⟨(res d).1, (res d).2.1, (res d).2.2.1, by
    have k := h.kills d.1.2 (det _ ⟨d.1.2.1, d.1.2.2.1⟩ (congrFun d.2))
    rintro _ (⟨j, rfl⟩ | ⟨i, g, rfl⟩); exacts [k.1 j, k.2 i g]⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have e₁ := (inc.finrank_le_finrank_of_injective fun _ _ e => Subtype.ext (bij.1 (Subtype.ext (Subtype.mk.inj e)))).trans
    (tangentDim_fibre h0 h.ok.full h.ok.deep std sep co)
  have e₂ : _ = (Point.mk ζ).tangentDim (⊥ : Ideal (Y n b S)) := ev.finrank_range_add_finrank_ker.trans (LinearEquiv.ofBijective res bij).finrank_eq
  have e₃ := h.ok.isCut.le_tangentDim bot_le pm
  have e₄ := ev.range.finrank_le
  have e₅ : finrank ℤ_[p] (S.homs ℤ_[p]) = F.d + tamePrimeCount S.primes + 1 := by
    rw [BaseChange₃.finrank_homs h.ok.full, tamePrimeCount]; congr 3; ext v; simp only [Finset.mem_filter]
    exact and_congr_right fun m => ⟨Deep.not_wild, NonSpan.deep_of_mem h.ok.deep m⟩
  have e₆ : expectedDimension n S + n = finrank (ResidueField R) (κ → ResidueField R) + (n * finrank ℤ_[p] (S.homs ℤ_[p]) + n * (n + 3)) := by
    rw [e₅] at card ⊢; rw [finrank_pi, expectedDimension]; linarith
  refine ⟨fun B _ N hp hN g => ?_, fun c => ?_⟩
  · obtain ⟨a, -, e⟩ := h.ok.isCut.exists_lift bot_le pm (by omega) hp hN (g.comp (f.comp φ)) bot_le
      fun a m => ((residue_ne_zero_iff_isUnit _).1 m).map g
    exact (et _ _ (Ideal.Quotient.mk N) Ideal.Quotient.mk_surjective (by simpa) hp a g e.symm).imp fun _ h => h.1.2
  · obtain ⟨d, e⟩ := (Submodule.eq_top_of_finrank_eq (S := ev.range) (by omega)).ge (x := c) trivial
    exact ⟨d.1, ⟨d.2.1, d.2.2.1⟩, congrFun e⟩

end Lies

theorem exists_lift (I : Th.ComplexesTheorems) (fills : Th.Fills S n) (std : b.ψ = 0) {𝒜 : Base O n b S} {R R₀ K : Type} [CommRing R] [IsCNL R] [CommRing R₀]
    [IsLocalRing R₀] [Field K] [IsAlgClosed K] [CharP K p] {q : R →+* R₀} (su : Surjective q) {r : R₀ →+* K} (sr : Surjective r)
    {x : Pt O (S.Tor (n + 1)) R} (hx : Th.IsPointOfSheet x) {f₀ : 𝒜.A →+* R₀} (h : Lies b 𝒜.P (algebraMap O _) f₀ (x.map q)) :
    ∃ f, q.comp f = f₀ ∧ Lies b 𝒜.P (algebraMap O _) f x := by
  have := FFinite.of_completeNoetherianLocal p 𝒜.A
  have := isCNL_of_surjective_of_nontrivial q su
  have := IsLocalHom.of_surjective q su
  have := IsLocalHom.of_surjective r sr
  obtain ⟨W, _, e, ρ, st, c⟩ := exists_isStalk p (r.comp f₀)
  have := st.cnl
  obtain ⟨g, ⟨rfl, rfl⟩, -⟩ := Stalk.lift st.etale sr f₀ ρ c
  have := IsLocalHom.of_surjective _ st.surj
  have := isLocalHom_of_comp g r
  obtain ⟨y, ⟨t, o⟩, -⟩ := h.pt.existsUnique_inOrder h.ok.deep (algebraMap O _) e (maximalIdeal W) (fun j => (mem_max g).1 (h.t j))
    fun w m dp i l ne => .of_map g _ (by rw [map_sub]; exact h.sep w m dp ne)
  have yx := h.unique (t.map g) ((order_map g).2 o)
  have k : Lies b 𝒜.P (algebraMap O _) e y := .of_map (g := r.comp g) (by rw [← Pt.map_map, yx]; exact h.map r) st.surj t
  have hy := k.isOn I fills
  obtain ⟨B, _, _, u, ch, hc, -, -, lift⟩ := h.seed.exists_chart
  choose a _ ha using fun j : Fin n => ch.near.seed.exists_isT h.large j.succ
  obtain ⟨m, v, card, co⟩ := (I.upTo h.large).exists_coord ch ha
  generalize Sum.elim _ v = w at co
  obtain ⟨α, rfl, -⟩ := lift W y (hy.near.over (by rw [← yx, Pt.centre_map]))
  obtain ⟨β, rfl, -⟩ := lift R x (hx.near.over (by rw [Pt.centre_map]))
  have eq := (lift R₀ _ ((Fld.Lev.Near.of_complete h.seed).over le_rfl)).unique (u.map_map β q) (yx.symm.trans (u.map_map α g))
  obtain ⟨α, rfl⟩ := AdicCompletionLimits.exists_factor Ideal.Quotient.mk_surjective (Ideal.mk_ker.le.trans ((I.on_map_iff h.large ch.near hy.near).1 hy))
  obtain ⟨β, rfl⟩ := AdicCompletionLimits.exists_factor Ideal.Quotient.mk_surjective (Ideal.mk_ker.le.trans ((I.on_map_iff h.large ch.near hx.near).1 hx))
  replace eq : q.comp β = g.comp α := Ideal.Quotient.ringHom_ext eq
  have := (ResidueField.lift (r.comp g)).charP (RingHom.injective _) p
  obtain ⟨sm, ind⟩ := Lies.submersion (φ := 𝒜.ι) k std (st.etale.comp (InitialPoints₂.etale 𝒜)) (α ∘ w) (by rw [← card]; simp; omega) fun d hd z μ =>
    congrFun ((co.der ((residue W).comp α) 0).unique (y₁ := d ∘ α) (y₂ := 0) ⟨⟨by simp [hd.add], by simp [hd.mul]⟩, z⟩ ⟨⟨by simp, by simp⟩, fun _ => rfl⟩)
      (Ideal.Quotient.mk _ (u μ))
  obtain ⟨f, rfl, val⟩ := sm.lift su sr g (α ∘ w) (fun c => by
    choose s hs using fun i => st.surj (c i)
    obtain ⟨d, hd, e⟩ := ind (residue W ∘ s)
    exact ⟨_, hd.map (ResidueField.lift (r.comp g)), fun i => (congrArg _ (e i)).trans (hs i)⟩) (β ∘ w) fun i => RingHom.congr_fun eq (w i)
  obtain rfl : f.comp α = β := (co.lift (π := r.comp q) (sr.comp su) (β ∘ w) ((r.comp q).comp β) fun _ => rfl).unique
    ⟨val, (congrArg r.comp eq).symm⟩ ⟨fun _ => rfl, rfl⟩
  exact ⟨f.comp e, rfl, .of_map (g := q) h su (t.map f)⟩

end ArtinAllFields.EisensteinContinuation₃.FamilyConstruction
