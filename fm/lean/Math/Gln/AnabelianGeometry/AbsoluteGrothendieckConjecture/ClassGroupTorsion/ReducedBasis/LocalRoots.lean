import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus gen)
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem integral_of_forall_place_mem {w y : F} (h : ∀ V : Place k F, w ∈ V.1 → y ∈ V.1) : IsIntegralOverAdjoin₂ k w y := by
  let _ : Algebra k[X] F := (aeval w : k[X] →ₐ[k] F).toRingHom.toAlgebra
  by_contra hn
  have hy : y ∉ (integralClosure k[X] F).toSubring := hn
  have : IsIntegrallyClosedIn (integralClosure k[X] F).toSubring F :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure k[X] F) F)
  obtain ⟨V, hV, hyV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hy
  have hm : ∀ q : k[X], aeval w q ∈ V := fun q => hV ((integralClosure k[X] F).algebraMap_mem q)
  refine hyV (h ⟨V, fun c => ?_, fun e => hyV (e ▸ ValuationSubring.mem_top y)⟩ ?_)
  · simpa using hm (C c)
  · simpa using hm X

theorem lo_exact {γ : ℤ} (hγ : IsRiemannGenus k F γ) {E : Dv k F} (hE : 2 * γ ≤ deg E) (V : Place k F) :
    ∃ a : F, a ≠ 0 ∧ (∀ W : Place k F, -E W ≤ ord W a) ∧ ord V a = -E V := by
  classical
  have h1 := C.riemannRoch_of_two_mul_genus_sub_one_le_deg hγ (D := E) (by omega)
  have h3 : deg (E - Finsupp.single V 1) = deg E - 1 := by rw [C.deg_sub, C.deg_single]
  have h2 := C.riemannRoch_of_two_mul_genus_sub_one_le_deg hγ (D := E - Finsupp.single V 1) (by omega)
  have h4 : ¬ C.RiemannRochSubmodule₅ E ≤ C.RiemannRochSubmodule₅ (E - Finsupp.single V 1) := fun h => by
    have := C.finiteDimensional_riemannRochSpace₂ (E - Finsupp.single V 1)
    have := Submodule.finrank_mono h
    rw [← C.riemannRochDim_eq_finrank, ← C.riemannRochDim_eq_finrank] at this
    omega
  obtain ⟨a, ha, hb⟩ := SetLike.not_le_iff_exists.1 h4
  rw [C.mem_riemannRochSpace] at ha hb
  push Not at hb
  obtain ⟨h0, W, hW⟩ := hb
  have ha' := ha.resolve_left h0
  refine ⟨a, h0, ha', ?_⟩
  have h5 := ha' W
  rw [Finsupp.sub_apply, Finsupp.single_apply] at hW
  split_ifs at hW with e
  · subst e; omega
  · omega

theorem lo_deg_pos {w : F} (hw : Transcendental k w) : 1 ≤ deg (C.poleDivisor₇ k w) := by
  obtain ⟨h1, h2⟩ := C.finrank_eq_deg_poleDivisor₂ hw
  have : 0 < Module.finrank k⟮w⟯ F := Module.finrank_pos
  omega

theorem lo_unit (p : ℕ) {w f : F} (hw : Transcendental k w) (hf : f ≠ 0)
    (hp : ∀ V : Place k F, (p : ℤ) ∣ ord V f) (V : Place k F) (hV : w ∈ V.1) :
    ∃ a : F, a ^ p / f ≠ 0 ∧ (∀ W : Place k F, w ∈ W.1 → a ^ p / f ∈ W.1) ∧
      ord V (a ^ p / f) = 0 := by
  obtain ⟨γ, hγ⟩ := C.riemann (k := k) (F := F)
  let D : Dv k F := (C.dv k f).mapRange (fun n => n / p) (by simp)
  have hD : ∀ W : Place k F, (p : ℤ) * D W = ord W f := fun W => Int.mul_ediv_cancel' (hp W)
  have h1 := lo_deg_pos hw
  obtain ⟨a, h0, h2, h3⟩ := lo_exact hγ (E := |2 * γ + deg D| • C.poleDivisor₇ k w - D) (by
    rw [C.deg_sub, C.deg_smul]
    have := le_abs_self (2 * γ + deg D)
    have := abs_nonneg (2 * γ + deg D)
    nlinarith) V
  have h4 : ∀ W : Place k F, w ∈ W.1 → -(|2 * γ + deg D| • C.poleDivisor₇ k w - D) W = D W := by
    intro W hW
    have := (C.mem_iff_ord W w).1 hW
    rw [Finsupp.sub_apply, Finsupp.smul_apply, C.poleDivisor_apply₅, max_eq_left (by omega)]
    simp
  refine ⟨a, div_ne_zero (pow_ne_zero _ h0) hf, fun W hW => ?_, ?_⟩
  · rw [C.mem_iff_ord, C.ord_div W (pow_ne_zero _ h0) hf, C.ord_pow, ← hD]
    have h5 := h2 W
    rw [h4 W hW] at h5
    have := mul_le_mul_of_nonneg_left h5 (Int.natCast_nonneg p)
    omega
  · rw [C.ord_div V (pow_ne_zero _ h0) hf, C.ord_pow, ← hD, h3, h4 V hV, sub_self]

theorem lo_main (p : ℕ) {w f : F} (hw : Transcendental k w) (hf : f ≠ 0)
    (hp : ∀ V : Place k F, (p : ℤ) ∣ ord V f) :
    ∃ (m : ℕ) (a c : Fin m → F), (∀ s : Fin m, IsIntegralOverAdjoin₂ k w (a s ^ p / f) ∧ IsIntegralOverAdjoin₂ k w (c s)) ∧
      ∑ s : Fin m, c s * (a s ^ p / f) = 1 := by
  let R : Subring F := ⨅ V : {V : Place k F // w ∈ V.1}, V.1.1.toSubring
  have hR : ∀ y : F, y ∈ R ↔ ∀ V : Place k F, w ∈ V.1 → y ∈ V.1 := fun y => by
    simp only [R, Subring.mem_iInf, Subtype.forall]; rfl
  have hI : Ideal.span {r : R | ∃ a : F, (r : F) = a ^ p / f} = ⊤ := by
    by_contra hI
    obtain ⟨B, hB, hnon⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    have hlt : ∀ a : F, (∀ W : Place k F, w ∈ W.1 → a ^ p / f ∈ W.1) →
        B.valuation (a ^ p / f) < 1 := fun a ha =>
      (ValuationSubring.mem_nonunits_iff _).1
        (hnon ⟨⟨_, (hR _).2 ha⟩, Ideal.subset_span ⟨a, rfl⟩, rfl⟩)
    obtain ⟨V0, hV0⟩ := C.exists_zero hw
    obtain ⟨a0, h0, h1, -⟩ := lo_unit p hw hf hp V0 ((V0.1.valuation_le_one_iff _).1 hV0.le)
    let V : Place k F := ⟨B, fun c => hB ((hR _).2 fun W _ => W.2.1 c), fun h =>
      ((C.cutex_val_lt_one_iff B h0).1 (hlt a0 h1)).2 (by rw [h]; exact ValuationSubring.mem_top _)⟩
    obtain ⟨a, h2, h3, h4⟩ := lo_unit p hw hf hp V (hB ((hR _).2 fun _ hW => hW))
    have := ((C.val_lt_one_iff V _).1 (hlt a h3)).resolve_left h2
    omega
  obtain ⟨m, c, g, h⟩ := Submodule.mem_span_set'.1 ((Ideal.eq_top_iff_one _).1 hI)
  choose a ha using fun s : Fin m => (g s).2
  refine ⟨m, a, fun s => c s, fun s => ⟨integral_of_forall_place_mem ((hR _).1 ?_), integral_of_forall_place_mem ((hR _).1 (c s).2)⟩, ?_⟩
  · rw [← ha]; exact (g s).1.2
  · have := congrArg R.subtype h
    rw [map_sum, map_one] at this
    rw [← this]
    exact Finset.sum_congr rfl fun s _ => by rw [← ha]; rfl
end
end AbsoluteGrothendieck.ClassGroupPTorsion
