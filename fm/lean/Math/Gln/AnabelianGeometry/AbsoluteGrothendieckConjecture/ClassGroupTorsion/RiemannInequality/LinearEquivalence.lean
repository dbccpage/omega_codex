import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.FiniteDimensional

namespace AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField 
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]


open Module

theorem finrank_riemannRochSpace_mono₃ {D E : Dv k F} (h : D ≤ E) :
    finrank k (Submodule.span k (LL D)) ≤ finrank k (Submodule.span k (LL E)) := by
  have := finiteDimensional_riemannRochSpace₃ (k := k) E
  exact Submodule.finrank_mono (span_riemannRochSpace_mono h)

theorem finrank_riemannRochSpace_add_single_one_le (D : Dv k F) (P : Place k F) :
    finrank k (Submodule.span k (LL (D + Finsupp.single P 1))) ≤
      finrank k (Submodule.span k (LL D)) + 1 := by
  obtain ⟨g, hg⟩ := span_riemannRochSpace_add_single_le_sup D P
  have := finiteDimensional_riemannRochSpace₃ (k := k) D
  have h1 := Submodule.finrank_mono hg
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span k (LL D)) (Submodule.span k {g})
  have h3 : finrank k (Submodule.span k {g}) ≤ 1 := by
    by_cases hg0 : g = 0
    · rw [hg0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
      omega
    · rw [finrank_span_singleton hg0]
  omega

theorem finrank_riemannRochSpace_add_single_sub_le (D : Dv k F) (P : Place k F) (n : ℕ) :
    (finrank k (Submodule.span k (LL (D + Finsupp.single P (n : ℤ)))) : ℤ) -
      finrank k (Submodule.span k (LL D)) ≤ n := by
  induction n with
  | zero => rw [Nat.cast_zero, Finsupp.single_zero, add_zero]; simp
  | succ n ih =>
    have e : D + Finsupp.single P ((n + 1 : ℕ) : ℤ) = D + Finsupp.single P (n : ℤ) + Finsupp.single P 1 := by
      rw [Nat.cast_succ, Finsupp.single_add, add_assoc]
    rw [e]
    have := finrank_riemannRochSpace_add_single_one_le (D + Finsupp.single P (n : ℤ)) P
    push_cast
    omega

theorem finrank_riemannRochSpace_add_sub_le_deg (G : Dv k F) : (∀ V, 0 ≤ G V) → ∀ D : Dv k F,
    (finrank k (Submodule.span k (LL (D + G))) : ℤ) - finrank k (Submodule.span k (LL D)) ≤ deg G := by
  induction G using Finsupp.induction with
  | zero => intro _ D; rw [add_zero, divisor_deg_zero₇]; simp
  | single_add a b f ha _ ih =>
    intro hG D
    classical
    have hfa : f a = 0 := Finsupp.notMem_support_iff.mp ha
    have hb : 0 ≤ b := by
      have := hG a
      rwa [Finsupp.add_apply, Finsupp.single_eq_same, hfa, add_zero] at this
    have hf : ∀ V, 0 ≤ f V := by
      intro V
      by_cases hV : V = a
      · rw [hV, hfa]
      · have := hG V
        rwa [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hV), zero_add] at this
    have e : D + (Finsupp.single a b + f) = (D + f) + Finsupp.single a b := by
      abel
    rw [e, divisor_deg_add₂₂, divisor_deg_single₁₃]
    have h1 := finrank_riemannRochSpace_add_single_sub_le (D + f) a b.toNat
    have h2 := ih hf D
    rw [Int.toNat_of_nonneg hb] at h1
    omega

theorem finrank_riemannRochSpace_sub_le_deg_sub {D E : Dv k F} (h : D ≤ E) :
    (finrank k (Submodule.span k (LL E)) : ℤ) - finrank k (Submodule.span k (LL D)) ≤ deg E - deg D := by
  have hG : ∀ V, 0 ≤ (E - D) V := fun V => by simpa [sub_nonneg] using h V
  have := finrank_riemannRochSpace_add_sub_le_deg (E - D) hG D
  rw [add_sub_cancel, divisor_deg_sub₁₈] at this
  exact this

theorem finrank_riemannRochSpace_zero₂ : finrank k (Submodule.span k (LL (0 : Dv k F))) = 1 := by
  rw [span_riemannRochSpace_zero]
  exact finrank_span_singleton one_ne_zero

theorem finrank_riemannRochSpace_pos_iff (D : Dv k F) : 0 < finrank k (Submodule.span k (LL D)) ↔
    ∃ f : F, f ≠ 0 ∧ ∀ V : Place k F, -D V ≤ ord V f := by
  have := finiteDimensional_riemannRochSpace₃ (k := k) D
  constructor
  · intro hpos
    have hne : Submodule.span k (LL D) ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at hpos
      omega
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp hne
    rw [mem_span_riemannRochSpace_iff] at hf
    exact ⟨f, hf0, hf.resolve_left hf0⟩
  · rintro ⟨f, hf0, hf⟩
    have hle : Submodule.span k {f} ≤ Submodule.span k (LL D) := by
      rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_span_riemannRochSpace_iff]
      exact Or.inr hf
    have := Submodule.finrank_mono hle
    rw [finrank_span_singleton hf0] at this
    omega

theorem finrank_riemannRochSpace_add_principalDivisor (D : Dv k F) {f : F} (hf : f ≠ 0) :
    finrank k (Submodule.span k (LL (D + principalDivisor₂ f))) = finrank k (Submodule.span k (LL D)) := by
  have hmap : (Submodule.span k (LL (D + principalDivisor₂ f))).map (LinearMap.mulRight k f) =
      Submodule.span k (LL D) := by
    ext h
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [mem_span_riemannRochSpace_iff] at hg ⊢
      rw [LinearMap.mulRight_apply]
      by_cases hg0 : g = 0
      · left
        rw [hg0, zero_mul]
      right
      intro V
      have := hg.resolve_left hg0 V
      rw [Finsupp.add_apply, principalDivisor_apply₃] at this
      rw [ord_mul V hg0 hf]
      linarith
    · intro hh
      refine ⟨h / f, ?_, by rw [LinearMap.mulRight_apply]; field_simp⟩
      rw [mem_span_riemannRochSpace_iff] at hh ⊢
      by_cases h0 : h = 0
      · left
        rw [h0, zero_div]
      right
      intro V
      rw [Finsupp.add_apply, principalDivisor_apply₃, ord_div V h0 hf]
      have := hh.resolve_left h0 V
      linarith
  rw [← hmap]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (mul_left_injective₀ hf) _))

end
end AbsoluteGrothendieck.ClassGroupPTorsion.C
