import Gln.AnabelianGeometry.Foundations.Valuations.UnipotenceAtPlaces.NonunitAtPlace

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PlaceResidueClaim

open FrobeniusLevelData Polynomial NilpotenceDefinitions FrobeniusIteratesInSpan LocalizedSubring ThetaIterateSubring ReductionKernel NonunitAtPlace

variable {X : FrobeniusLevelData} {La : Finset X.A} {S : X.A}

def T (La : Finset X.A) (s f : X.K) (hs : s ∈ X.red '' (R0 X La : Set X.A))
    (hf : f ∈ X.red '' (R0 X La : Set X.A)) (hC : IsIntegralLiftChoice X La S) : Subring X.K where
  carrier := {z | ∃ g ∈ X.red '' (R0 X La : Set X.A), ∃ a b : ℕ, z * s ^ a * f ^ b = g}
  mul_mem' := by
    rintro z z' ⟨g, ⟨g1, hg1, rfl⟩, a, b, h⟩ ⟨g', ⟨g2, hg2, rfl⟩, a', b', h'⟩
    refine ⟨X.red (g1 * g2), ⟨_, mul_mem' hC hg1 hg2, rfl⟩, a + a', b + b', ?_⟩
    rw [map_mul]; linear_combination (z' * s ^ a' * f ^ b') * h + X.red g1 * h'
  one_mem' := ⟨1, ⟨1, one_mem hC, map_one _⟩, 0, 0, by simp⟩
  add_mem' := by
    rintro z z' ⟨g, ⟨g1, hg1, rfl⟩, a, b, h⟩ ⟨g', ⟨g2, hg2, rfl⟩, a', b', h'⟩
    obtain ⟨s1, hs1, rfl⟩ := hs
    obtain ⟨f1, hf1, rfl⟩ := hf
    refine ⟨X.red (g1 * s1 ^ a' * f1 ^ b' + g2 * s1 ^ a * f1 ^ b),
      ⟨_, add_mem (mul_mem' hC (mul_mem' hC hg1 (pow_mem' hC hs1 _)) (pow_mem' hC hf1 _))
        (mul_mem' hC (mul_mem' hC hg2 (pow_mem' hC hs1 _)) (pow_mem' hC hf1 _)), rfl⟩,
      a + a', b + b', ?_⟩
    simp only [map_add, map_mul, map_pow]
    linear_combination (X.red s1 ^ a' * X.red f1 ^ b') * h + (X.red s1 ^ a * X.red f1 ^ b) * h'
  zero_mem' := ⟨0, ⟨0, zero_mem _, map_zero _⟩, 0, 0, by simp⟩
  neg_mem' := by
    rintro z ⟨g, ⟨g1, hg1, rfl⟩, a, b, h⟩
    exact ⟨X.red (-g1), ⟨_, neg_mem hg1, rfl⟩, a, b, by rw [map_neg, ← h]; ring⟩

theorem claim (hX : X.IsFrobeniusLevelData) (hC : IsIntegralLiftChoice X La S) (u u' : List (Fin X.t → ℕ)) (hp : u.Perm u') (i : ℕ)
    (hi : S ^ i * ((∏ j, X.H j ^ PsiSemilinearData.xw X.q u j) * (∏ j, InverseGeneratorPower j ^ PsiSemilinearData.xw X.q u' j)) ∈ R0 X La) :
    ∃ (a b : ℕ) (g : X.A), g ∈ R0 X La ∧
      X.red (S ^ a * (S ^ i * ((∏ j, X.H j ^ PsiSemilinearData.xw X.q u j) * (∏ j, InverseGeneratorPower j ^ PsiSemilinearData.xw X.q u' j)) -
        S ^ i) ^ b - X.EvalAtCoordinate X.D0 * g) = 0 := by
  set ε := S ^ i * ((∏ j, X.H j ^ PsiSemilinearData.xw X.q u j) * (∏ j, InverseGeneratorPower j ^ PsiSemilinearData.xw X.q u' j)) - S ^ i
    with hε
  have hεR : ε ∈ R0 X La := sub_mem hi (pow_mem' hC (S_mem hC) i)
  by_cases hf0 : X.red ε = 0
  · exact ⟨0, 1, 0, zero_mem _, by simp [hf0]⟩
  have hsO : X.red S ∈ X.red '' (R0 X La : Set X.A) := ⟨S, S_mem hC, rfl⟩
  have hfO : X.red ε ∈ X.red '' (R0 X La : Set X.A) := ⟨ε, hεR, rfl⟩
  have hd0R : X.EvalAtCoordinate X.D0 ∈ R0 X La := by rw [FrobeniusIterateAeval.Dy_eq_aeval]; exact aeval_R0 hC _
  let TT' := T La (X.red S) (X.red ε) hsO hfO hC
  have hOT : ∀ r ∈ R0 X La, X.red r ∈ TT' := fun r hr => ⟨X.red r, ⟨r, hr, rfl⟩, 0, 0, by simp⟩
  let dT : TT' := ⟨X.red (X.EvalAtCoordinate X.D0), hOT _ hd0R⟩
  by_cases hI : Ideal.span {dT} = ⊤
  · obtain ⟨z, hz⟩ := (Ideal.span_singleton_eq_top.1 hI).exists_left_inv
    obtain ⟨g, ⟨g1, hg1, rfl⟩, a, b, he⟩ := z.2
    refine ⟨a, b, g1, hg1, ?_⟩
    have hzd : (z : X.K) * X.red (X.EvalAtCoordinate X.D0) = 1 := congrArg Subtype.val hz
    rw [map_sub, map_mul, map_mul, map_pow, map_pow]
    linear_combination (-(X.red S ^ a * X.red ε ^ b)) * hzd + X.red (X.EvalAtCoordinate X.D0) * he
  · exfalso
    obtain ⟨V, hTV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    have hV : ∀ z ∈ TT', z ∈ V := fun z hz => hTV hz
    have hs0 := red_ne_zero_of_ch hC
    apply no_place hX hC u u' hp i V (hV _ (hOT _ (y_mem hC))) (hV _ (hOT _ (S_mem hC)))
      (hV _ ⟨1, ⟨1, one_mem hC, map_one _⟩, 1, 0, by rw [pow_one, pow_zero, mul_one,
        inv_mul_cancel₀ hs0]⟩)
      (hIV ⟨dT, Ideal.mem_span_singleton_self dT, rfl⟩)
      (hV _ (hOT _ hεR))
      (hV _ ⟨1, ⟨1, one_mem hC, map_one _⟩, 0, 1, by rw [pow_one, pow_zero, mul_one,
        inv_mul_cancel₀ hf0]⟩) hf0

theorem g1P : ThetaUnipotentCondition.G1P := by
  intro X hX n0 x0 hG La S hC u u' hp
  obtain ⟨hS1, -, -⟩ := sg_prod_H_pow_and_sg_inverse hX hC (PsiSemilinearData.xw X.q u)
  obtain ⟨-, hS2', -⟩ := sg_prod_H_pow_and_sg_inverse hX hC (PsiSemilinearData.xw X.q u')
  set ρ := (∏ j, X.H j ^ PsiSemilinearData.xw X.q u j) * (∏ j, InverseGeneratorPower j ^ PsiSemilinearData.xw X.q u' j) with hρ
  obtain ⟨i, hi⟩ : ρ ∈ LocalizedAwaySubring hC := (LocalizedAwaySubring hC).mul_mem (hS1 0) (hS2' 0)
  obtain ⟨a, b, g, hg, hred⟩ := claim hX hC u u' hp i hi
  have hSu : IsUnit S := by obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hC; exact h
  obtain ⟨Si, hSi⟩ := hSu.exists_right_inv
  have hSiR : Si ∈ LocalizedAwaySubring hC := S_inv_mem hC hSi
  have hd0R : X.EvalAtCoordinate X.D0 ∈ R0 X La := by rw [FrobeniusIterateAeval.Dy_eq_aeval]; exact aeval_R0 hC _
  set π0 := S ^ a * (S ^ i * ρ - S ^ i) ^ b - X.EvalAtCoordinate X.D0 * g with hπ0
  have hπ0R : π0 ∈ LocalizedAwaySubring hC := R0_le hC (sub_mem (mul_mem' hC (pow_mem' hC (S_mem hC) _)
    (pow_mem' hC (sub_mem hi (pow_mem' hC (S_mem hC) i)) _)) (mul_mem' hC hd0R hg))
  have hπ0p : π0 ∈ X.pA := (red_eq_zero hX).1 hred
  refine ⟨b, Si ^ (a + i * b) * g, Si ^ (a + i * b) * π0,
    (LocalizedAwaySubring hC).mul_mem ((LocalizedAwaySubring hC).pow_mem hSiR _) (R0_le hC hg),
    (LocalizedAwaySubring hC).mul_mem ((LocalizedAwaySubring hC).pow_mem hSiR _) hπ0R, Ideal.mul_mem_left _ _ hπ0p, ?_⟩
  have hN : (S * Si) ^ (a + i * b) = 1 := by rw [hSi, one_pow]
  have hε : (S ^ i * ρ - S ^ i) ^ b = S ^ (i * b) * (ρ - 1) ^ b := by
    rw [show S ^ i * ρ - S ^ i = S ^ i * (ρ - 1) by ring, mul_pow, ← pow_mul]
  rw [hπ0, hε]
  linear_combination (-(ρ - 1) ^ b) * hN

end PlaceResidueClaim
end Hzk
end G
end PadicSections
