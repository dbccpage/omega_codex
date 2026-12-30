import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.DigitExpansion

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem digitWordValue_eq_sum_range {ι : Type} {q : ℕ} (u : List (ι → ℕ)) (i : ι) :
    DigitWordValue q u i = ∑ pos ∈ Finset.range u.length, (u.getD pos 0) i * q ^ pos := by
  induction u with
  | nil => simp [DigitWordValue]
  | cons d u ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [DigitWordValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih, List.getD_cons_succ,
      List.getD_cons_zero, pow_zero, mul_one, Finset.mul_sum, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun pos _ => ?_
    ring

theorem sum_digits_mul_pow_eq_mod (q i : ℕ) (n : ℕ) :
    ∑ pos ∈ Finset.range n, (i / q ^ pos % q) * q ^ pos = i % q ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]
    ring

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))

def LetterToNat (d : LetterTuple X) : Idx X.J X.t → ℕ := fun i => (d i : ℕ)

theorem twoAdicTraceWeights_eq_map_letterToNat (hGt : Gt.IsGeometricModel) (κ : ℕ) (u : List (LetterTuple X)) (x : Gt.A (κ + 1)) :
    Gt.toModel.ModelWordOperator (κ + 1) u x = TwI X om Gt κ (u.map (LetterToNat X)) x := by
  obtain ⟨-, -, -, -, -, -, -, -, hT, -⟩ := hGt
  unfold Model.ModelWordOperator TwI
  have key : ∀ (B : Module.End (Wkk X om (κ + 1)) (Gt.A (κ + 1))) (y : Gt.A (κ + 1)), B x = y →
      (u.foldl (fun B d => Gt.T d (κ + 1) * B) B) x =
        (u.map (LetterToNat X)).foldl
          (fun c d => PsiSemilinearData.psi (Gt.D (κ + 1)) ((∏ j, Gt.H (κ + 1) j ^ d j) * c)) y := by
    induction u with
    | nil => intro B y h; simpa using h
    | cons d u ih =>
      intro B y h
      rw [List.foldl_cons, List.map_cons, List.foldl_cons]
      apply ih
      rw [Module.End.mul_apply, h, hT]
      rfl
  exact key 1 x rfl

theorem wordOperator_eq_iterate_psi_prod_pow (hGt : Gt.IsGeometricModel) (κ : ℕ) (u : List (LetterTuple X)) (x : Gt.A (κ + 1)) :
    Gt.toModel.ModelWordOperator (κ + 1) u x = (PsiSemilinearData.psi (Gt.D (κ + 1)))^[u.length]
      ((∏ j, Gt.H (κ + 1) j ^ DigitWordValue (qq X) (u.map (LetterToNat X)) j) * x) := by
  rw [twoAdicTraceWeights_eq_map_letterToNat X om Gt hGt, TwI, foldl_psi_eq_iterate_digitWordValue _ _ (hGt.2.1 (κ + 1)), List.length_map]

end

end Hzk
end G
end PadicSections
