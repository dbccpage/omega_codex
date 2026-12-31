import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.FrobeniusStability

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ThetaStableTorsionSubmodule

open FrobeniusLevelData NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan

variable {X : FrobeniusLevelData}

theorem h_index_eq_y_pow (hX : X.IsFrobeniusLevelData) : (X.h X.ist : X.A) = X.Dt.y ^ (X.p ^ X.b) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hX; exact h

theorem H_index_eq_y_pow_mul (hX : X.IsFrobeniusLevelData) : X.H X.ist = X.Dt.y ^ (X.p ^ X.b * X.q ^ (X.κ - 1)) := by
  unfold FrobeniusLevelData.H; rw [h_index_eq_y_pow hX, ← pow_mul]

section
variable (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (D : Polynomial X.Wk) {La : Finset X.A}
  {S : X.A} (hC : IsIntegralLiftChoice X La S)
include hX hC

theorem S_mul_mem_Om {a : X.A} (ha : a ∈ ThetaIterateSpan X n0 x0 D La) : S * a ∈ ThetaIterateSpan X n0 x0 D La :=
  mul_mem_theta_image_of_frobenius_stable hX n0 x0 D hC (si_iterate_S_mem_R0 hX hC) ha

theorem S_pow_mul_mem_Om (n : ℕ) {a : X.A} (ha : a ∈ ThetaIterateSpan X n0 x0 D La) : S ^ n * a ∈ ThetaIterateSpan X n0 x0 D La := by
  induction n with
  | zero => simpa using ha
  | succ n ih => rw [pow_succ', mul_assoc]; exact S_mul_mem_Om hX n0 x0 D hC ih

theorem y_mul_mem_Om {a : X.A} (ha : a ∈ ThetaIterateSpan X n0 x0 D La) : X.Dt.y * a ∈ ThetaIterateSpan X n0 x0 D La :=
  mul_mem_theta_image_of_frobenius_stable hX n0 x0 D hC (si_iterate_y_mem_R0 hX hC) ha

theorem y_pow_mul_mem_Om (n : ℕ) {a : X.A} (ha : a ∈ ThetaIterateSpan X n0 x0 D La) :
    X.Dt.y ^ n * a ∈ ThetaIterateSpan X n0 x0 D La := by
  induction n with
  | zero => simpa using ha
  | succ n ih => rw [pow_succ', mul_assoc]; exact y_mul_mem_Om hX n0 x0 D hC ih

def TT : Submodule X.Wk X.A where
  carrier := {a | ∃ j : ℕ, S ^ j * a ∈ ThetaIterateSpan X n0 x0 D La}
  add_mem' := by
    rintro a b ⟨j, hj⟩ ⟨j', hj'⟩
    refine ⟨j + j', ?_⟩
    have e : S ^ (j + j') * (a + b) = S ^ j' * (S ^ j * a) + S ^ j * (S ^ j' * b) := by ring
    rw [e]
    exact add_mem (S_pow_mul_mem_Om hX n0 x0 D hC j' hj) (S_pow_mul_mem_Om hX n0 x0 D hC j hj')
  zero_mem' := ⟨0, by rw [mul_zero]; exact zero_mem _⟩
  smul_mem' := by
    rintro c a ⟨j, hj⟩
    exact ⟨j, by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hj⟩

theorem mem_TT {a : X.A} : a ∈ TT hX n0 x0 D hC ↔ ∃ j : ℕ, S ^ j * a ∈ ThetaIterateSpan X n0 x0 D La :=
  Iff.rfl

theorem mem_TT_of_mem_Om {a : X.A} (ha : a ∈ ThetaIterateSpan X n0 x0 D La) : a ∈ TT hX n0 x0 D hC :=
  ⟨0, by simpa using ha⟩

theorem TT_y {a : X.A} (ha : a ∈ TT hX n0 x0 D hC) : X.Dt.y * a ∈ TT hX n0 x0 D hC := by
  obtain ⟨j, hj⟩ := ha
  exact ⟨j, by rw [mul_left_comm]; exact y_mul_mem_Om hX n0 x0 D hC hj⟩

theorem TT_yn (n : ℕ) {a : X.A} (ha : a ∈ TT hX n0 x0 D hC) :
    X.Dt.y ^ n * a ∈ TT hX n0 x0 D hC := by
  induction n with
  | zero => simpa using ha
  | succ n ih => rw [pow_succ', mul_assoc]; exact TT_y hX n0 x0 D hC ih

theorem theta_zero_mem_torsion {a : X.A} (ha : a ∈ TT hX n0 x0 D hC) :
    X.ThetaOperator₂ n0 x0 0 a ∈ TT hX n0 x0 D hC := by
  obtain ⟨j, hj⟩ := ha
  obtain ⟨s, hs, rfl⟩ := s_ex hC
  refine ⟨j, ?_⟩
  have hsi : X.Dt.si^[n0] ((s ^ (X.q ^ (X.κ - 1))) ^ j) =
      ((s ^ (X.q ^ (X.κ - 1))) ^ j) ^ (X.q ^ n0) := by
    rw [frobenius_iterate_eq_pow_pow n0 _ (by rw [map_pow, PAdicIdealPowers.si_pow_q_pow_pred_eq_pow_q hX s]; ring)]
  rw [← theta_frobenius_iterate_mul, hsi]
  apply Th_zero_mem_Om hX
  have e : ((s ^ (X.q ^ (X.κ - 1))) ^ j) ^ (X.q ^ n0) * a =
      ((s ^ (X.q ^ (X.κ - 1))) ^ j) ^ (X.q ^ n0 - 1) * ((s ^ (X.q ^ (X.κ - 1))) ^ j * a) := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by
      have := X.nz; exact Nat.pos_of_ne_zero (NeZero.ne _)))]
  rw [e, ← pow_mul]
  exact S_pow_mul_mem_Om hX n0 x0 D hC _ hj

theorem TT_Th (i : ℕ) {a : X.A} (ha : a ∈ TT hX n0 x0 D hC) :
    X.ThetaOperator₂ n0 x0 i a ∈ TT hX n0 x0 D hC := by
  rw [Th_i, H_index_eq_y_pow_mul hX, ← pow_mul]
  exact theta_zero_mem_torsion hX n0 x0 D hC (TT_yn hX n0 x0 D hC _ ha)

end

end ThetaStableTorsionSubmodule
end Hzk
end G
end PadicSections
