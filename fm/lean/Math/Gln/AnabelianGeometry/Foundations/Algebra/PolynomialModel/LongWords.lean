import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.LetterPolynomial
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.StablePartTransition

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

section
variable {R : Type} [CommRing R]

theorem degreeLT_free_finite_isCompl (n : ℕ) : Module.Free R (degreeLT R n) ∧ Module.Finite R (degreeLT R n) ∧
    ∃ C : Submodule R R[X], IsCompl (degreeLT R n) C := by
  refine ⟨Module.Free.of_equiv (degreeLTEquiv R n).symm, Module.Finite.equiv (degreeLTEquiv R n).symm, ?_⟩
  let f : R[X] →ₗ[R] degreeLT R n :=
    (degreeLTEquiv R n).symm.toLinearMap ∘ₗ LinearMap.pi (fun i : Fin n => lcoeff R (i : ℕ))
  have hf : ∀ x : degreeLT R n, f x = x := by
    intro x
    simp only [f, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    apply (LinearEquiv.symm_apply_eq _).mpr
    ext i
    rfl
  exact ⟨LinearMap.ker f, LinearMap.isCompl_of_proj hf⟩

theorem finite_degreeLT [Finite R] (n : ℕ) : Finite (degreeLT R n) :=
  Finite.of_equiv (Fin n → R) (degreeLTEquiv R n).toEquiv.symm

theorem natDegree_X_sub_one_le_one : (Polynomial.X - 1 : R[X]).natDegree ≤ 1 := by
  simpa using natDegree_X_sub_C_le (1 : R)

end

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem natDegree_letterPolynomial_le (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (d : SiV X) :
    (LetterPolynomial X om κ d).natDegree ≤ 3 * (qq X - 1) := by
  have h0 := (d 0).isLt
  have h1 := (d 1).isLt
  have h2 := (d 2).isLt
  unfold LetterPolynomial
  refine le_trans (natDegree_mul_le) ?_
  refine le_trans (add_le_add (natDegree_mul_le) (natDegree_pow_le)) ?_
  refine le_trans (add_le_add (add_le_add (natDegree_X_pow_le _) (natDegree_pow_le))
    (Nat.mul_le_mul_left _ (natDegree_X_sub_C_le _))) ?_
  have := Nat.mul_le_mul_left (d 1).val (natDegree_X_sub_one_le_one (R := BaseWittLevelRing X om κ))
  have h3 : (d 0).val + (d 1).val * 1 + (d 2).val * 1 ≤ 3 * (qq X - 1) := by omega
  omega

theorem natDegree_letterMultiplier_le (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (d : SiV X) :
    (ThreePointPowerPolynomial X om κ d).natDegree ≤ qq X ^ (κ - 1) * (3 * (qq X - 1)) := by
  rw [HV_eq_letterPolynomial_pow]
  exact le_trans natDegree_pow_le (Nat.mul_le_mul_left _ (natDegree_letterPolynomial_le X om κ d))

theorem natDegree_letter_operator_le (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (κ : ℕ) (d : SiV X)
    (P : (BaseWittLevelRing X om κ)[X]) (D : ℕ) (hP : P.natDegree ≤ D) :
    (TVk X om κ d P).natDegree ≤ (qq X ^ (κ - 1) * (3 * (qq X - 1)) + D) / qq X := by
  have hq := two_le_baseField_card X hX
  show (contract (positiveFieldSize X) (ThreePointPowerPolynomial X om κ d * P)).natDegree ≤ _
  rw [qv_eq_qq X hX]
  exact natDegree_contract _ (by omega) _ _
    (le_trans natDegree_mul_le (add_le_add (natDegree_letterMultiplier_le X om κ d) hP))

theorem mul_three_mul_sub_one_add_div (q e E : ℕ) (hq : 1 ≤ q) : (e * (3 * (q - 1)) + (3 * e + E)) / q = 3 * e + E / q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have : e * (3 * (r + 1 - 1)) + (3 * e + E) = (r + 1) * (3 * e) + E := by
    rw [Nat.add_sub_cancel]; ring
  rw [this, Nat.mul_add_div (by omega)]

end Hzk
end G
end PadicSections

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem mem_lattice_iff_natDegree_le (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (P : (TargetPolynomialModel X om).A κ) :
    P ∈ (TargetPolynomialModel X om).L κ ↔ natDegree (R := BaseWittLevelRing X om κ) P ≤ 3 * qq X ^ (κ - 1) :=
  mem_degreeLT_succ_iff_natDegree_le P _

theorem letter_operator_mem_lattice (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) :
    ∀ d κ, ∀ x ∈ (TargetPolynomialModel X om).L κ, (TargetPolynomialModel X om).T d κ x ∈ (TargetPolynomialModel X om).L κ := by
  intro d κ x hx
  rw [mem_lattice_iff_natDegree_le] at hx ⊢
  have h := natDegree_letter_operator_le X hX om κ d x _ hx
  have hq := two_le_baseField_card X hX
  rw [show 3 * qq X ^ (κ - 1) = 3 * qq X ^ (κ - 1) + 0 by rfl, mul_three_mul_sub_one_add_div _ _ _ (by omega)] at h
  simp only [Nat.zero_div, add_zero] at h
  exact h

theorem natDegree_word_operator_le (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (κ : ℕ) (u : List (SiV X)) :
    ∀ (P : (TargetPolynomialModel X om).A κ) (E : ℕ), natDegree (R := BaseWittLevelRing X om κ) P ≤ 3 * qq X ^ (κ - 1) + E →
      natDegree (R := BaseWittLevelRing X om κ) ((TargetPolynomialModel X om).ModelWordOperator κ u P) ≤ 3 * qq X ^ (κ - 1) + E / qq X ^ u.length := by
  have hq := two_le_baseField_card X hX
  induction u with
  | nil =>
    intro P E hP
    show natDegree (R := BaseWittLevelRing X om κ) P ≤ _
    simpa using hP
  | cons d u ih =>
    intro P E hP
    rw [twoAdicTraceWeights_cons]
    show natDegree (R := BaseWittLevelRing X om κ) ((TargetPolynomialModel X om).ModelWordOperator κ u ((TargetPolynomialModel X om).T d κ P)) ≤ _
    have h1 := natDegree_letter_operator_le X hX om κ d P _ hP
    rw [mul_three_mul_sub_one_add_div _ _ _ (by omega)] at h1
    have h2 := ih _ _ h1
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at h2
    simp only [List.length_cons]
    exact h2

theorem exists_word_operator_mem_lattice_of_le_length (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) :
    ∀ κ (x : (TargetPolynomialModel X om).A κ), ∃ n, ∀ u : List (SiV X), n ≤ u.length → (TargetPolynomialModel X om).ModelWordOperator κ u x ∈ (TargetPolynomialModel X om).L κ := by
  intro κ x
  have hq := two_le_baseField_card X hX
  refine ⟨natDegree (R := BaseWittLevelRing X om κ) x, fun u hu => ?_⟩
  rw [mem_lattice_iff_natDegree_le]
  have h := natDegree_word_operator_le X hX om κ u x (natDegree (R := BaseWittLevelRing X om κ) x) (by omega)
  have hlt : natDegree (R := BaseWittLevelRing X om κ) x < qq X ^ u.length := by
    calc natDegree (R := BaseWittLevelRing X om κ) x < 2 ^ natDegree (R := BaseWittLevelRing X om κ) x := Nat.lt_two_pow_self
      _ ≤ 2 ^ u.length := Nat.pow_le_pow_right (by omega) hu
      _ ≤ qq X ^ u.length := Nat.pow_le_pow_left hq _
  rw [Nat.div_eq_of_lt hlt, add_zero] at h
  exact h

end Hzk
end G
end PadicSections
