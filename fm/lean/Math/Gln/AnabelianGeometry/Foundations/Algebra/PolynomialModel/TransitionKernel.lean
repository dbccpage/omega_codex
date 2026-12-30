import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.TransitionSurjective

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem map_red_letterPolynomial_pow (X : Src K) (om : TeichmullerMapData X.k p) (m : ℕ) (d : SiV X) :
    (LetterPolynomial X om (m + 2) d ^ (qq X ^ m)).map (TruncatedWittModel.red (W0 X om) (p : W0 X om) (m + 1)) =
      ThreePointPowerPolynomial X om (m + 1) d := by
  rw [Polynomial.map_pow, map_red_letterPolynomial, HV_eq_letterPolynomial_pow, Nat.add_sub_cancel]

theorem transition_letter_operator_comm (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) :
    ∀ d κ (x : (TargetPolynomialModel X om).A (κ + 1)),
      (TargetPolynomialModel X om).ps κ ((TargetPolynomialModel X om).T d (κ + 1) x) = (TargetPolynomialModel X om).T d κ ((TargetPolynomialModel X om).ps κ x) := by
  intro d κ
  cases κ with
  | zero => intro x; exact (polynomial_level_zero_eq_zero X om _).trans (polynomial_level_zero_eq_zero X om _).symm
  | succ m =>
    show ∀ x : (BaseWittLevelRing X om (m + 2))[X],
      (contract (positiveFieldSize X) (contract (positiveFieldSize X) (ThreePointPowerPolynomial X om (m + 2) d * x))).map (TruncatedWittModel.red (W0 X om) (p : W0 X om) (m + 1)) =
        contract (positiveFieldSize X) (ThreePointPowerPolynomial X om (m + 1) d *
          (contract (positiveFieldSize X) x).map (TruncatedWittModel.red (W0 X om) (p : W0 X om) (m + 1)))
    intro x
    have hq := two_le_baseField_card X hX
    obtain ⟨E, hE⟩ := letterPolynomial_pow_eq_expand_add_prime_pow_mul X hX om (m + 1) (by omega) d
    rw [Nat.add_sub_cancel] at hE
    rw [hE, qv_eq_qq X hX]
    rw [add_mul, polynomial_contract_add _ (by omega), contract_expand_mul₂ _ (by omega), mul_assoc,
      contract_C_mul _ (by omega), polynomial_contract_add _ (by omega),
      contract_C_mul _ (by omega), Polynomial.map_add, Polynomial.map_mul, map_C, reduction_mk_p_pow_eq_zero,
      C_0, zero_mul, add_zero, polynomial_map_contract _ _ (by omega), Polynomial.map_mul, map_red_letterPolynomial_pow]

theorem mem_span_p_pow_of_reduction_eq_zero (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (c : BaseWittLevelRing X om (κ + 1))
    (hc : TruncatedWittModel.red (W0 X om) (p : W0 X om) κ c = 0) :
    c ∈ Ideal.span {(Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (κ + 1)}) ((p : W0 X om) ^ κ) : BaseWittLevelRing X om (κ + 1))} := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  simp only [TruncatedWittModel.red, Ideal.Quotient.factor_mk] at hc
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc)
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem HzkTaMvD_key (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) :
    ∀ d κ, ∀ x ∈ (TargetPolynomialModel X om).L (κ + 1), (TargetPolynomialModel X om).ps κ x = 0 → ∃ w : (TargetPolynomialModel X om).A (κ + 1),
      (TargetPolynomialModel X om).T d (κ + 1) x = (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (κ + 1)}) ((p : W0 X om) ^ κ) :
        BaseWittLevelRing X om (κ + 1)) • w := by
  intro d κ
  cases κ with
  | zero =>
    intro x _ _
    exact ⟨(TargetPolynomialModel X om).T d 1 x, by rw [pow_zero, map_one, one_smul]⟩
  | succ m =>
    show ∀ x : (BaseWittLevelRing X om (m + 2))[X], x ∈ (TargetPolynomialModel X om).L (m + 2) →
      (contract (positiveFieldSize X) x).map (TruncatedWittModel.red (W0 X om) (p : W0 X om) (m + 1)) = 0 →
      ∃ w : (BaseWittLevelRing X om (m + 2))[X], contract (positiveFieldSize X) (ThreePointPowerPolynomial X om (m + 2) d * x) =
        (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (m + 2)}) ((p : W0 X om) ^ (m + 1)) : BaseWittLevelRing X om (m + 2)) • w
    intro x _ h0
    have hq := two_le_baseField_card X hX
    set π : BaseWittLevelRing X om (m + 2) := Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (m + 2)}) ((p : W0 X om) ^ (m + 1))
    have hmem : contract (positiveFieldSize X) x ∈ Ideal.map (C : BaseWittLevelRing X om (m + 2) →+* _) (Ideal.span {π}) := by
      rw [Ideal.mem_map_C_iff]
      intro n
      apply mem_span_p_pow_of_reduction_eq_zero X om (m + 1)
      have := congrArg (fun P => Polynomial.coeff P n) h0
      simpa [coeff_map] using this
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hmem
    obtain ⟨y, hy⟩ := hmem
    obtain ⟨E, hE⟩ := letterPolynomial_pow_eq_expand_add_prime_pow_mul X hX om (m + 1) (by omega) d
    refine ⟨LetterPolynomial X om (m + 2) d ^ (qq X ^ m) * y + contract (positiveFieldSize X) (E * x), ?_⟩
    rw [Nat.add_sub_cancel] at hE
    rw [hE, qv_eq_qq X hX] at *
    rw [add_mul, polynomial_contract_add _ (by omega), contract_expand_mul₂ _ (by omega), mul_assoc,
      contract_C_mul _ (by omega), hy, smul_eq_C_mul]
    ring

end Hzk
end G
end PadicSections
