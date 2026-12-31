import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Spherical.BiinvariantFunctions
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.B2
open Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

private theorem e0 (A : Multiset Om) : A.esymm 0 = 1 := by simp [Multiset.esymm]
private theorem ec (a : Om) (A : Multiset Om) (j : ℕ) : (a ::ₘ A).esymm (j + 1) = A.esymm (j + 1) + a * A.esymm j := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.sum_map_mul_left]
private theorem ser (A : Multiset Om) : (PowerSeries.mk fun j => (-1) ^ j * A.esymm j) *
    (A.map fun a => PowerSeries.mk fun n => a ^ n).prod = 1 := by
  induction A using Multiset.induction_on with
  | empty =>
    ext n
    cases n <;> simp [Multiset.esymm, PowerSeries.coeff_one, Multiset.powersetCard_zero_right]
  | cons a A ih =>
    have h1 : (PowerSeries.mk fun j => (-1) ^ j * (a ::ₘ A).esymm j) =
        (PowerSeries.mk fun j => (-1) ^ j * A.esymm j) - PowerSeries.X * (PowerSeries.C a * PowerSeries.mk fun j => (-1) ^ j * A.esymm j) := by
      ext n
      cases n with
      | zero => simp [e0]
      | succ n => simp only [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ec]; ring
    have h2 : (PowerSeries.mk fun n => a ^ n) - PowerSeries.X * (PowerSeries.C a * PowerSeries.mk fun n => a ^ n) = 1 := by
      ext n
      cases n with
      | zero => simp
      | succ n =>
        simp only [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]
        simp [pow_succ']
    rw [h1, Multiset.map_cons, Multiset.prod_cons]
    linear_combination h2 + ((PowerSeries.mk fun n => a ^ n) - PowerSeries.X * (PowerSeries.C a * PowerSeries.mk fun n => a ^ n)) * ih
private theorem hz (A : Multiset Om) : FunctionFieldLFunctionRoots.hC A 0 = 1 := by
  have := congrArg (PowerSeries.coeff 0) (ser A)
  rw [PowerSeries.coeff_mul] at this
  simpa [e0, FunctionFieldLFunctionRoots.hC] using this
private theorem rel (A : Multiset Om) (hA : A.card = k) (r q : Om) (hr : r ^ 2 = q) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (-1) ^ j * q ^ j.choose 2 * (r ^ ((k - 1) * (n - j)) * FunctionFieldLFunctionRoots.hC A (n - j) *
      (r ^ (j * (k - j)) * A.esymm j)) = if n = 0 then 1 else 0 := by
  have := congrArg (fun x => r ^ ((k - 1) * n) * PowerSeries.coeff n x) (ser A)
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_one, Finset.mul_sum] at this
  refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (this.trans ?_)
  · by_cases h : j ≤ k
    · have e : (k - 1) * n = 2 * j.choose 2 + (k - 1) * (n - j) + j * (k - j) := by
        have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj'
        obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le h
        rw [hl, Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd]
        cases j with
        | zero => simp
        | succ j =>
          simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel, show j + 1 + l - 1 = j + l by omega]
          ring
      rw [e, ← hr, FunctionFieldLFunctionRoots.hC]
      ring
    · have : A.esymm j = 0 := by
        rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by omega)]; simp
      simp [this]
  · split_ifs with h <;> simp [h]
private theorem t0' (F : Fr O π ψ) {W : GL (Fin k) K → Om} (R : IsRightIntegralInvariant₄ O W) (g) : LocalHeckeOperator₄ O π 0 W g = W g :=
  doubleCosetOperator_eq_self (A := fun c => Len O π c 0 ∧ Lo.Int O (pw π 1 * c⁻¹)) (fun _ => ⟨fun h => length_zero_iff_mem_integralGeneralLinearSubgroup.1 h.1, fun h =>
    ⟨length_zero_iff_mem_integralGeneralLinearSubgroup.2 h, integral_matrix_mul ((integral_uniformizerDiagonal_iff_nonneg F).2 fun _ => zero_le_one) (int_of_mem_Kg (inv_mem h))⟩⟩) R g
private theorem tm (F : Fr O π ψ) (j : ℕ) (c : Om) (W : GL (Fin k) K → Om) (g) :
    LocalHeckeOperator₄ O π j (fun x => c * W x) g = c * LocalHeckeOperator₄ O π j W g := by
  have a := fun W' : GL (Fin k) K → Om =>
    doubleCosetOperator_eq_sum (A := fun c => Len O π c j ∧ Lo.Int O (pw π 1 * c⁻¹)) (pieri_fin F j) W' g
  exact (a fun x => c * W x).trans ((Finset.mul_sum _ _ _).symm.trans (congrArg (c * ·) (a W).symm))
private theorem tk (F : Fr O π ψ) {W : GL (Fin k) K → Om} (R : IsRightIntegralInvariant₄ O W) (g) : LocalHeckeOperator₄ O π k W g = W (g * pw π 1) := by
  have L : Len O π (pw π (1 : Fin k → ℤ)) k := (length_uniformizerDiagonal_iff F).2 ⟨fun _ => zero_le_one, by simp⟩
  obtain ⟨u, hu, e⟩ := pieri_out (O := O) (pw π (1 : Fin k → ℤ))
  unfold LocalHeckeOperator₄
  rw [finsum_eq_single _ (QuotientGroup.mk (pw π 1)), finsum_eq_if, e, if_pos, ← mul_assoc, R _ _ hu]
  · simpa using isIntegralBiinvariant_length_and_integral k (pw π 1) _ (one_mem _) _ hu ⟨L, by rw [mul_inv_cancel]; exact int_of_mem_Kg (one_mem _)⟩
  · intro c hc
    rw [finsum_eq_if, if_neg]
    rintro ⟨a, b⟩
    apply hc
    rw [← c.out_eq, Quotient.eq, QuotientGroup.leftRel_apply, ← pieriA_cen]
    refine mem_Kg_of_int_of_valuation_det b ?_
    have : O.valuation (pw π 1 * c.out⁻¹).val.det * O.valuation c.out.val.det = O.valuation π ^ k := by
      rw [← map_mul, ← det_mul, ← Units.val_mul, inv_mul_cancel_right, L.2]
    rw [a.2] at this
    exact (mul_eq_right₀ (pow_ne_zero _ (by simp))).1 this

theorem localZetaHeckeIdentity_of_iwasawa : ZMu → IwasawaCartanDecomposition → LocalZetaHeckeIdentity := by
  intro Z _ K _ O π Om _ ψ k F W A r R hA hr
  have := F.1
  have := F.2.2.2.1
  have hq : (Nat.card (κ O) : Om) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have key : ∀ n g, ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (Nat.card (κ O) : Om) ^ j.choose 2 *
      (LocalHeckeOperator₄ O π j (Zn O π (n - j) W) g - r ^ ((k - 1) * (n - j)) * FunctionFieldLFunctionRoots.hC A (n - j) * (r ^ (j * (k - j)) * A.esymm j * W g)) = 0 := by
    intro n g
    have a := (Z K O π Om ψ k F W n g R).2.1
    have b := congrArg (· * W g) (rel A hA r _ hr n)
    simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul] at b
    rw [← sub_eq_zero.2 (a.trans b.symm), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨⟨fun H n => ?_, fun H n => ?_⟩, tk F R⟩
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro g
    have a := key n g
    simp only [show ∀ m, Zn O π m W = _ from fun m => funext (H m), tm F] at a
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by rw [ih j (Finset.mem_range.1 hj), sub_self, mul_zero]] at a
    simpa [hz, hq, sub_eq_zero] using a
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro g
    have a := key n g
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j hj => by
      rw [show Zn O π (n - (j + 1)) W = _ from funext (ih _ (by have := Finset.mem_range.1 hj; omega)), tm F, H, sub_self, mul_zero],
      t0' F (W := Zn O π (n - 0) W) (doubleCosetOperator_rightInvariant (isIntegralBiinvariant_length _) R)] at a
    simpa [e0, sub_eq_zero] using a
end PadicSections.G.FunctionFieldLanglands.B2
