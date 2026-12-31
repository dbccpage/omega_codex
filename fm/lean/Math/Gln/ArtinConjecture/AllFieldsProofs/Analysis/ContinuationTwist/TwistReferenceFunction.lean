import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Twist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ContinuationTwist.ReferenceWeightShift
open _root_.ArtinAllFields _root_.ArtinAllFields.EF _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L IsLocalRing
open ArtinSoluble.L.Loc (Curve Model Z2)
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]
set_option linter.unusedSectionVars false

theorem exists_unit {q : ℚ_[p]} (h : q ≠ 0) : ∃ (u : ℤ_[p]ˣ) (d : ℤ), q = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ d := by
  have pp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have p0 : (p : ℚ_[p]) ^ q.valuation ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have n1 : ‖q / (p : ℚ_[p]) ^ q.valuation‖ = 1 := by
    rw [norm_div, Padic.norm_eq_zpow_neg_valuation h, Padic.norm_p_zpow, div_self (zpow_ne_zero _ pp.ne')]
  exact ⟨PadicInt.mkUnits n1, q.valuation, by simp [PadicInt.mkUnits, div_mul_cancel₀ _ p0]⟩

theorem cyc_eq {z : K} {u : ℤ_[p]ˣ} {d : ℤ} (h : Algebra.norm ℚ_[p] z = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ d) : EF.Op.cyc z = u.val := by
  have p0 : (p : ℚ_[p]) ^ d ≠ 0 := zpow_ne_zero _ (NeZero.ne _)
  have v := Padic.norm_eq_zpow_neg_valuation (mul_ne_zero (PadicInt.coe_ne_zero.2 u.ne_zero) p0)
  rw [norm_mul, ← PadicInt.norm_def, PadicInt.norm_units, one_mul, Padic.norm_p_zpow,
    zpow_right_inj₀ (Nat.cast_pos.2 (NeZero.pos p)) (Nat.cast_ne_one.2 (Fact.out : p.Prime).ne_one), neg_inj] at v
  rw [EF.Op.cyc, h, ← v, mul_div_cancel_right₀ _ p0]; exact Function.leftInverse_invFun (f := fun z : ℤ_[p] => (z : ℚ_[p])) Subtype.val_injective _

theorem cyc_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : EF.Op.cyc (x * y) = EF.Op.cyc x * EF.Op.cyc y := by
  obtain ⟨u, a, hu⟩ := exists_unit ((Algebra.norm_ne_zero_iff (R := ℚ_[p])).2 hx)
  obtain ⟨u', b, hu'⟩ := exists_unit ((Algebra.norm_ne_zero_iff (R := ℚ_[p])).2 hy)
  have e : Algebra.norm ℚ_[p] (x * y) = ((u * u' : ℤ_[p]ˣ).val : ℚ_[p]) * (p : ℚ_[p]) ^ (a + b) := by
    rw [map_mul, hu, hu', zpow_add₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), Units.val_mul, PadicInt.coe_mul]; ring
  rw [cyc_eq e, cyc_eq hu, cyc_eq hu', Units.val_mul]

theorem cyc_one : EF.Op.cyc (1 : K) = 1 := by
  simpa using cyc_eq (K := K) (z := 1) (u := 1) (d := 0) (by simp)

theorem cycPow_add {z : K} (hz : z ≠ 0) (a b : ℤ) : cycPow (a + b) z = cycPow a z * cycPow b z := by
  simp only [cycPow, zpow_add₀ hz, cyc_mul (zpow_ne_zero a hz) (zpow_ne_zero b hz), map_mul]

theorem cycPow_inv_mul {z : K} (hz : z ≠ 0) (k : ℤ) : cycPow k z⁻¹ * cycPow k z = 1 := by
  have z0 : z ^ k ≠ 0 := zpow_ne_zero k hz
  rw [cycPow, cycPow, ← map_mul, inv_zpow, ← cyc_mul (inv_ne_zero z0) z0, inv_mul_cancel₀ z0, cyc_one, map_one]

section
variable [Fact (7 ≤ p)] [NeZero N]

theorem norm_det_eq_one_of_mem_iwahori {x : GL (Fin N) K} (hx : x ∈ iwahoriSubgroup₈ K N) : ‖((x.det : Kˣ) : K)‖ = 1 := by
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact hy.1.2
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul, Units.val_mul, norm_mul, ha, hb, one_mul]
  | inv a _ ha => rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, ha, inv_one]

theorem det_inv_ne (x : GL (Fin N) K) : (x⁻¹ : GL (Fin N) K).val.det ≠ 0 := by
  simpa using (Matrix.GeneralLinearGroup.det x⁻¹).ne_zero

theorem det_inv_eq (x : GL (Fin N) K) : (x⁻¹ : GL (Fin N) K).val.det = ((x.det : Kˣ) : K)⁻¹ := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, map_inv, Units.val_inv_eq_inv_val]

theorem sub_last (x : GL (Fin N) K) (i : Fin N) (h : ¬ (i.1 + 1 < N)) :
    ((x⁻¹ : GL (Fin N) K).val.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det = (x⁻¹ : GL (Fin N) K).val.det := by
  have e : i.1 + 1 = N := by omega
  have : (Fin.castLE i.2 : Fin (i.1 + 1) → Fin N) = finCongr e := funext fun j => Fin.ext rfl
  rw [this, Matrix.det_submatrix_equiv_self]

variable (Λ : Type) [CommRing Λ] [Algebra (Z2 p) Λ]

theorem referenceFunction_add_weight (w : Fin N → ℤ) (k : ℤ) (x : GL (Fin N) K) :
    ref Λ (w · + k) x = algebraMap (Z2 p) Λ (cycPow k (x⁻¹ : GL (Fin N) K).val.det) * ref Λ w x := by
  classical
  simp only [ref]
  split_ifs with hx
  · rw [← map_mul]; congr 1
    have step (i : Fin N) : cycPow (w i + k + i - if h : i.1 + 1 < N then w ⟨_, h⟩ + k + i + 1 else 0)
        ((x⁻¹ : GL (Fin N) K).val.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det =
        cycPow (w i + i - if h : i.1 + 1 < N then w ⟨_, h⟩ + i + 1 else 0)
          ((x⁻¹ : GL (Fin N) K).val.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det *
        (if i.1 + 1 < N then 1 else cycPow k (x⁻¹ : GL (Fin N) K).val.det) := by
      by_cases h : i.1 + 1 < N
      · simp only [h, dif_pos, if_true, mul_one]; congr 1; ring
      · simp only [h, dif_neg, if_false, not_false_eq_true]
        rw [show w i + k + (i : ℤ) - 0 = (w i + i - 0) + k by ring, cycPow_add (by rw [sub_last x i h]; exact det_inv_ne x), sub_last x i h]
    rw [Finset.prod_congr rfl fun i _ => step i, Finset.prod_mul_distrib, mul_comm]
    congr 1
    have hN : N - 1 < N := Nat.sub_lt (NeZero.pos N) one_pos
    rw [Finset.prod_eq_single (⟨N - 1, hN⟩ : Fin N) (fun b _ hb => by
      have : b.1 ≠ N - 1 := fun e => hb (Fin.ext e)
      simp only [show b.1 + 1 < N by omega, if_true]) (by simp)]
    simp only [show ¬ (N - 1 + 1 < N) by omega, if_false]
  · rw [mul_zero]

end

section
variable [Fact (7 ≤ p)] [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Vec.Site K E)
  {R : Type} [CommRing R] [CA.IsCNL R] [PComplete p R] [Algebra (Z2 p) R]

theorem ref_add_eq_twist (η : G →* Rˣ) {k : ℤ} (hk : ∀ z : Kˣ, ‖(z : K)‖ = 1 → (η (S.π z) : R) = algebraMap _ R (cycPow k (z : K)))
    (w : Fin N → ℤ) : ref R (w · + k) = ContinuationRules.twistByDetCharacter S (ref R w) η := by
  funext x
  rw [referenceFunction_add_weight, ContinuationRules.twistByDetCharacter]
  by_cases hx : x ∈ iwahoriSubgroup₈ K N
  · congr 1
    symm
    rw [map_inv]
    apply Units.inv_eq_of_mul_eq_one_left
    rw [hk _ (norm_det_eq_one_of_mem_iwahori hx), ← map_mul, det_inv_eq, cycPow_inv_mul (Units.ne_zero _), map_one]
  · have : ref R w x = 0 := by classical simp only [ref]; rw [if_neg hx]
    rw [this, mul_zero, mul_zero]
end

end ArtinAllFieldsProofs.ContinuationTwist.ReferenceWeightShift
