import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.UltrametricDeterminant
import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.Main
set_option autoImplicit false
open MeasureTheory Matrix Filter NumberField
noncomputable section
namespace ArtinGaloisProofs.UltrametricDiagonalRatios
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.DeepPlaceGluing

theorem chain (m : ℕ) (r : Fin (m + 1) → ℝ) (M0 : ℝ) (h1 : 1 ≤ M0)
    (hs : ∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1), r i ≤ M0 * r ⟨i.val + 1, hi⟩ ∧ r ⟨i.val + 1, hi⟩ ≤ M0 * r i) :
    ∀ d (i : ℕ) (h : i + d < m + 1), r ⟨i, by omega⟩ ≤ M0 ^ d * r ⟨i + d, h⟩ ∧ r ⟨i + d, h⟩ ≤ M0 ^ d * r ⟨i, by omega⟩ := by
  have h0 : 0 ≤ M0 := by linarith
  intro d
  induction d with
  | zero => intro i h; simp
  | succ d ih =>
    intro i h
    obtain ⟨a1, a2⟩ := ih i (by omega)
    obtain ⟨b1, b2⟩ := hs ⟨i + d, by omega⟩ (by simp; omega)
    have e : (⟨(⟨i + d, by omega⟩ : Fin (m + 1)).val + 1, by simp; omega⟩ : Fin (m + 1)) = ⟨i + (d + 1), h⟩ := by
      ext; simp; omega
    rw [e] at b1 b2
    constructor
    · calc r ⟨i, _⟩ ≤ M0 ^ d * r ⟨i + d, _⟩ := a1
        _ ≤ M0 ^ d * (M0 * r ⟨i + (d + 1), h⟩) := mul_le_mul_of_nonneg_left b1 (pow_nonneg h0 _)
        _ = M0 ^ (d + 1) * r ⟨i + (d + 1), h⟩ := by ring
    · calc r ⟨i + (d + 1), h⟩ ≤ M0 * r ⟨i + d, _⟩ := b2
        _ ≤ M0 * (M0 ^ d * r ⟨i, _⟩) := mul_le_mul_of_nonneg_left a2 h0
        _ = M0 ^ (d + 1) * r ⟨i, _⟩ := by ring

theorem chain_all (m : ℕ) (r : Fin (m + 1) → ℝ) (M0 : ℝ) (h1 : 1 ≤ M0) (hr : ∀ i, 0 ≤ r i)
    (hs : ∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1), r i ≤ M0 * r ⟨i.val + 1, hi⟩ ∧ r ⟨i.val + 1, hi⟩ ≤ M0 * r i)
    (a b : Fin (m + 1)) : r a ≤ M0 ^ m * r b := by
  rcases le_total a.val b.val with hab | hab
  · obtain ⟨h, -⟩ := chain m r M0 h1 hs (b.val - a.val) a.val (by omega)
    have ea : (⟨a.val, by omega⟩ : Fin (m + 1)) = a := rfl
    have eb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b := by ext; simp; omega
    rw [ea, eb] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) (hr b))
  · obtain ⟨-, h⟩ := chain m r M0 h1 hs (a.val - b.val) b.val (by omega)
    have ea : (⟨b.val, by omega⟩ : Fin (m + 1)) = b := rfl
    have eb : (⟨b.val + (a.val - b.val), by omega⟩ : Fin (m + 1)) = a := by ext; simp; omega
    rw [ea, eb] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) (hr b))

theorem rpow_eq (q : ℝ) (hq : 0 < q) (e a b : ℕ) :
    q ^ ((e : ℝ) * ((b : ℝ) - a)) = (q ^ e) ^ b / (q ^ e) ^ a := by
  rw [← pow_mul, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hq]
  congr 1
  push_cast
  ring

theorem ratio {x : LocalCorrespondence.LF} {m : ℕ} (t : Fin (m + 1) → x.Kˣ) (c C q : ℝ) (hc : 0 < c) (hq : 0 < q) (e : ℕ)
    (ht : ∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
      c * q ^ e ≤ ‖((t i : x.K) / (t ⟨i.val + 1, hi⟩ : x.K))‖ ∧ ‖((t i : x.K) / (t ⟨i.val + 1, hi⟩ : x.K))‖ ≤ C * q ^ e)
    (a b : Fin (m + 1)) :
    ‖(t a : x.K)‖ / ‖(t b : x.K)‖ ≤ (max 1 (max C c⁻¹)) ^ m * q ^ ((e : ℝ) * ((b.val : ℝ) - a.val)) := by
  set M0 := max 1 (max C c⁻¹) with hM0
  set Q : ℝ := q ^ e with hQ
  have hQ0 : 0 < Q := pow_pos hq _
  have hpos : ∀ i, 0 < ‖(t i : x.K)‖ := fun i => norm_pos_iff.2 (t i).ne_zero
  have h1 : 1 ≤ M0 := le_max_left _ _
  have hs : ∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
      (fun j : Fin (m + 1) => ‖(t j : x.K)‖ * Q ^ j.val) i ≤ M0 * (fun j : Fin (m + 1) => ‖(t j : x.K)‖ * Q ^ j.val) ⟨i.val + 1, hi⟩ ∧
      (fun j : Fin (m + 1) => ‖(t j : x.K)‖ * Q ^ j.val) ⟨i.val + 1, hi⟩ ≤ M0 * (fun j : Fin (m + 1) => ‖(t j : x.K)‖ * Q ^ j.val) i := by
    intro i hi
    obtain ⟨l, u⟩ := ht i hi
    rw [norm_div, le_div_iff₀ (hpos _)] at l
    rw [norm_div, div_le_iff₀ (hpos _)] at u
    simp only
    have hQi : 0 ≤ Q ^ i.val := (pow_pos hQ0 _).le
    constructor
    · calc ‖(t i : x.K)‖ * Q ^ i.val ≤ C * Q * ‖(t ⟨i.val + 1, hi⟩ : x.K)‖ * Q ^ i.val := mul_le_mul_of_nonneg_right u hQi
        _ = C * (‖(t ⟨i.val + 1, hi⟩ : x.K)‖ * Q ^ (i.val + 1)) := by ring
        _ ≤ M0 * (‖(t ⟨i.val + 1, hi⟩ : x.K)‖ * Q ^ (i.val + 1)) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (mul_nonneg (norm_nonneg _) (pow_pos hQ0 _).le)
    · have l' : ‖(t ⟨i.val + 1, hi⟩ : x.K)‖ * Q ≤ c⁻¹ * ‖(t i : x.K)‖ := by
        rw [← div_eq_inv_mul, le_div_iff₀ hc]; linarith
      calc ‖(t ⟨i.val + 1, hi⟩ : x.K)‖ * Q ^ (i.val + 1) = ‖(t ⟨i.val + 1, hi⟩ : x.K)‖ * Q * Q ^ i.val := by ring
        _ ≤ c⁻¹ * ‖(t i : x.K)‖ * Q ^ i.val := mul_le_mul_of_nonneg_right l' hQi
        _ ≤ M0 * (‖(t i : x.K)‖ * Q ^ i.val) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (mul_nonneg (norm_nonneg _) hQi)
  have key := chain_all m _ M0 h1 (fun i => mul_nonneg (norm_nonneg _) (pow_pos hQ0 _).le) hs a b
  rw [rpow_eq q hq e a.val b.val, div_le_iff₀ (hpos b), ← hQ]
  have hQa : 0 < Q ^ a.val := pow_pos hQ0 _
  rw [show M0 ^ m * (Q ^ b.val / Q ^ a.val) * ‖(t b : x.K)‖ = (M0 ^ m * (‖(t b : x.K)‖ * Q ^ b.val)) / Q ^ a.val by ring,
    le_div_iff₀ hQa]
  exact key

theorem norm_diagonalConj_apply_le {x : LocalCorrespondence.LF} {n : ℕ} (t : Fin n → x.Kˣ) (M : Matrix (Fin n) (Fin n) x.K) (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (a b : Fin n) : ‖cj t M a b‖ ≤ ‖(t a : x.K)‖ / ‖(t b : x.K)‖ := by
  rw [diagonalConj_apply, norm_mul, norm_mul, norm_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hM a b)) (inv_nonneg.2 (norm_nonneg _))

theorem supp {x : LocalCorrespondence.LF} {n : ℕ} (t : Fin n → x.Kˣ) (B : Fin n → Fin n → ℝ)
    (hB : ∀ a b, ‖(t a : x.K)‖ / ‖(t b : x.K)‖ ≤ B a b) (z : x.Kˣ) (g : Matrix (Fin n) (Fin n) x.K) (hg : IsIntegralUnitDet g) :
    ∃ w : x.K, w ≠ 0 ∧ ∀ a b, ‖w * ((z : x.K) • cj t g) a b‖ ≤ B a b ∧ ‖w⁻¹ * ((z : x.K) • cj t g)⁻¹ a b‖ ≤ B a b := by
  refine ⟨((z⁻¹ : x.Kˣ) : x.K), (z⁻¹).ne_zero, fun a b => ⟨?_, ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]
    exact (norm_diagonalConj_apply_le t g hg.1 a b).trans (hB a b)
  · rw [inv_smul_diagonalConj t z g hg, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (z⁻¹).ne_zero, one_mul]
    exact (norm_diagonalConj_apply_le t _ (inv_int g hg) a b).trans (hB a b)

theorem box {x : LocalCorrespondence.LF} {m : ℕ} (t : Fin (m + 1) → x.Kˣ) (K0 C' q : ℝ) (hq : 0 < q) (hC' : 0 < C') (hK : K0 ≤ C') (e : ℕ)
    (hr : ∀ a b : Fin (m + 1), ‖(t a : x.K)‖ / ‖(t b : x.K)‖ ≤ K0 * q ^ ((e : ℝ) * ((b.val : ℝ) - a.val)))
    (ρ : x.K) (hρ : ρ ≠ 0) (hρq : ‖ρ‖ = q ^ (-(e : ℝ)))
    (y : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)
    (hy : ∀ a b : Fin (m + 1), ‖(y - 1) a b‖ ≤ C'⁻¹ * q ^ (-(e : ℝ)) * q ^ ((e : ℝ) * ((b.val : ℝ) - a.val))) :
    ∃ X : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K, (∀ i j, ‖X i j‖ ≤ 1) ∧ cj t (1 + ρ • X) = y := by
  refine ⟨Matrix.of fun i j => ρ⁻¹ * (((t i : x.K))⁻¹ * (y - 1) i j * (t j : x.K)), fun a b => ?_, ?_⟩
  · have hρ0 : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
    have hA := hr b a
    have hta : 0 < ‖(t a : x.K)‖ := norm_pos_iff.2 (t a).ne_zero
    have hD := hy a b
    rw [← hρq] at hD
    have hexp : q ^ ((e : ℝ) * ((a.val : ℝ) - b.val)) * q ^ ((e : ℝ) * ((b.val : ℝ) - a.val)) = 1 := by
      rw [← Real.rpow_add hq, show (e : ℝ) * ((a.val : ℝ) - b.val) + (e : ℝ) * ((b.val : ℝ) - a.val) = 0 by ring,
        Real.rpow_zero]
    have e1 : ‖(Matrix.of fun i j => ρ⁻¹ * (((t i : x.K))⁻¹ * (y - 1) i j * (t j : x.K))) a b‖ =
        ‖ρ‖⁻¹ * (‖(t b : x.K)‖ / ‖(t a : x.K)‖) * ‖(y - 1) a b‖ := by
      rw [Matrix.of_apply, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv]; ring
    rw [e1]
    calc ‖ρ‖⁻¹ * (‖(t b : x.K)‖ / ‖(t a : x.K)‖) * ‖(y - 1) a b‖
        ≤ ‖ρ‖⁻¹ * (K0 * q ^ ((e : ℝ) * ((a.val : ℝ) - b.val))) * (C'⁻¹ * ‖ρ‖ * q ^ ((e : ℝ) * ((b.val : ℝ) - a.val))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hA (inv_nonneg.2 hρ0.le)) hD (norm_nonneg _) ?_
          exact mul_nonneg (inv_nonneg.2 hρ0.le) (le_trans (div_nonneg (norm_nonneg _) hta.le) hA)
      _ = K0 * C'⁻¹ * (q ^ ((e : ℝ) * ((a.val : ℝ) - b.val)) * q ^ ((e : ℝ) * ((b.val : ℝ) - a.val))) := by
          field_simp
      _ ≤ 1 := by
          rw [hexp, mul_one, ← div_eq_mul_inv, div_le_one hC']
          exact hK
  · refine Matrix.ext fun i j => ?_
    rw [diagonalConj_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_inv_cancel_left₀ hρ,
      Matrix.sub_apply]
    refine fld _ _ _ _ (t i).ne_zero (t j).ne_zero ?_
    by_cases h : i = j
    · subst h; simp
    · simp [h]

theorem inv_both {x : LocalCorrespondence.LF} {m : ℕ} (t : Fin (m + 1) → x.Kˣ) (ρ : x.K) (hρ1 : ‖ρ‖ < 1) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K → ℂ)
    (hi : ∀ (s X : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K), (∀ i j, ‖X i j‖ ≤ 1) →
        Φ ((cj t (1 + ρ • X))⁻¹ * s) = Φ s ∧ Φ (s * cj t (1 + ρ • X)) = Φ s)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (hX : ∀ i j, ‖X i j‖ ≤ 1) (s : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) :
    Φ (cj t (1 + ρ • X) * s) = Φ s ∧ Φ (s * cj t (1 + ρ • X)) = Φ s := by
  refine ⟨?_, (hi s X hX).2⟩
  have hd : IsUnit (cj t (1 + ρ • X)).det := by
    rw [det_diagonalConj]
    refine isUnit_iff_ne_zero.2 (det_one_add_ne _ ‖ρ‖ (norm_nonneg _) hρ1 fun i j => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hX i j)
  have := (hi (cj t (1 + ρ • X) * s) X hX).1
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hd] at this
  exact this.symm

end ArtinGaloisProofs.UltrametricDiagonalRatios
