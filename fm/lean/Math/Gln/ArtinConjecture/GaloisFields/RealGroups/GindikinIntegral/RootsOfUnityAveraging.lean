import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.PositiveDefiniteCone
set_option autoImplicit false
open Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

def lz {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => if b ≤ a then z ^ (a.val - b.val) * L a b else 0

def scaledLowerEntryPolynomial {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) : Fin N × Fin N → Polynomial ℂ :=
  fun p => if p.2 ≤ p.1 then Polynomial.C (L p.1 p.2) * Polynomial.X ^ (p.1.val - p.2.val) else 0

theorem eval_scaledLowerEntryPolynomial {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) (P : MvPolynomial (Fin N × Fin N) ℂ) (z : ℂ) :
    (MvPolynomial.eval₂ Polynomial.C (scaledLowerEntryPolynomial L) P).eval z = MvPolynomial.eval (fun p => lz L z p.1 p.2) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p n hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X]
    congr 1
    simp only [scaledLowerEntryPolynomial, lz, of_apply]
    split_ifs
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
    · simp

theorem exists_natDegree_scaledLowerEntryPolynomial_le {N : ℕ} (P : MvPolynomial (Fin N × Fin N) ℂ) : ∃ D : ℕ, ∀ L : Matrix (Fin N) (Fin N) ℂ,
    (MvPolynomial.eval₂ Polynomial.C (scaledLowerEntryPolynomial L) P).natDegree ≤ D := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun L => by simp⟩
  | add p q hp hq =>
    obtain ⟨D1, h1⟩ := hp
    obtain ⟨D2, h2⟩ := hq
    exact ⟨max D1 D2, fun L => by
      rw [MvPolynomial.eval₂_add]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le_max (h1 L) (h2 L))⟩
  | mul_X p n hp =>
    obtain ⟨D1, h1⟩ := hp
    refine ⟨D1 + N, fun L => ?_⟩
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    refine Polynomial.natDegree_mul_le.trans (add_le_add (h1 L) ?_)
    simp only [scaledLowerEntryPolynomial]
    split_ifs
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ((Nat.sub_le _ _).trans n.1.isLt.le)
    · simp

theorem avg_roots {K : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ K) (Q : Polynomial ℂ) (hQ : Q.natDegree < K) :
    ∑ j ∈ Finset.range K, Q.eval (ζ ^ j) = K * Q.coeff 0 := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · simp [Finset.sum_const, Finset.card_range, mul_comm]
  · intro k hk hk0
    have hkK : k < K := by have := Finset.mem_range.1 hk; omega
    have hne : ζ ^ k ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hk0 hkK
    have h1 : (ζ ^ k) ^ K = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hgeom : ∑ j ∈ Finset.range K, (ζ ^ k) ^ j = 0 := by
      have h := geom_sum_mul (ζ ^ k) K
      rw [h1, sub_self] at h
      exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hne)
    calc ∑ j ∈ Finset.range K, Q.coeff k * (ζ ^ j) ^ k
        = Q.coeff k * ∑ j ∈ Finset.range K, (ζ ^ k) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = 0 := by rw [hgeom, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

def dz (N : ℕ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ := diagonal fun a => z ^ a.val

def diagonalPowerUnit (N : ℕ) (z : ℂ) (hz : z ≠ 0) : GL (Fin N) ℂ :=
  ⟨dz N z, dz N z⁻¹, by
    simp only [dz, diagonal_mul_diagonal, inv_pow]; rw [← diagonal_one]; congr 1; funext i
    exact mul_inv_cancel₀ (pow_ne_zero _ hz), by
    simp only [dz, diagonal_mul_diagonal, inv_pow]; rw [← diagonal_one]; congr 1; funext i
    exact inv_mul_cancel₀ (pow_ne_zero _ hz)⟩

theorem conj_lower_eq_scaledLower {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) (hL : ∀ a b : Fin N, a < b → L a b = 0) (z : ℂ)
    (hz : z ≠ 0) : dz N z * L * dz N z⁻¹ = lz L z := by
  ext a b
  simp only [dz, diagonal_mul, mul_diagonal, lz, of_apply]
  split_ifs with h
  · have hle : b.val ≤ a.val := h
    rw [← pow_sub_mul_pow z hle, inv_pow]
    have hb : z ^ b.val ≠ 0 := pow_ne_zero _ hz
    field_simp
  · rw [hL a b (lt_of_not_ge h)]; simp

theorem sum_smul_mulVec {ι : Type} {d : ℕ} (s : Finset ι) (c : ι → ℂ) (M : ι → Matrix (Fin d) (Fin d) ℂ)
    (x : Fin d → ℂ) : (∑ j ∈ s, c j • M j) *ᵥ x = ∑ j ∈ s, c j • (M j *ᵥ x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, add_mulVec, ih, smul_mulVec]

def cz {N : ℕ} (w : Fin N → ℤ) (z : ℂ) : ℂ := ∏ i : Fin N, (z ^ i.val) ^ w i

theorem cz_ne_zero {N : ℕ} (w : Fin N → ℤ) {z : ℂ} (hz : z ≠ 0) : cz w z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => zpow_ne_zero _ (pow_ne_zero _ hz)

theorem conj_step {N d : ℕ} (w : Fin N → ℤ) (ξ' : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ) (m : ℕ)
    (P : Fin d → Fin d → MvPolynomial (Fin N × Fin N) ℂ)
    (hP : ∀ g i j, ξ' g i j * g.val.det ^ m = MvPolynomial.eval (fun x => g.val x.1 x.2) (P i j))
    (v : Fin d → ℂ) (hv : ∀ b : GL (Fin N) ℂ, b.val.BlockTriangular id → ξ' b *ᵥ v = (∏ i, b.val i i ^ w i) • v)
    (L : GL (Fin N) ℂ) (hL : ∀ a b : Fin N, a < b → L.val a b = 0) (hdet : L.val.det = 1) (z : ℂ) (hz : z ≠ 0) :
    ξ' (diagonalPowerUnit N z hz) *ᵥ (ξ' L *ᵥ v) =
      cz w z • fun b => ∑ a, MvPolynomial.eval (fun p => lz L.val z p.1 p.2) (P b a) * v a := by
  set D := diagonalPowerUnit N z hz
  have hM : ξ' D * ξ' L = ξ' (D * L * D⁻¹) * ξ' D := by
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]
  have hD : ξ' D *ᵥ v = cz w z • v := by
    rw [hv D (blockTriangular_diagonal _)]
    simp [D, diagonalPowerUnit, dz, cz]
  rw [mulVec_mulVec, hM, ← mulVec_mulVec, hD, mulVec_smul]
  congr 1
  funext b
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hval : (D * L * D⁻¹).val = lz L.val z := by
    rw [Units.val_mul, Units.val_mul]
    exact conj_lower_eq_scaledLower L.val hL z hz
  have hdet' : (D * L * D⁻¹).val.det = 1 := by
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, hdet, mul_one, ← det_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, det_one]
  have h := hP (D * L * D⁻¹) b a
  rw [hdet', one_pow, mul_one, hval] at h
  rw [h]

theorem scaledLower_zero {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) (h1 : ∀ a, L a a = 1) : lz L 0 = 1 := by
  ext a b
  simp only [lz, of_apply, one_apply]
  by_cases hab : a = b
  · subst hab; simp [h1]
  · by_cases h : b ≤ a
    · have hlt : b < a := lt_of_le_of_ne h (Ne.symm hab)
      have hpos : 0 < a.val - b.val := Nat.sub_pos_of_lt hlt
      simp [h, hab, zero_pow hpos.ne']
    · simp [h, hab]

theorem avg_fix {N d : ℕ} (w : Fin N → ℤ) (ξ' : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ) (hw : IsHighestWeightRep₂ w ξ') :
    ∃ (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ), v ≠ 0 ∧
      (∀ b : GL (Fin N) ℂ, b.val.BlockTriangular id → ξ' b *ᵥ v = (∏ i, b.val i i ^ w i) • v) ∧
      ∀ L : GL (Fin N) ℂ, (∀ a b : Fin N, a < b → L.val a b = 0) → (∀ a, L.val a a = 1) →
        A *ᵥ (ξ' L *ᵥ v) = v := by
  obtain ⟨⟨m, P, hP⟩, -, v, hv0, hv⟩ := hw
  choose D hD using fun q : Fin d × Fin d => exists_natDegree_scaledLowerEntryPolynomial_le (P q.1 q.2)
  set K : ℕ := (∑ q, D q) + 1 with hK
  have hK0 : K ≠ 0 := Nat.succ_ne_zero _
  have hζ := Complex.isPrimitiveRoot_exp K hK0
  set ζ := cexp (2 * Real.pi * I / K)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hK0
  refine ⟨∑ j ∈ Finset.range K, ((K : ℂ)⁻¹ * (cz w (ζ ^ j))⁻¹) • ξ' (diagonalPowerUnit N (ζ ^ j) (pow_ne_zero _ hζ0)),
    v, hv0, hv, fun L hL hL1 => ?_⟩
  have hLb : L.val.BlockTriangular OrderDual.toDual := fun a b h => hL a b (by simpa using h)
  have hdet : L.val.det = 1 := by
    rw [det_of_lowerTriangular _ hLb]; simp [hL1]
  rw [sum_smul_mulVec]
  funext b
  rw [Finset.sum_apply]
  have key : ∀ j ∈ Finset.range K,
      (((K : ℂ)⁻¹ * (cz w (ζ ^ j))⁻¹) • (ξ' (diagonalPowerUnit N (ζ ^ j) (pow_ne_zero _ hζ0)) *ᵥ (ξ' L *ᵥ v))) b
      = ∑ a, v a * ((K : ℂ)⁻¹ * (MvPolynomial.eval₂ Polynomial.C (scaledLowerEntryPolynomial L.val) (P b a)).eval (ζ ^ j)) := by
    intro j _
    rw [conj_step w ξ' m P hP v hv L hL hdet (ζ ^ j) (pow_ne_zero _ hζ0)]
    simp only [Pi.smul_apply, smul_eq_mul, eval_scaledLowerEntryPolynomial]
    rw [mul_assoc, inv_mul_cancel_left₀ (cz_ne_zero w (pow_ne_zero _ hζ0)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_comm]
  have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK0
  have h2 : ∀ a, ∑ j ∈ Finset.range K, v a * ((K : ℂ)⁻¹ *
      (MvPolynomial.eval₂ Polynomial.C (scaledLowerEntryPolynomial L.val) (P b a)).eval (ζ ^ j)) = v a * (1 : Matrix (Fin d) (Fin d) ℂ) b a := by
    intro a
    rw [← Finset.mul_sum, ← Finset.mul_sum, avg_roots hζ]
    · rw [Polynomial.coeff_zero_eq_eval_zero, eval_scaledLowerEntryPolynomial, scaledLower_zero _ hL1, ← mul_assoc (K : ℂ)⁻¹, inv_mul_cancel₀ hK', one_mul]
      have h := hP 1 b a
      simp only [map_one, Units.val_one, det_one, one_pow, mul_one] at h
      rw [← h]
    · refine lt_of_le_of_lt (hD (b, a) L.val) ?_
      have : D (b, a) ≤ ∑ q, D q := Finset.single_le_sum (fun q _ => Nat.zero_le (D q)) (Finset.mem_univ _)
      omega
  rw [Finset.sum_congr rfl fun a _ => h2 a]
  simp [one_apply]

end ArtinGaloisProofs.GindikinIntegralSplit
