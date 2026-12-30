import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.IntegralMatrices
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TorusConjugationUnipotent
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem int_mul {A B : Matrix (Fin n) (Fin n) x.K} (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    ∀ i j, ‖(A * B) i j‖ ≤ 1 := fun i j => by
  rw [Matrix.mul_apply]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun k _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hA i k) (norm_nonneg _) (hB k j)

theorem clear_mono {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {a : x.K} {N N' : ℕ} (h : ‖(ϖ : x.K) ^ N * a‖ ≤ 1)
    (hN : N ≤ N') : ‖(ϖ : x.K) ^ N' * a‖ ≤ 1 := by
  rw [norm_mul, norm_pow] at *
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) h
  exact pow_le_pow_of_le_one (norm_nonneg _) (norm_unif_lt hϖ).le hN

theorem clear_one {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (a : x.K) : ∃ N : ℕ, ‖(ϖ : x.K) ^ N * a‖ ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < ‖a‖ + 1)) (norm_unif_lt hϖ)
  refine ⟨N, ?_⟩
  rw [norm_mul, norm_pow]
  have hp : (0 : ℝ) < ‖a‖ + 1 := by positivity
  have h1 : ‖(ϖ : x.K)‖ ^ N * (‖a‖ + 1) < 1 :=
    calc _ < (‖a‖ + 1)⁻¹ * (‖a‖ + 1) := mul_lt_mul_of_pos_right hN hp
      _ = 1 := inv_mul_cancel₀ hp.ne'
  nlinarith [pow_nonneg (norm_nonneg (ϖ : x.K)) N]

theorem clear_mat {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (A B : Matrix (Fin n) (Fin n) x.K) :
    ∃ N : ℕ, (∀ i j, ‖(ϖ : x.K) ^ N * A i j‖ ≤ 1) ∧ ∀ i j, ‖(ϖ : x.K) ^ N * B i j‖ ≤ 1 := by
  choose NA hNA using fun i j => clear_one hϖ (A i j)
  choose NB hNB using fun i j => clear_one hϖ (B i j)
  refine ⟨∑ i, ∑ j, (NA i j + NB i j), fun i j => clear_mono hϖ (hNA i j) ?_,
    fun i j => clear_mono hϖ (hNB i j) ?_⟩
  · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    omega
  · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    omega

def lift (A : Matrix (Fin n) (Fin n) x.K) (hA : ∀ i j, ‖A i j‖ ≤ 1) : IntegralLocalMatrix x n :=
  Matrix.of fun i j => ⟨A i j, (SymplecticTransfer.mem_int_iff _).2 (hA i j)⟩

theorem lift_map (A : Matrix (Fin n) (Fin n) x.K) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    (lift A hA).map (fun y => (y : x.K)) = A := by
  ext i j; rfl

theorem exists_inKm_conj {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (g : x.G n) {N m : ℕ}
    (hA : ∀ i j, ‖(ϖ : x.K) ^ N * g.val i j‖ ≤ 1) (hB : ∀ i j, ‖(ϖ : x.K) ^ N * (g⁻¹).val i j‖ ≤ 1)
    {X : IntegralLocalMatrix x n} {h : x.G n} (hh : InCongruenceSubgroup₂ ϖ (m + 2 * N) X h) : ∃ Y, InCongruenceSubgroup₂ ϖ m Y (g * h * g⁻¹) := by
  set X' := X.map (fun y => (y : x.K))
  have hX' : ∀ i j, ‖X' i j‖ ≤ 1 := fun i j => norm_O (X i j)
  set A := ((ϖ : x.K) ^ N) • g.val
  set B := ((ϖ : x.K) ^ N) • (g⁻¹).val
  have hA' : ∀ i j, ‖A i j‖ ≤ 1 := fun i j => by simpa [A] using hA i j
  have hB' : ∀ i j, ‖B i j‖ ≤ 1 := fun i j => by simpa [B] using hB i j
  have hY := int_mul (int_mul hA' hX') hB'
  refine ⟨lift _ hY, ?_⟩
  unfold InCongruenceSubgroup₂ at hh ⊢
  rw [lift_map, Units.val_mul, Units.val_mul, hh]
  simp only [A, B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  congr 2
  ring

theorem lower {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} {X : IntegralLocalMatrix x n} {h : x.G n} (hh : InCongruenceSubgroup₂ ϖ (m + 1) X h) :
    InCongruenceSubgroup₂ ϖ m ((ϖO hϖ) • X) h := by
  unfold InCongruenceSubgroup₂ at hh ⊢
  rw [hh]
  congr 1
  ext i j
  simp [ϖO, pow_succ, mul_assoc]

theorem mul_mem_centreCompact {a b : x.G n} (ha : a ∈ CenterMulIntegralPoints x n) (hb : b ∈ CenterMulIntegralPoints x n) : a * b ∈ CenterMulIntegralPoints x n := (ZKs x n).mul_mem ha hb
theorem inv_mem_centreCompact {a : x.G n} (ha : a ∈ CenterMulIntegralPoints x n) : a⁻¹ ∈ CenterMulIntegralPoints x n := (ZKs x n).inv_mem ha

variable (L : Lam x n)

def fv (g : x.G n) (v : L.V) : x.G n → L.V := fun h => if h * g⁻¹ ∈ CenterMulIntegralPoints x n then L.ρ (h * g⁻¹) v else 0

theorem inducedVector_mem_compactInduction (g : x.G n) (v : L.V) : fv L g v ∈ cIndSet L := by
  refine ⟨fun k hk h => ?_, ⟨{g}, fun h hh => ?_⟩, ?_⟩
  · simp only [fv, mul_assoc]
    by_cases hm : h * g⁻¹ ∈ CenterMulIntegralPoints x n
    · have : k * (h * g⁻¹) ∈ CenterMulIntegralPoints x n := mul_mem_centreCompact hk hm
      rw [if_pos this, if_pos hm, L.mul k hk _ hm]; rfl
    · have : k * (h * g⁻¹) ∉ CenterMulIntegralPoints x n := fun h' => hm (by
        have := mul_mem_centreCompact (inv_mem_centreCompact hk) h'
        rwa [← mul_assoc, inv_mul_cancel, one_mul] at this)
      rw [if_neg this, if_neg hm, map_zero]
  · simp only [fv] at hh
    split_ifs at hh with hm
    · exact ⟨g, Finset.mem_singleton_self _, _, hm, by rw [inv_mul_cancel_right]⟩
    · exact absurd rfl hh
  · obtain ⟨ϖ, mL, hϖ, hsm⟩ := L.smooth
    obtain ⟨N, hA, hB⟩ := clear_mat hϖ g.val (g⁻¹).val
    refine ⟨ϖ, (mL + 1) + 2 * N, hϖ, fun X h g0 hX => ?_⟩
    obtain ⟨Y, hY⟩ := exists_inKm_conj hϖ g hA hB hX
    have hk : g * h * g⁻¹ ∈ CenterMulIntegralPoints x n := mem_centreCompact_of_mem_integralLinearSubgroup (mem_KG_of_inKm hϖ (by omega) hY)
    have hρ : L.ρ (g * h * g⁻¹) = LinearMap.id := hsm _ _ (lower hϖ hY)
    have e : g0 * h * g⁻¹ = (g0 * g⁻¹) * (g * h * g⁻¹) := by group
    simp only [fv]
    rw [e]
    by_cases hm : g0 * g⁻¹ ∈ CenterMulIntegralPoints x n
    · rw [if_pos (mul_mem_centreCompact hm hk), if_pos hm, L.mul _ hm _ hk, LinearMap.comp_apply, hρ]; rfl
    · have : g0 * g⁻¹ * (g * h * g⁻¹) ∉ CenterMulIntegralPoints x n := fun h' => hm (by
        have := mul_mem_centreCompact h' (inv_mem_centreCompact hk)
        rwa [mul_inv_cancel_right] at this)
      rw [if_neg this, if_neg hm]

theorem inducedVector_add (g : x.G n) (v w : L.V) : fv L g (v + w) = fv L g v + fv L g w := by
  funext h; simp only [fv, Pi.add_apply]; split_ifs <;> simp

theorem inducedVector_smul (g : x.G n) (c : ℂ) (v : L.V) : fv L g (c • v) = c • fv L g v := by
  funext h; simp only [fv, Pi.smul_apply]; split_ifs <;> simp

theorem fv_mul_right_eq (g u : x.G n) (v : L.V) : (fun h => fv L g v (h * u)) = fv L (g * u⁻¹) v := by
  funext h; simp only [fv]
  have : h * u * g⁻¹ = h * (g * u⁻¹)⁻¹ := by group
  rw [this]

theorem fv_mul_left_of_mem_ZK (g k : x.G n) (hk : k ∈ CenterMulIntegralPoints x n) (v : L.V) : fv L (k * g) v = fv L g (L.ρ k⁻¹ v) := by
  funext h; simp only [fv]
  have e : h * (k * g)⁻¹ = h * g⁻¹ * k⁻¹ := by group
  have hk' : k⁻¹ ∈ CenterMulIntegralPoints x n := inv_mem_centreCompact hk
  rw [e]
  by_cases hm : h * g⁻¹ ∈ CenterMulIntegralPoints x n
  · rw [if_pos (mul_mem_centreCompact hm hk'), if_pos hm, L.mul _ hm _ hk']; rfl
  · have : h * g⁻¹ * k⁻¹ ∉ CenterMulIntegralPoints x n := fun h' => hm (by
      have := mul_mem_centreCompact h' hk
      rwa [inv_mul_cancel_right] at this)
    rw [if_neg this, if_neg hm]

end ArtinGaloisProofs.TorusConjugationUnipotent
