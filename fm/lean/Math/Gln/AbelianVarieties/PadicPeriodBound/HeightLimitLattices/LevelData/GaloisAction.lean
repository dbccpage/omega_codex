import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.TensorPowers

open Finset Matrix
noncomputable section
namespace HeightLimitLattices.Dat
open MumfordTateTateForms
variable {K : IntermediateField ℚ ℂ} {n k : ℕ} (X : GalRep K n)

theorem chi_eq {M : ℕ} (hM : M ≠ 0) (γ) (a : ℕ) (h : γ (ee (1 / M)) = ee (1 / M) ^ a) : X.χ M γ = a := by
  haveI : NeZero M := ⟨hM⟩
  rw [X.χ_spec M hM, expTwoPiI_one_div_pow, expTwoPiI_one_div_pow, ZMod.natCast_zmod_val] at h
  exact ZMod.injective_stdAddChar h

theorem castHom_chi {M N : ℕ} (h : M ∣ N) (hN : N ≠ 0) (γ) : ZMod.castHom h (ZMod M) (X.χ N γ) = X.χ M γ := by
  haveI : NeZero N := ⟨hN⟩
  obtain ⟨d, rfl⟩ := h
  have hM : M ≠ 0 := left_ne_zero_of_mul hN
  have hd : d ≠ 0 := right_ne_zero_of_mul hN
  have e : ee (1 / M) = ee (1 / (M * d : ℕ)) ^ d := by
    rw [ee, ee, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  rw [chi_eq X hM γ (X.χ (M * d) γ).val (by rw [e, map_pow, X.χ_spec _ hN, ← pow_mul, ← pow_mul, mul_comm d])]
  simp

theorem prim_eq {d : ℕ} (hd : d ≠ 0) {ψ' : Matrix (Fin n) (Fin n) ℤ} (h : X.ψ = (d : ℤ) • ψ') {N : ℕ} (hN : N ≠ 0) (γ) :
    X.r N γ * ψ'.map (Int.cast : ℤ → ZMod N) * (X.r N γ)ᵀ = X.χ N γ • ψ'.map (Int.cast : ℤ → ZMod N) := by
  have hNd := mul_ne_zero hN hd
  have h1 := X.ψ_eq (N * d) hNd γ
  have e : X.ψ.map (Int.cast : ℤ → ZMod (N * d)) = (d : ZMod (N * d)) • ψ'.map Int.cast := by
    ext i j; simp only [h, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [e, Matrix.mul_smul, Matrix.smul_mul, smul_comm, ← sub_eq_zero, ← smul_sub] at h1
  ext i j
  have h2 := cast_eq_zero hN hd _ (congrFun (congrFun h1 i) j)
  rw [← X.rep_castHom_compatible (dvd_mul_right N d) hNd, ← castHom_chi X (dvd_mul_right N d) hNd, ← sub_eq_zero]
  simpa only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
    map_apply, transpose_apply, map_intCast] using h2

def T (k M : ℕ) (γ : ℂ ≃ₐ[K] ℂ) (v : (Fin (2 * k) → Fin n) → ZMod M) : (Fin (2 * k) → Fin n) → ZMod M :=
  X.χ M γ ^ k • (tens (2 * k) (X.r M γ⁻¹)ᵀ *ᵥ v)
theorem T_one (M : ℕ) (v) : T X k M 1 v = v := by simp [T, tens_one]
theorem T_mul (M : ℕ) (γ γ' v) : T X k M (γ * γ') v = T X k M γ (T X k M γ' v) := by
  simp only [T, map_mul, _root_.mul_inv_rev, transpose_mul, tens_mul, mulVec_smul, mulVec_mulVec, smul_smul, mul_pow]
theorem T_compat {M N : ℕ} (h : M ∣ N) (hN : N ≠ 0) (γ) (e : (Fin (2 * k) → Fin n) → ℤ) (w) :
    ZMod.castHom h (ZMod M) (T X k N γ (fun w => e w) w) = T X k M γ (fun w => e w) w := by
  simp only [T, ← X.rep_castHom_compatible h hN, ← castHom_chi X h hN, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, tens,
    map_mul, map_pow, map_sum, map_prod, map_intCast, transpose_apply, map_apply]
theorem fixed_iff (M : ℕ) (e : (Fin (2 * k) → Fin n) → ℤ) :
    FixedMod X M e ↔ ∀ γ, T X k M γ (fun w => e w) = fun w => (e w : ZMod M) := by
  have key : ∀ γ, FormFixed (X.r M γ) (X.χ M γ) (fun i => (e i : ZMod M)) ↔
      tens (2 * k) (X.r M γ)ᵀ *ᵥ (fun w => (e w : ZMod M)) = X.χ M γ ^ k • fun w => (e w : ZMod M) := fun γ => by
    simp only [FormFixed, funext_iff, mulVec, dotProduct, tens, transpose_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨fun h γ => ?_, fun h γ => (key γ).2 ?_⟩
  · rw [T, (key _).1 (h γ⁻¹), smul_smul, ← mul_pow, ← map_mul]; simp
  · have := congrArg (fun v => X.χ M γ ^ k • v) (h γ⁻¹)
    simpa only [T, inv_inv, smul_smul, ← mul_pow, ← map_mul, mul_inv_cancel, map_one, one_pow, one_smul] using this

def gU (N : ℕ) (γ : ℂ ≃ₐ[K] ℂ) : (Matrix (Fin n) (Fin n) (ZMod N))ˣ where
  val := X.χ N γ⁻¹ • (X.r N γ)ᵀ
  inv := X.χ N γ • (X.r N γ⁻¹)ᵀ
  val_inv := by simp [smul_smul, ← transpose_mul, ← map_mul]
  inv_val := by simp [smul_smul, ← transpose_mul, ← map_mul]

theorem twist {d : ℕ} (hd : d ≠ 0) {ψ' : Matrix (Fin n) (Fin n) ℤ} (h : X.ψ = (d : ℤ) • ψ') {N N₀ : ℕ} (hN : N₀ ≠ 0)
    (γ) (e η : (Fin (2 * k) → Fin n) → ℤ)
    (hη : (fun w => ((e w - N * η w : ℤ) : ZMod N₀)) = T X k N₀ γ fun w => e w) :
    Twist (pw k ψ') e N (gU X N₀ γ) η := by
  have hc : X.χ N₀ γ⁻¹ * X.χ N₀ γ = 1 := by rw [← map_mul]; simp
  refine ⟨⟨X.χ N₀ γ⁻¹, X.χ N₀ γ, hc, (mul_comm _ _).trans hc⟩ ^ k, ?_, ?_⟩
  · simp only [formPower_intCast]
    refine (formPower_vecMul_tensorPower _ _).trans (funext fun w => ?_)
    simp only [gU, transpose_smul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, prim_eq X hd h hN, smul_smul,
      hc, mul_one, formPower_smul, Units.val_pow_eq_pow_val]
  · rw [hη]
    funext w
    simp only [gU, T, tens_smul, smul_mulVec, Matrix.smul_mul, mulVec_smul, mulVec_mulVec, ← tens_mul, ← transpose_mul, ← map_mul,
      inv_mul_cancel, map_one, transpose_one, tens_one, one_mulVec, smul_smul, Pi.smul_apply, smul_eq_mul,
      Units.val_pow_eq_pow_val]
    have : X.χ N₀ γ⁻¹ ^ k * X.χ N₀ γ ^ k = 1 := by rw [← mul_pow, hc, one_pow]
    linear_combination (X.χ N₀ γ⁻¹ ^ k * (e w : ZMod N₀)) * this

theorem chr_eq {N : ℕ} [NeZero N] (γ) (a : Fin n → ℤ) (x : Fin n → ZMod N) :
    chr (γ (ee (1 / N))) ((gU X N γ).1 *ᵥ fun l => (a l : ZMod N)) x =
      ee (∑ i, (a i : ℝ) * pt N (X.r N γ *ᵥ x) i) := by
  have hc : X.χ N γ * X.χ N γ⁻¹ = 1 := by rw [← map_mul]; simp
  rw [exp_sum_eq_stdAddChar_dotProduct, chr, X.χ_spec N (NeZero.ne N), ← pow_mul, expTwoPiI_one_div_pow]
  congr 1
  simp only [gU, Nat.cast_mul, ZMod.natCast_zmod_val, smul_mulVec, smul_dotProduct, smul_eq_mul, ← mul_assoc, hc,
    one_mul, mulVec_transpose, dotProduct_mulVec]

theorem exists_eta {N N₀ : ℕ} (h : N ∣ N₀) (hN : N₀ ≠ 0) {e : (Fin (2 * k) → Fin n) → ℤ} (he : FixedMod X N e) (γ) :
    ∃ η : (Fin (2 * k) → Fin n) → ℤ, (fun w => ((e w - N * η w : ℤ) : ZMod N₀)) = T X k N₀ γ fun w => e w := by
  have : ∀ w, ∃ y : ℤ, ((e w - N * y : ℤ) : ZMod N₀) = T X k N₀ γ (fun w => e w) w := fun w => by
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (T X k N₀ γ (fun w => e w) w)
    have h1 := T_compat X h hN γ e w
    rw [← hz, map_intCast, (fixed_iff X N e).1 he γ, ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, by rw [← hy, ← hz]; simp⟩
  choose η hη using this
  exact ⟨η, funext hη⟩

theorem eta_cast {N N₀ M : ℕ} (h : M ∣ N₀) (hN : N₀ ≠ 0) {e η : (Fin (2 * k) → Fin n) → ℤ} {γ}
    (hη : (fun w => ((e w - N * η w : ℤ) : ZMod N₀)) = T X k N₀ γ fun w => e w) (w) :
    T X k M γ (fun w => e w) w = ((e w - N * η w : ℤ) : ZMod M) := by
  rw [← T_compat X h hN, ← hη, map_intCast]

theorem sub_iff {N d : ℕ} (hN : N ≠ 0) (a y y' : ℤ) :
    ((a - N * y : ℤ) : ZMod (N * d)) = ((a - N * y' : ℤ) : ZMod (N * d)) ↔ (d : ℤ) ∣ y - y' := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, show a - N * y' - (a - N * y) = N * (y - y') by ring, Nat.cast_mul,
    mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hN)]

end HeightLimitLattices.Dat
