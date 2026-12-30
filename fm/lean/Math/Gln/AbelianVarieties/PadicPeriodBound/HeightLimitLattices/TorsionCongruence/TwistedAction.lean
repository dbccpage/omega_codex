import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.FromTorsionData
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.ChoiceOfScales

open Finset Matrix
noncomputable section
namespace HeightLimitLattices.Dat
open MumfordTateTateForms
variable {K : IntermediateField ℚ ℂ} {n m k : ℕ} (X : GalRep K n)

def TensorConditionAtLevel (k N : ℕ) (e : (Fin m → Fin n) → ℤ) : Prop :=
  ∀ γ j, ∑ i, (e i : ZMod N) * ∏ s, X.r N γ (i s) (j s) = X.χ N γ ^ k * (e j : ZMod N)

def PM (k : ℕ) (Ψ : (Fin m → Fin n) → ℤ) : Prop := ∀ N, N ≠ 0 →
  ∀ γ j, ∑ i, (Ψ i : ZMod N) * ∏ s, (X.r N γ)ᵀ (i s) (j s) = X.χ N γ ^ k * (Ψ j : ZMod N)

def TwistedGaloisActionOnForms (m k M : ℕ) (γ : ℂ ≃ₐ[K] ℂ) (v : (Fin m → Fin n) → ZMod M) : (Fin m → Fin n) → ZMod M :=
  X.χ M γ ^ k • (tens m (X.r M γ⁻¹)ᵀ *ᵥ v)
theorem twistedAction_one₃ (M : ℕ) (v) : TwistedGaloisActionOnForms X m k M 1 v = v := by simp [TwistedGaloisActionOnForms, tens_one]
theorem twistedAction_mul₄ (M : ℕ) (γ γ' v) : TwistedGaloisActionOnForms X m k M (γ * γ') v = TwistedGaloisActionOnForms X m k M γ (TwistedGaloisActionOnForms X m k M γ' v) := by
  simp only [TwistedGaloisActionOnForms, map_mul, _root_.mul_inv_rev, transpose_mul, tens_mul, mulVec_smul, mulVec_mulVec, smul_smul, mul_pow]
theorem castHom_twistedAction {M N : ℕ} (h : M ∣ N) (hN : N ≠ 0) (γ) (e : (Fin m → Fin n) → ℤ) (w) :
    ZMod.castHom h (ZMod M) (TwistedGaloisActionOnForms X m k N γ (fun w => e w) w) = TwistedGaloisActionOnForms X m k M γ (fun w => e w) w := by
  simp only [TwistedGaloisActionOnForms, ← X.rep_castHom_compatible h hN, ← castHom_chi X h hN, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, tens,
    map_mul, map_pow, map_sum, map_prod, map_intCast, transpose_apply, map_apply]
theorem fixedMod_iff_twistedAction_eq (M : ℕ) (e : (Fin m → Fin n) → ℤ) :
    TensorConditionAtLevel X k M e ↔ ∀ γ, TwistedGaloisActionOnForms X m k M γ (fun w => e w) = fun w => (e w : ZMod M) := by
  have key : ∀ γ, (∀ j, ∑ i, (e i : ZMod M) * ∏ s, X.r M γ (i s) (j s) = X.χ M γ ^ k * (e j : ZMod M)) ↔
      tens m (X.r M γ)ᵀ *ᵥ (fun w => (e w : ZMod M)) = X.χ M γ ^ k • fun w => (e w : ZMod M) := fun γ => by
    simp only [funext_iff, mulVec, dotProduct, tens, transpose_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨fun h γ => ?_, fun h γ => (key γ).2 ?_⟩
  · rw [TwistedGaloisActionOnForms, (key _).1 (h γ⁻¹), smul_smul, ← mul_pow, ← map_mul]; simp
  · have := congrArg (fun v => X.χ M γ ^ k • v) (h γ⁻¹)
    simpa only [TwistedGaloisActionOnForms, inv_inv, smul_smul, ← mul_pow, ← map_mul, mul_inv_cancel, map_one, one_pow, one_smul] using this


theorem twist_of_twistedAction_eq {Ψ : (Fin m → Fin n) → ℤ} (h : PM X k Ψ) {N N₀ : ℕ} (hN : N₀ ≠ 0)
    (γ) (e η : (Fin m → Fin n) → ℤ)
    (hη : (fun w => ((e w - N * η w : ℤ) : ZMod N₀)) = TwistedGaloisActionOnForms X m k N₀ γ fun w => e w) :
    Twist Ψ e N (gU X N₀ γ) η := by
  have hc : X.χ N₀ γ⁻¹ * X.χ N₀ γ = 1 := by rw [← map_mul]; simp
  refine ⟨⟨X.χ N₀ γ⁻¹, X.χ N₀ γ, hc, (mul_comm _ _).trans hc⟩ ^ m *
    ⟨X.χ N₀ γ, X.χ N₀ γ⁻¹, (mul_comm _ _).trans hc, hc⟩ ^ k, ?_, ?_⟩
  · funext w
    simp only [gU, tens_smul, vecMul_smul, Pi.smul_apply, smul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [mul_assoc, ← h N₀ hN γ w]
    rfl
  · rw [hη]
    funext w
    simp only [gU, TwistedGaloisActionOnForms, tens_smul, smul_mulVec, Matrix.smul_mul, mulVec_smul, mulVec_mulVec, ← tens_mul, ← transpose_mul, ← map_mul,
      inv_mul_cancel, map_one, transpose_one, tens_one, one_mulVec, smul_smul, Pi.smul_apply, smul_eq_mul,
      Units.val_pow_eq_pow_val, Units.val_mul]
    ring

theorem exists_sub_mul_eq_twistedAction {N N₀ : ℕ} (h : N ∣ N₀) (hN : N₀ ≠ 0) {e : (Fin m → Fin n) → ℤ} (he : TensorConditionAtLevel X k N e) (γ) :
    ∃ η : (Fin m → Fin n) → ℤ, (fun w => ((e w - N * η w : ℤ) : ZMod N₀)) = TwistedGaloisActionOnForms X m k N₀ γ fun w => e w := by
  have : ∀ w, ∃ y : ℤ, ((e w - N * y : ℤ) : ZMod N₀) = TwistedGaloisActionOnForms X m k N₀ γ (fun w => e w) w := fun w => by
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (TwistedGaloisActionOnForms X m k N₀ γ (fun w => e w) w)
    have h1 := castHom_twistedAction (k := k) X h hN γ e w
    rw [← hz, map_intCast, (fixedMod_iff_twistedAction_eq X N e).1 he γ, ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, by rw [← hy, ← hz]; simp⟩
  choose η hη using this
  exact ⟨η, funext hη⟩

theorem twistedAction_eq_cast_sub_mul {N N₀ M : ℕ} (h : M ∣ N₀) (hN : N₀ ≠ 0) {e η : (Fin m → Fin n) → ℤ} {γ}
    (hη : (fun w => ((e w - N * η w : ℤ) : ZMod N₀)) = TwistedGaloisActionOnForms X m k N₀ γ fun w => e w) (w) :
    TwistedGaloisActionOnForms X m k M γ (fun w => e w) w = ((e w - N * η w : ℤ) : ZMod M) := by
  rw [← castHom_twistedAction X h hN, ← hη, map_intCast]

end HeightLimitLattices.Dat
