import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootCount.TwistedOrbitSum

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module LinearMap ProPGrothendieck.IR ProPGrothendieck.SO.C
variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [Group Γ] [TopologicalSpace Γ]
def affineAlongCharacter (ψ : Γ →* ℂ_[p]) : Submodule ℂ_[p] (Γ → ℂ_[p]) where
  carrier := {β | Continuous β ∧ ∀ s y, β (s * y) = β s - β 1 + ψ s * β y}
  add_mem' a b := ⟨a.1.add b.1, fun s y => by simp only [Pi.add_apply, a.2 s y, b.2 s y]; ring⟩
  zero_mem' := ⟨continuous_const, by simp⟩
  smul_mem' c _ a := ⟨continuous_const.mul a.1, fun s y => by simp only [Pi.smul_apply, smul_eq_mul, a.2 s y]; ring⟩
variable [CommGroup A]
def r2c (π : Γ →* A) (χ : A →* ℂ_[p]ˣ) : Γ →* ℂ_[p] := (Units.coeHom ℂ_[p]).comp (χ.comp π)
omit [TopologicalSpace Γ] in
theorem r2c_apply (π : Γ →* A) (χ : A →* ℂ_[p]ˣ) (t : Γ) : r2c π χ t = ((χ (π t) : ℂ_[p]ˣ) : ℂ_[p]) := rfl
theorem r2_sum [IsTopologicalGroup Γ] [Fintype A] [Fintype (A →* ℂ_[p]ˣ)] {O : Subgroup Γ} [O.Normal] [Module.Finite ℂ_[p] (rmB p O)] {π : Γ →* A} (sπ : Function.Surjective π) (kπ : ∀ y, π y = 1 ↔ y ∈ O)
    {v : Γ →* Γ} (cv : Continuous v) (vO : ∀ y, v y ∈ O ↔ y ∈ O) (x₀ : Γ) (Kk : ∀ χ : A →* ℂ_[p]ˣ, End ℂ_[p] (affineAlongCharacter (r2c π χ))) (hK : ∀ χ β y, (Kk χ β).1 y = β.1 (v y)) :
    trace ℂ_[p] _ (rmA p cv vO x₀) = ∑ χ : A →* ℂ_[p]ˣ, ((χ (π x₀) : ℂ_[p]ˣ) : ℂ_[p]) * trace ℂ_[p] _ (Kk χ) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : ℂ_[p], q = (Nat.card A : ℂ_[p]) := ⟨_, rfl⟩
  have q0 : q ≠ 0 := hq ▸ Nat.cast_ne_zero.2 Nat.card_pos.ne'
  let σ := Function.surjInv sπ
  have hσ : ∀ s, π (σ s) = s := Function.surjInv_eq sπ
  let d : rmB p O → A → Γ → ℂ_[p] := fun β s y => β.1 (σ s * y) - β.1 (σ s) + β.1 1
  have dd : ∀ (β : rmB p O) g y, d β (π g) y = β.1 (g * y) - β.1 g + β.1 1 := fun β g y => by
    obtain ⟨o, m, e⟩ : ∃ o ∈ O, σ (π g) = o * g := ⟨σ (π g) * g⁻¹, (kπ _).1 (by rw [map_mul, hσ, map_inv, mul_inv_cancel]), (inv_mul_cancel_right _ _).symm⟩
    show β.1 (σ (π g) * y) - β.1 (σ (π g)) + β.1 1 = _
    rw [e, mul_assoc, β.2.2 o m, β.2.2 o m g]; ring
  let E : (A →* ℂ_[p]ˣ) → rmB p O →ₗ[ℂ_[p]] Γ → ℂ_[p] := fun χ => LinearMap.pi fun y => q⁻¹ • ∑ s, ((χ s⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) • (rmE (σ s * y) - rmE (σ s) + rmE 1)
  have hE : ∀ χ β y, E χ β y = q⁻¹ * ∑ s, ((χ s⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * d β s y := fun χ β y => by
    simp only [E, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul]; rfl
  have sh : ∀ (χ : A →* ℂ_[p]ˣ) β t y, ∑ s, ((χ s⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * d β (s * π t) y = ((χ (π t) : ℂ_[p]ˣ) : ℂ_[p]) * ∑ s, ((χ s⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * d β s y := fun χ β t y => by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulRight (π t)) _ _ fun s => by
      rw [Equiv.coe_mulRight, ← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
  have ad : ∀ (β : rmB p O) s t y, d β s (t * y) = d β (s * π t) y + d β s t - d β s 1 := fun β s t y => by
    obtain ⟨g, rfl⟩ := sπ s
    rw [← map_mul, dd, dd, dd, dd, mul_one, mul_assoc]; ring
  have mE : ∀ χ β, E χ β ∈ affineAlongCharacter (r2c π χ) := fun χ β => ⟨by
    rw [show E χ β = fun y => q⁻¹ * ∑ s, ((χ s⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * d β s y from funext (hE χ β)]
    exact continuous_const.mul (continuous_finsetSum _ fun s _ => continuous_const.mul (((β.2.1.comp (continuous_const.mul continuous_id)).sub continuous_const).add continuous_const)), fun t y => by
    simp only [hE, ad, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, sh, r2c_apply]
    ring⟩
  have le : ∀ χ : A →* ℂ_[p]ˣ, affineAlongCharacter (r2c π χ) ≤ rmB p O := fun χ β h => ⟨h.1, fun o m y => by rw [h.2, r2c_apply, (kπ o).2 m, map_one, Units.val_one, one_mul]⟩
  let one : rmB p O := ⟨fun _ => 1, continuous_const, by simp⟩
  let lam : rmB p O →ₗ[ℂ_[p]] ℂ_[p] := rmE x₀ - rmE 1
  have tR : trace ℂ_[p] _ (toSpanSingleton ℂ_[p] _ one ∘ₗ lam) = 0 := by
    rw [trace_comp_comm', show lam ∘ₗ toSpanSingleton ℂ_[p] _ one = 0 from LinearMap.ext fun c => by simp [lam, one, rmE], map_zero]
  have hs : ∀ β : rmB p O, ∑ χ, Submodule.inclusion (le χ) ((E χ).codRestrict _ (mE χ) β) = β := fun β => Subtype.ext (funext fun y => by
    have e1 := dd β 1 y
    rw [map_one, one_mul] at e1
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    simp only [Submodule.coe_inclusion, LinearMap.codRestrict_apply, hE]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, r2_o1, inv_eq_one, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, e1, ← hq]
    rw [← mul_assoc, inv_mul_cancel₀ q0]; ring)
  have hr : ∀ χ (m : affineAlongCharacter (r2c π χ)), (E χ).codRestrict _ (mE χ) (Submodule.inclusion (le χ) m) = m := fun χ m => Subtype.ext (funext fun y => by
    rw [LinearMap.codRestrict_apply, hE]
    have : ∀ s, ((χ s⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * d (Submodule.inclusion (le χ) m) s y = m.1 y := fun s => by
      show _ * (m.1 (σ s * y) - m.1 (σ s) + m.1 1) = _
      have u : ((χ s⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * (χ s : ℂ_[p]ˣ) = 1 := by rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      rw [m.2.2, r2c_apply, hσ]
      linear_combination (m.1 y) * u
    rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← hq, ← mul_assoc, inv_mul_cancel₀ q0, one_mul])
  have hc : ∀ χ (m : affineAlongCharacter (r2c π χ)), (rmA p cv vO x₀ - toSpanSingleton ℂ_[p] _ one ∘ₗ lam) (Submodule.inclusion (le χ) m) = Submodule.inclusion (le χ) ((((χ (π x₀) : ℂ_[p]ˣ) : ℂ_[p]) • Kk χ) m) := fun χ m => Subtype.ext (funext fun y => by
    show m.1 (x₀ * v y) - (m.1 x₀ - m.1 1) * 1 = ((χ (π x₀) : ℂ_[p]ˣ) : ℂ_[p]) * (Kk χ m).1 y
    rw [hK, m.2.2, r2c_apply]; ring)
  have := r2_dec (K := ℂ_[p]) (fun χ => Submodule.inclusion (le χ)) (fun χ => (E χ).codRestrict _ (mE χ)) hs hr _ _ hc
  rw [map_sub, tR, sub_zero] at this
  simpa using this
end ProPGrothendieck.SO.A.B
