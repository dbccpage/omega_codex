import Gln.AnabelianGeometry.TeichmullerForms.Theta.States.Hyperplane
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Main

set_option autoImplicit false

open Filter Metric Set
open scoped Pointwise

namespace MainClauses.AnabelianReciprocity.Forms.Theta.States

variable {p : ℕ} [Fact p.Prime] {A M : Type*} [AddCommGroup A]

theorem zeroOneLawOn_of_isMixtureSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E] {D : M → Set E → A}
    (h : ∀ m B, IsCompactOpen B → Nil.IsMixtureSupport p {y : E | D m (y +ᵥ B) ≠ 0})
    (Q : Submodule ℚ_[p] E) : ZeroOneLawOn D Q := by
  have := FiniteDimensional.proper ℚ_[p] E
  refine ⟨Nil.conull Q, inferInstance, Nil.tendsto_add_conull, fun m s B hB => ?_⟩
  have hQ : Nil.IsMixtureSupport p {y : Q | IsEventuallyNonzero (D m) s ((y : E) +ᵥ B)} := by
    simpa using ((h m B hB).limit (isLimitOfTranslates_live_translates (D m) s hB)).preimage Q.subtype 0
  refine or_iff_not_imp_left.2 fun hn => ⟨hQ.conull_or_null.resolve_left hn, fun S hS => ?_⟩
  by_contra! hsub
  exact hn (hQ.conull_of_isDiffuse hS hsub)

theorem exists_degeneration {ι κ k : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Semiring k]
    [Module k A] [AddCommMonoid M] [Module k M] (D : M →ₗ[k] Set (ι → κ → ℚ_[p]) → A)
    (hD : ∀ m, IsAdditive (D m)) {δ : ℚ_[p]} (hδ0 : δ ≠ 0) (hδ : ‖δ‖ ≠ 1) (o : ι)
    (exists_pow_mul_mem₂ : ∀ i m B, IsCompactOpen B → (D m (scaleCopy δ i ⁻¹' B) = 0 ↔ D m B = 0))
    (hmix : ∀ i ≠ o, ∀ m B, IsCompactOpen B → (D m (mixCopies δ o i ⁻¹' B) = 0 ↔ D m B = 0))
    (hZ : ∀ m B, IsCompactOpen B → Nil.IsMixtureSupport p {y : ι → κ → ℚ_[p] | D m (y +ᵥ B) ≠ 0})
    (hN : ∀ m Z, IsLimitOfTranslates Z {y | D m (closedBall y 1) ≠ 0} → ∃ v, Pi.single o v ∉ Z)
    (h0 : ∃ m B, IsCompactOpen B ∧ D m B ≠ 0) :
    ∃ (u : κ → ℚ_[p]) (M₀ : Submodule k M), ‖u‖ = 1 ∧ M₀ ≠ ⊤ ∧ ∀ m ∉ M₀, ∀ ε > 0,
      ∃ y : ι → κ → ℚ_[p], D m (closedBall y 1) ≠ 0 ∧ D m (closedBall y 1) =
        D m (y +ᵥ univ.pi fun _ : ι => {t : κ → ℚ_[p] | ‖t‖ ≤ 1 ∧ ‖u ⬝ᵥ t‖ ≤ ε}) := by
  classical
  obtain ⟨u, M₀, hu, hM, h⟩ := exists_hyperplane D hD hδ0 hδ (o := o)
    (fun i => isSymmetry_of_preimage _ (leftInverse_scaleCopy hδ0 i).injective (exists_pow_mul_mem₂ i))
    (fun i hi => isSymmetry_of_preimage _ (leftInverse_mixCopies hδ0 o i).injective (hmix i hi))
    (zeroOneLawOn_of_isMixtureSupport hZ)
    (fun m s => hN m {y | IsEventuallyNonzero (D m) s (closedBall y 1)} (by
      simpa using isLimitOfTranslates_live_translates (D m) s (isCompactOpen_closedBall 0 one_pos))) h0
  obtain ⟨w, rfl⟩ := (dotProductEquiv ℚ_[p] κ).surjective u
  have hw : w ≠ 0 := by rintro rfl; simp at hu
  have : Nonempty κ := (Function.ne_iff.1 hw).nonempty
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖w i‖
  have e : ‖w i‖ = ‖w‖ :=
    (norm_le_pi_norm w i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)
  have hpos := norm_pos_iff.2 hw
  refine ⟨(w i)⁻¹ • w, M₀, by simp [norm_smul, e, hw], hM, fun m hm ε hε => ?_⟩
  simpa [e, inv_mul_le_iff₀ hpos] using h m hm (‖w‖ * ε) (mul_pos hpos hε)

end MainClauses.AnabelianReciprocity.Forms.Theta.States
