import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Measures.GramMatrix

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function Matrix
open scoped Classical
theorem g3_of (fm : FixedMeasuresVanish) : G3 := by
  intro p _ O _ _ _ V s ch k r Γ h t lh g gf gc sp c2
  obtain ⟨y, G, hh⟩ := gc
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin (r + 1) → Γ.M, τ = fun a => Γ.st (y a) (t a) := ⟨_, rfl⟩
  have df : ∀ y1 a b, Γ.st y1 (t a) - t b = Γ.ρ (y b)⁻¹ (Γ.st (y b * y1 * (y a)⁻¹) (τ a) - τ b) := fun y1 a b => by rw [hτ]; exact sub_eq_rho_inv_affineAction_sub Γ y t y1 a b
  have hG : ∀ a b i x, g (τ a) (τ b) i x = if x ∈ V i then G a b else 0 := fun a b => by rw [hτ]; exact (hh a).2 b
  have tw : ∀ a, Γ.IsTopWeight (h + (Γ.D ^ k) (τ a)) := fun a => by rw [hτ]; exact (hh a).1
  have sy := gram_eq_neg_one_pow_mul_swap Γ gf hG
  have sp' : ∀ i m, (∀ x y a b, Γ.I i (Γ.ρ x ((Γ.D ^ k) m)) (Γ.st y (τ a) - τ b) = 0) → Γ.I i ((Γ.D ^ k) m) = 0 := fun i m H => sp i m fun y1 a b => by
    rw [df, pairing_rho_right]
    exact H _ _ a b
  have rd := fun {ν : Fin (r + 1) → ℤ_[p]} => shiftedPowerCombination_eq_zero_of_vecMul_eq_zero Γ gf hG fm ch lh sp' (ν := ν)
  obtain ⟨n, X, hX, hc, d⟩ := radical_sum_ne_zero_or_vecMul_eq_const sy
  rcases d with ⟨l, l0, ls⟩ | ⟨l, hl⟩
  · have lv : l ᵥ* G = 0 := by rw [vecMul_eq_smul_mulVec sy, l0, smul_zero]
    obtain ⟨ν, hν⟩ : ∃ ν : Fin n → Fin (r + 1) → ℤ_[p], ν = fun j => (∑ a, l a) • X j - (∑ b, X j b) • l := ⟨_, rfl⟩
    have ν0 : ∀ j, ∑ a, ν j a = 0 := fun j => by
      simp only [hν, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have hH : ∀ j, shiftedPowerCombination Γ h τ (ν j) = (∑ a, l a) • shiftedPowerCombination Γ h τ (X j) := fun j => by rw [hν, map_sub, map_smul, map_smul, rd lv, smul_zero, sub_zero]
    have hA : ∀ j, (Γ.D ^ k) (familyLinearCombination Γ τ (ν j)) = shiftedPowerCombination Γ h τ (ν j) := fun j => by rw [shiftedPowerCombination_eq, ν0, zero_smul, zero_add]
    choose c hc using fun a => hc (Pi.single a 1)
    have hw : ∀ a, (Γ.D ^ k) (∑ j, c a j • familyLinearCombination Γ τ (ν j)) = ((∑ a, l a) * (X * G * Xᵀ).det) • (h + (Γ.D ^ k) (τ a)) := fun a => by
      have := rd (ν := (X * G * Xᵀ).det • Pi.single a 1 - c a ᵥ* X) (by rw [vecMul_eq_smul_mulVec sy, hc a, smul_zero])
      rw [map_sub, map_smul, sub_eq_zero, vecMul_eq_sum, map_sum] at this
      simp only [map_smul] at this
      rw [show shiftedPowerCombination Γ h τ (Pi.single a 1) = h + (Γ.D ^ k) (τ a) by simp [shiftedPowerCombination, Fintype.linearCombination_apply_single]] at this
      rw [map_sum, mul_smul, this, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hA, hH, smul_comm]
    refine ⟨n, fun j => familyLinearCombination Γ τ (ν j), ((∑ a, l a) * ∑ a, l a) • (X * G * Xᵀ), ?_, fun a b i x => ?_, (∑ a, l a) * (X * G * Xᵀ).det, mul_ne_zero ls hX, fun y1 a b => ?_⟩
    · rw [det_smul]
      exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero ls ls)) hX
    · rw [hA, pairing_combinations_of_sum_eq_zero Γ gf hG 0 _ _ (ν0 b)]
      congr 1
      rw [hν, sub_vecMul, smul_vecMul, smul_vecMul, lv, smul_zero, sub_zero, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, ← dotProduct_mulVec _ G l, l0,
        dotProduct_zero, smul_zero, smul_zero, sub_zero, smul_smul]
      rfl
    · have me : ∀ z (e : Fin n → ℤ_[p]), Γ.ρ z (∑ j, e j • familyLinearCombination Γ τ (ν j)) ∈ Submodule.span ℤ_[p] {w | ∃ y a, w = Γ.ρ y (familyLinearCombination Γ τ (ν a))} := fun z e => by
        rw [map_sum]
        exact Submodule.sum_mem _ fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, j, rfl⟩)
      refine ⟨_, Submodule.sub_mem _ (me ((y b)⁻¹ * (y b * y1 * (y a)⁻¹)) (c a)) (me (y b)⁻¹ (c b)), ?_⟩
      rw [df, map_sub, map_smul, D_pow_rho_comm₂, D_pow_affineAction_sub Γ lh, map_sub (Γ.D ^ k), D_pow_rho_comm₂, D_pow_rho_comm₂, hw, hw]
      simp only [map_sub, map_smul, map_mul, Module.End.mul_apply, smul_sub]
      abel
  · refine absurd (c2 (shiftedPowerCombination Γ h τ l) _ (branchedGaloisCover_sum_smul Γ _ tw l) (D_shiftedPowerCombination Γ gf τ l) (fun y1 a b => ?_) (τ 0) fun y' i x => ?_) hX
    · rw [df, pairing_rho_right, pairing_shiftedPowerCombination_affineAction_sub Γ gf hG, hl]
      simp [ch.2.1]
    · rw [pairing_shiftedPowerCombination_affineAction_sub Γ gf hG, hl]
      split_ifs <;> simp
end ProPGrothendieck.SO.A.B
