import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ThreeFormsVanishing.CharacterReduction

namespace AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical
variable (p : ℕ) [Fact p.Prime]

def lt_lift (n : ℕ) (y : Fin 3 → ZMod (p ^ n)) : Lat p (Fin 3) := fun i => (((y i).val : ℕ) : ℤ_[p])

def levelFourierCoeff (e : ℚ_[p] → ℂ_[p]) (n : ℕ) (g : Lat p (Fin 3) → ℂ_[p]) (δ : Fin 3 → ZMod (p ^ n)) :
    ℂ_[p] :=
  ((p : ℂ_[p]) ^ (3 * n))⁻¹ * ∑ y : Fin 3 → ZMod (p ^ n), g (lt_lift p n y) *
    e (-(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ n)

theorem lt_sum_cast (n : ℕ) (δ y : Fin 3 → ZMod (p ^ n)) :
    -(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p])) =
      (((-(∑ i, (((δ i).val : ℕ) : ℤ_[p]) * (((y i).val : ℕ) : ℤ_[p]))) : ℤ_[p]) : ℚ_[p]) := by
  rw [PadicInt.coe_neg]
  congr 1

theorem lt_pair_congr (e : ℚ_[p] → ℂ_[p]) (he : IsAddCharWithIntegerKernel p e) (n : ℕ) (δ y δ' y' : Fin 3 → ZMod (p ^ n))
    (h : ∑ i, δ i * y i = ∑ i, δ' i * y' i) :
    e (-(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ n) =
    e (-(∑ i, (((δ' i).val : ℕ) : ℚ_[p]) * (((y' i).val : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ n) := by
  rw [lt_sum_cast, lt_sum_cast]
  apply lt_e_congr p e he n
  rw [← lt_zmod_eq]
  simp only [map_neg, map_sum, map_mul, lt_val_cast]
  rw [h]

theorem lt_lift_mul (n : ℕ) (c : Fin 3 → ℤ_[p]ˣ) (y : Fin 3 → ZMod (p ^ n)) (i : Fin 3) :
    ‖lt_lift p n (lt_mulPerm p n c y) i - (c i : ℤ_[p]) * lt_lift p n y i‖ ≤ InvPrimePow₂ p n := by
  rw [← lt_zmod_eq]
  simp only [lt_lift, lt_val_cast, map_mul, lt_mulPerm_apply]

theorem levelFourierCoeff_inv (e : ℚ_[p] → ℂ_[p]) (he : IsAddCharWithIntegerKernel p e) (n : ℕ) (g : Lat p (Fin 3) → ℂ_[p])
    (hg : Lev p g n) (c : Fin 3 → ℤ_[p]ˣ) (hgc : ∀ x, g (fun i => (c i : ℤ_[p]) * x i) = g x)
    (δ : Fin 3 → ZMod (p ^ n)) :
    levelFourierCoeff p e n g (lt_mulPerm p n c δ) = levelFourierCoeff p e n g δ := by
  unfold levelFourierCoeff
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (lt_mulPerm p n c)]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  · symm
    rw [hg _ (fun i => (c i : ℤ_[p]) * lt_lift p n y i) (lt_lift_mul p n c y), hgc]
  · apply lt_pair_congr p e he
    apply Finset.sum_congr rfl
    intro i _
    simp only [lt_mulPerm_apply]
    ring

theorem lt_chr_inv (e : ℚ_[p] → ℂ_[p]) (he : IsAddCharWithIntegerKernel p e) (n : ℕ) (μ : Dist p (Lat p (Fin 3)))
    (χ : (Fin 3 → ZMod (p ^ n)) → LocallyConstant (Lat p (Fin 3)) ℂ_[p])
    (hχ : ∀ δ x, χ δ x =
      e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n))
    (c : Fin 3 → ℤ_[p]ˣ) (hInv : Inv p μ (fun x i => (c i : ℤ_[p]) * x i))
    (δ : Fin 3 → ZMod (p ^ n)) : μ (χ (lt_mulPerm p n c δ)) = μ (χ δ) := by
  apply hInv
  intro x
  rw [hχ, hχ]
  have cast1 : ∀ (d : Fin 3 → ZMod (p ^ n)) (z : Lat p (Fin 3)),
      (∑ i, (((d i).val : ℕ) : ℚ_[p]) * ((z i : ℤ_[p]) : ℚ_[p])) =
      (((∑ i, (((d i).val : ℕ) : ℤ_[p]) * z i) : ℤ_[p]) : ℚ_[p]) := by
    intro d z
    rw [show (((∑ i, (((d i).val : ℕ) : ℤ_[p]) * z i) : ℤ_[p]) : ℚ_[p]) =
      PadicInt.Coe.ringHom (∑ i, (((d i).val : ℕ) : ℤ_[p]) * z i) from rfl, map_sum]
    rfl
  rw [cast1, cast1]
  apply lt_e_congr p e he n
  rw [← lt_zmod_eq]
  simp only [map_sum, map_mul, lt_val_cast, lt_mulPerm_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
