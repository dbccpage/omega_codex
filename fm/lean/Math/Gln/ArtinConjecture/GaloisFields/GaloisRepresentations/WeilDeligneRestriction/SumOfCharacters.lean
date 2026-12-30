import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalRestriction
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.locY

def extRefl (x : LocalCorrespondence.LF) : LocalCorrespondence.Ext x x := ⟨RingHom.id _, continuous_id, RingEquiv.refl _, fun _ => rfl⟩

theorem isRes_of_iso {x y : LocalCorrespondence.LF} {n : ℕ} {j : LocalCorrespondence.Ext x y} {V V' : LocalCorrespondence.WD x n} {U : LocalCorrespondence.WD y n}
    (hI : V'.Iso V) (hR : LocalCorrespondence.WD.IsRes j V U) : LocalCorrespondence.WD.IsRes j V' U := by
  obtain ⟨X, hXN, hXρ⟩ := hI
  obtain ⟨Y, hYN, hYρ⟩ := hR
  refine ⟨Y * X, ?_, fun w' w h => ?_⟩
  · rw [Units.val_mul, ← mul_assoc, hYN, mul_assoc, hXN, mul_assoc]
  · rw [Units.val_mul, ← mul_assoc, hYρ w' w h, mul_assoc, hXρ w, mul_assoc]

theorem exists_indep {n : ℕ} {W : Type} (u : W → Fin n → ℂ)
    (h : Submodule.span ℂ (Set.range u) = ⊤) : ∃ b : Fin n → W, LinearIndependent ℂ (u ∘ b) := by
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent ℂ (Set.range u)
  rw [h] at hsp
  let B := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp])
  let e := B.indexEquiv (Pi.basisFun ℂ (Fin n))
  have hmem : ∀ a, ((e.symm a : s) : Fin n → ℂ) ∈ Set.range u := fun a => hs (e.symm a).2
  choose b hb using hmem
  refine ⟨b, ?_⟩
  have : u ∘ b = (Subtype.val : s → Fin n → ℂ) ∘ e.symm := funext fun a => hb a
  rw [this]
  exact hli.comp _ e.symm.injective

theorem isSumOfCharacters_of_diag {y : LocalCorrespondence.LF} {n : ℕ} (U : LocalCorrespondence.WD y n) (X : GL (Fin n) ℂ)
    (h : ∀ w, ∃ d : Fin n → ℂ, U.ρ w * X.val = X.val * Matrix.diagonal d) : ArtinGalois.SupportRestrictionCharacters.IsSumOfCharacters U := by
  choose d hd using h
  have hXX : X.val * (X⁻¹ : GL (Fin n) ℂ).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hD : ∀ w, (X⁻¹ : GL (Fin n) ℂ).val * U.ρ w * X.val = Matrix.diagonal (d w) := fun w => by
    rw [mul_assoc, hd w, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hmul : ∀ w₁ w₂ a, d (w₁ * w₂) a = d w₁ a * d w₂ a := fun w₁ w₂ a => by
    have e : Matrix.diagonal (d (w₁ * w₂)) = Matrix.diagonal (d w₁) * Matrix.diagonal (d w₂) := by
      rw [← hD, ← hD, ← hD, map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc X.val, hXX, one_mul]
    rw [Matrix.diagonal_mul_diagonal] at e
    exact congrFun (Matrix.diagonal_injective e) a
  have hone : ∀ a, d 1 a = 1 := fun a => by
    have e : Matrix.diagonal (d 1) = Matrix.diagonal (fun _ => (1 : ℂ)) := by
      rw [← hD, map_one, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.diagonal_one]
    exact congrFun (Matrix.diagonal_injective e) a
  let χ : Fin n → (y.W →* ℂˣ) := fun a => MonoidHom.toHomUnits
    { toFun := fun w => d w a, map_one' := hone a, map_mul' := fun w₁ w₂ => hmul w₁ w₂ a }
  exact ⟨χ, X, fun w => by simpa [χ] using hd w⟩

end ArtinGaloisProofs.locY
