import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.ReflectedDegree
import Gln.ArtinConjecture.GaloisFields.Statements.Germs.ProjectorUpToConjugation
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG
noncomputable section
namespace ArtinGaloisProofs.GermInertiaProjector

theorem conj_val {A : Type} [CommRing A] {n : ℕ} (Y P : GL (Fin n) A) (Z : Matrix (Fin n) (Fin n) A) :
    (Y * P⁻¹).val * (P.val * Z * (P⁻¹).val) * ((Y * P⁻¹)⁻¹).val = Y.val * Z * (Y⁻¹).val := by
  rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
  calc Y.val * (P⁻¹).val * (P.val * Z * (P⁻¹).val) * (P.val * (Y⁻¹).val)
      = Y.val * ((P⁻¹).val * P.val) * Z * ((P⁻¹).val * P.val) * (Y⁻¹).val := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Units.inv_mul, Matrix.mul_one, Matrix.mul_one]

theorem jac_eq {A : Type} [CommRing A] [IsLocalRing A] : Ring.jacobson A = IsLocalRing.maximalIdeal A := by
  rw [← Ideal.jacobson_bot (R := A), IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]

theorem fin_alg {A : Type} [CommRing A] [IsLocalRing A] [CharZero (IsLocalRing.ResidueField A)] {n b : ℕ}
    (hn : n = 2 * b + 1) (Mφ : Matrix (Fin n) (Fin n) A) (c : A) (P ρφ ρτ : GL (Fin n) A) {f g e : A[X]}
    (hφ : ρφ.val = P.val * Mφ * (P⁻¹).val) (hτ : ρτ.val = P.val * (1 + c • aeval Mφ e) * (P⁻¹).val)
    (hfg : Mφ.charpoly = f * g) (hc : IsCoprime f g) (hf : f ∣ e) (hg : g ∣ 1 - e)
    (hdeg : (g.map (IsLocalRing.residue A)).natDegree = b) :
    ∃ (X : GL (Fin n) A) (e' : Matrix (Fin n) (Fin n) A),
      IsProj (X * ρφ * X⁻¹) e' ∧ (X * ρτ * X⁻¹).val = 1 + c • e' := by
  obtain ⟨hid, hcm, Y, hY⟩ := conj_aeval hn Mφ hfg hc hf hg hdeg
  set E := aeval Mφ e
  have hX : ((Y * P⁻¹) * ρφ * (Y * P⁻¹)⁻¹).val = Y.val * Mφ * (Y⁻¹).val := by
    rw [Units.val_mul, Units.val_mul, hφ, conj_val]
  refine ⟨Y * P⁻¹, Y.val * E * (Y⁻¹).val, ⟨?_, ?_, ?_⟩, ?_⟩
  · calc Y.val * E * (Y⁻¹).val * (Y.val * E * (Y⁻¹).val)
        = Y.val * (E * ((Y⁻¹).val * Y.val) * E) * (Y⁻¹).val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Units.inv_mul, Matrix.mul_one, hid]
  · rw [hX]
    show Y.val * E * (Y⁻¹).val * (Y.val * Mφ * (Y⁻¹).val) = Y.val * Mφ * (Y⁻¹).val * (Y.val * E * (Y⁻¹).val)
    calc Y.val * E * (Y⁻¹).val * (Y.val * Mφ * (Y⁻¹).val)
        = Y.val * (E * ((Y⁻¹).val * Y.val) * Mφ) * (Y⁻¹).val := by simp only [Matrix.mul_assoc]
      _ = Y.val * (Mφ * ((Y⁻¹).val * Y.val) * E) * (Y⁻¹).val := by rw [Units.inv_mul, Matrix.mul_one,
          Matrix.mul_one, hcm.eq]
      _ = _ := by simp only [Matrix.mul_assoc]
  · intro i j
    rw [jac_eq]
    exact hY i j
  · rw [Units.val_mul, Units.val_mul, hτ, conj_val, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Units.mul_inv, Matrix.mul_smul, Matrix.smul_mul]

end ArtinGaloisProofs.GermInertiaProjector
