import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.LowerLevelSection
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} {Q : QS G}

theorem extendByZeroFin_sub {K : Type} [Field K] (n : ℕ) {r : ℕ} (a b : Fin r → K) : extendByZeroFin n (a - b) = extendByZeroFin n a - extendByZeroFin n b := by
  funext c; simp only [extendByZeroFin, Pi.sub_apply]; split_ifs <;> simp

section P
variable {n r j : ℕ} (H : IsLevelReductionRange n r j)

theorem P1 (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (Z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) (y : Fin r → Q.x.K) (t : Fin (n - j) → Q.x.K) :
    Q.splitBlockSectionMatrix n r (j - 1) (LowerLevelSectionBlock H X yd y) (LowerLevelOffRowCoords H yd (sV H y Z)) (LowerLevelRowCoords H yd yk (sV H y Z + t ᵥ* (uniM H yk).val)) (fun _ => 0) *
        Q.nZS n r (j - 1) Z * lowerUnipotentRow n r j y =
      oneAddRowMatrix n (j - 1) (extendByZeroFin n (y - fun c => X (⟨j - 1 - r, by have := H.2.1; omega⟩, c)) + tE n j t) *
        (Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) * Q.nZS n r (j - 1) Z) := by
  have H' := H
  obtain ⟨h2r, hrj, hjn, hl⟩ := H'
  rw [rowUnipotent_eq_one_add_vecMulVec n r j hrj]
  have hBr := extendByZeroFin_vecMul_splitBlockSectionMatrix H (y - fun c => X (⟨j - 1 - r, by omega⟩, c)) X yd yk
  rw [extendByZeroFin_sub] at hBr
  have := core_row (j - 1) _ _ _ (extendByZeroFin n y) (extendByZeroFin n fun c => X (⟨j - 1 - r, by omega⟩, c)) (tE n j t)
    (tE n j (sV H y Z)) (tE n j (t ᵥ* (uniM H yk).val)) (hA_gen H X yd yk y _ _)
    (upperRightUnipotent_mulVec_basisVec Q n r (j - 1) Z (j - 1) le_rfl) (extendByZeroFin_vecMul_upperRightUnipotent H y Z) (tE_vecMul_nZS_eq_self H _ Z) hBr
    (tE_vecMul_uJS_eq_tE_vecMul H t X yd yk) (extendByZeroFin_dotProduct_basisVec n y (j - 1) (by omega)) (extendByZeroFin_dotProduct_basisVec n _ (j - 1) (by omega))
    (tE_dotProduct_ev_eq_zero n j _ (j - 1) (by omega)) (tE_dotProduct_ev_eq_zero n j _ (j - 1) (by omega))
  rw [this, oneAddRowMatrix, extendByZeroFin_sub]

end P
end ArtinGaloisProofs.StepLeftSideReduction
