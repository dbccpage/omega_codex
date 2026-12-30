import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.MirabolicSubgroup
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerCoefficients.UnipotentTranslate
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.UnipotentRelation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RightAveraging
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem upd {T : Finset (RamanujanSelberg.Pl k)} (w : T) (y : GT T r) (p : GL (Fin r) (w.1.adicCompletion k)) :
    Function.update y w (y w * p) = y * Pi.mulSingle w p := by
  funext w'
  by_cases hw : w' = w
  · subst hw; simp
  · simp [Function.update_of_ne hw, Pi.mulSingle_eq_of_ne hw]

theorem k1 (Z : Fix k r) (Sg T : Finset (RamanujanSelberg.Pl k)) (hT : T ⊆ Sg) (h₀ : RamanujanSelberg.G k r → ℂ)
    (hh₀ : ∀ w' ∈ T, ∀ y g, h₀ (g * RamanujanSelberg.finitePlaceEmbedding w' y) = h₀ g) (w : T)
    (V₀ : Set (Matrix (Fin r) (Fin r) (lf w.1).K)) (P0 : Subgroup ((lf w.1).G r)) (ψ0 : (lf w.1).G r → ℂ)
    (h : GT T r → ℂ) (hPc : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.IsCompactMirabolicDatum (Z.ψl w.1) V₀ P0 ψ0)
    (hκ : ∀ y (κ : (lf w.1).G r), κ.val ∈ V₀ → κ ∈ P0 → h (Function.update y w (y w * κ)) = h y)
    (hW : ∀ (a : RationalGeneralLinear k r) g, Z.P (fun g => h₀ g * h (prT T g)) (a.1 * g) = Z.P (fun g => h₀ g * h (prT T g)) g)
    (l : List (Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k))) (hl : ∀ q ∈ l, q.1 ∉ Sg)
    (p : (lf w.1).G r) (hp : p ∈ P0) :
    Z.WhittakerCoefficientAt (l.foldr (fun q f => RamanujanSelberg.hecke q.1 q.2 f) (Z.P fun g => h₀ g * h (prT T g * Pi.mulSingle w p))) 1 =
      ψ0 p * Z.WhittakerCoefficientAt (l.foldr (fun q f => RamanujanSelberg.hecke q.1 q.2 f) (Z.P fun g => h₀ g * h (prT T g))) 1 := by
  obtain ⟨-, -, -, hdec, -, hmul, -, hU, hK, -⟩ := hPc
  obtain ⟨u, κ, huU, huP, hκV, hκP, rfl⟩ := hdec p hp
  have e1 : (Z.P fun g => h₀ g * h (prT T g * Pi.mulSingle w (u * κ))) =
      fun g => Z.P (fun g => h₀ g * h (prT T g)) (g * RamanujanSelberg.finitePlaceEmbedding w.1 u) := by
    funext g
    rw [ArtinGaloisProofs.SpectralMeasureRelations.P_right]
    congr 1; funext z
    rw [hh₀ w.1 w.2 u z, ArtinGaloisProofs.SpectralMeasureRelations.projectionToPlaces_mul_localEmbedding, Pi.mulSingle_mul, ← mul_assoc, ← upd w _ κ,
      hκ _ κ hκV hκP]
  have hlu : ∀ q ∈ l, cpt q.1 (RamanujanSelberg.finitePlaceEmbedding w.1 u) = 1 := fun q hq =>
    ArtinGaloisProofs.SpectralMeasureRelations.cpt_jFin_ne (fun (e : q.1 = w.1) => hl q hq (by rw [e]; exact hT w.2)) u
  rw [e1, ArtinGaloisProofs.HeckeRightEquivariance.fold_right _ _ l hlu,
    ArtinGaloisProofs.HeckeRightEquivariance.whittakerCoefficient_rightTranslate_unipotent Z _ (ArtinGaloisProofs.HeckeRightEquivariance.fold_left _ hW l) _
      (ArtinGaloisProofs.SpectralMeasureRelations.localEmbedding_mem_adelicUnipotent w.1 u huU.1 huU.2),
    ArtinGaloisProofs.SpectralMeasureRelations.chi_jFin, hmul u huP κ hκP, hK κ hκP hκV, hU u huP huU, mul_one]
  rfl

end ArtinGaloisProofs.RightAveraging
