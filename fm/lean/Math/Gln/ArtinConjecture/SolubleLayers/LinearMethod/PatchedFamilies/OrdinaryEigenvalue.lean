import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Ordinary.OrdinaryLine
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Ordinary.ComplexComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Ordinary.LatticeStability
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Ordinary.TensorProduct
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Spherical.FamilyStatements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalHeckeTrace.TraceFormula
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.MuZero
namespace ArtinSoluble.L.PatchedFamilies.Ord
open Filter CategoryTheory ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {W0 : BasicWeightData D} {n cc i : ℕ} {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p}
  {φ : RamanujanSelberg.G D.K D.N → ℂ} {w : RamanujanSelberg.Pl D.K} {ϖ : w.adicCompletion D.K}

theorem lowestWeightEigenvalueAt_padic (hp) (hϖ : IsUnif ϖ) (i) : ∃ a : ℚ_[J.p], a ≠ 0 ∧ lowestWeightEigenvalueAt (basic D) ⟨w, hp⟩ i ϖ = algebraMap _ _ a := by
  obtain ⟨a, e⟩ := OrdLat.lowestWeightEigenvalueAt_mem ⟨w, hp⟩ i ϖ
  exact ⟨a, ne_zero_of_map (e.trans_ne (IsCmp.lam_ne _ _ _ (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hϖ))), e.symm⟩

end ArtinSoluble.L.PatchedFamilies.Ord
