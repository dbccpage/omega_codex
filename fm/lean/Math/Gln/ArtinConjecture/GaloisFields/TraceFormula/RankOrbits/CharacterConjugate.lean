import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.Assembly
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA
variable {k : Fld} [NumberField k] [IsCMField k]

theorem psi_conj (g : GlobalChoices k) (hcc : ∀ x, g.c (g.c x) = x) (x : RamanujanSelberg.Ad k) :
    ((g.ψ (g.c x) : Circle) : ℂ) = ((g.ψ x : Circle) : ℂ)⁻¹ := by
  have h1 : g.ψ (g.c x + x) = 1 := g.hψ.2 _ (by rw [map_add, hcc, add_comm])
  rw [AddChar.map_add_eq_mul] at h1
  have h2 : ((g.ψ (g.c x) : Circle) : ℂ) * ((g.ψ x : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, h1, Circle.coe_one]
  exact eq_inv_of_mul_eq_one_left h2

theorem chi_bar (g : GlobalChoices k) (hcc : ∀ x, g.c (g.c x) = x) {r : ℕ} (u : RamanujanSelberg.G k r) :
    (g.Z r).χ (g.bar u) = ((g.Z r).χ u)⁻¹ := by
  unfold Fix.χ
  rw [(g.hψ.1 r)]
  have e : (∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then ((g.bar u : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j else 0) =
      g.c (∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j else 0) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [GlobalChoices.bar]; rw [GeneralLinearGroup.map_apply]; rfl
    · rw [map_zero]
  rw [e, psi_conj g hcc]

end ArtinGaloisProofs.RankOrbits
