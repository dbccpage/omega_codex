import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LargeSieve.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LargeSieve.MirabolicCells
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Unitriangular
noncomputable section
open NumberField Filter Topology MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
open scoped ArtinSoluble.X.A12.P3.SmoothApproximation.PoincareLemmaSymmetricSpace
namespace ArtinSoluble.X.Fr.LargeSieve₂
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem whittakerCoeff_xi_eq_integral (Z : Fix k (r + 1)) {f} (c : Continuous f) (s : HasCompactSupport f) (g) :
    Z.WhittakerCoefficientAt (xi Z f) g = ∫ u, f (u.1⁻¹ * g) * Z.χ u.1 ∂Z.μU := by
  obtain ⟨B, b, -, h1, h2⟩ := A12.P3.SmoothApproximation.PoincareLemmaSymmetricSpace.dom Z (h := fun x => (‖f x‖ : ℂ)) (Complex.continuous_ofReal.comp c.norm)
    (s.norm.comp_left Complex.ofReal_zero) (w := fun _ => 1) continuous_const fun _ _ => rfl
  simp only [mul_one] at h2
  exact (PoincareWhittakerCoefficient.mirabolic (algebraMap k (RamanujanSelberg.Ad k)) Z.ne Z.triv (Γ := RationalGeneralLinear k (r + 1)) (U := AdelicUpperUnipotent k (r + 1)) rfl
    (fun u => by rw [ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq]; exact PoincareWhittakerCoefficient.rows) Z.fdU Z.one ⟨rfl⟩ ArtinGaloisProofs.a12_unimod.countable_rational_unitriangular Z.hU.2 (ArtinGaloisProofs.a12_unimod.u_right Z)
    (A12.P3.SmoothApproximation.PoincareLemmaSymmetricSpace.cont_χ Z) c g (A12.P3.SmoothApproximation.PoincareLemmaSymmetricSpace.summable s) (fun u y => (h2 u y).trans (h1 y)) :)

end ArtinSoluble.X.Fr.LargeSieve₂
