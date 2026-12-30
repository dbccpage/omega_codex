import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.SatakeUnitarity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.NumberFieldTransport
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.NumberFieldModels
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.LFunctions.Asai.TensorProductMain
set_option autoImplicit false
open NumberField
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.UnitarySatakeSpherical

theorem sph_of_mem {k : Type} [Field k] [NumberField k] {n : ℕ} {φ ψ : RamanujanSelberg.G k n → ℂ}
    (h : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) (hne : ψ ≠ 0) : ArtinGalois.Aut.Sph φ := by
  by_contra hs
  apply hne
  have e : {ψ : RamanujanSelberg.G k n → ℂ | ArtinGalois.Aut.Sph φ ∧ RamanujanSelberg.IsCuspForm ψ ∧
      ∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a} = ∅ := by
    ext x; simp [hs]
  have h' : ψ ∈ Submodule.span ℂ (∅ : Set (RamanujanSelberg.G k n → ℂ)) := by
    rw [← e]; exact h
  rw [Submodule.span_empty] at h'
  exact (Submodule.mem_bot ℂ).1 h'

theorem satake_map_conj_eq_map_inv₃ {K : Type} [Field K] [NumberField K] (f : RamanujanSelberg.Form K) (v : RamanujanSelberg.Pl K) (a : Multiset ℂ)
    (h : RamanujanSelberg.Sat v f.φ a) : a.map (starRingEnd ℂ) = a.map (·⁻¹) := by
  obtain ⟨f0, k, _, _, nk, _, s, σ, -, -, -, -⟩ := RamanujanSelberg.mod.1 ℚ K
  exact (SchurFunctorLifts.ConjugateFormsLocal.jb RamanujanSelberg.dnF RamanujanSelberg.tr AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds CyclicBaseChange.A.plK' σ f v a h).2

end ArtinGaloisProofs.UnitarySatakeSpherical

theorem ArtinGalois.AutomorphicHeckeAnalysis.SatakeUnitarityUniqueness.satUnit_holds : ArtinGalois.AutomorphicHeckeAnalysis.SatakeUnitarityUniqueness.SatUnit := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SatakeUnitarityUniqueness.SatUnit
  intro k _ _ f v ψ b hψ hne hs
  have hsph := ArtinGaloisProofs.UnitarySatakeSpherical.sph_of_mem hψ hne
  obtain ⟨⟨hc, -⟩, -⟩ := ArtinGaloisProofs.F8B_cen.cen_main f.cusp hsph hψ hne
  have := ArtinGaloisProofs.UnitarySatakeSpherical.satake_map_conj_eq_map_inv₃ ⟨f.n, f.pos, ψ, hc⟩ v b hs
  exact this
