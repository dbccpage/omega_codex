import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.BaseChange.FormComparison
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Archimedean
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.LimitFormBaseChange.DiagonalParameters
open Filter NumberField Z.Form.FC
open Z (Form ofRoots resDeg)
open ArtinGaloisProofs.F8T_tower hiding iso_trans exists_frob
open Main.LayerFamilies (pl ovDeg)
open ArtinGalois.Fam (SatAt IsAlmostSphericalCuspForm HasEmbeddingParameter rs)
open ArtinGalois.Aut (HasFiniteLocalParameter)
open LocalCorrespondence (WD lf)
open LocalCorrespondence.LF (deg)
variable {π π₁ : Form} {K : IntermediateField ℚ Qb} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {v : QPlace}

theorem hasInf [IsTotallyComplex K] (pos : 0 < n) (c : IsAlmostSphericalCuspForm φ) {σ P} (h : HasEmbeddingParameter σ φ P) : HasInf φ σ (AutomorphicRepresentationsGL.pz P) := by
  have cx := IsTotallyComplex.isComplex (.mk σ)
  suffices ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ RamanujanSelberg.HasInfinitesimalCharacter σ ψ (AutomorphicRepresentationsGL.pz P) from
    this.imp fun ψ k => (Partner.arch.span _ _ φ pos c.1 c.2 ψ k.1 k.2.1).imp_right (⟨·, k.2.2⟩)
  obtain e | e := InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk σ).mk_embedding
  · obtain ⟨ψ, m, ne, i, -⟩ := (Partner.arch.inf _ _ φ c.1 c.2).2 _ cx _ ((h _ cx).1 e.symm)
    exact ⟨ψ, m, ne, by rwa [e] at i⟩
  · obtain ⟨ψ, m, ne, -, i⟩ := (Partner.arch.inf _ _ φ c.1 c.2).2 _ cx _ ((h _ cx).2 e.symm)
    exact ⟨ψ, m, ne, by simpa [e, AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.antiholomorphicExponents, neg_div] using i⟩

namespace Up
end Up

end ArtinSoluble.L.Fam.LimitFormBaseChange.DiagonalParameters
