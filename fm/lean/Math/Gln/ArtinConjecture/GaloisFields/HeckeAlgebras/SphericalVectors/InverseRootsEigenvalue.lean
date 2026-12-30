import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.CapelliHypotheses
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.TransposeInverse
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SphericalEigenvalueInverseRoots

theorem perm_of_map_eq {α : Type} {N : ℕ} (f y : Fin N → α)
    (h : Finset.univ.val.map f = Finset.univ.val.map y) : ∃ σ : Equiv.Perm (Fin N), f = y ∘ σ := by
  have hc : ∀ v, Fintype.card {k // f k = v} = Fintype.card {k // y k = v} := by
    intro v
    have := congrArg (Multiset.count v) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card_def, eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun v => Fintype.equivOfCardEq (hc v),
    funext fun k => (Equiv.ofFiberEquiv_map _ k).symm⟩

end ArtinGaloisProofs.SphericalEigenvalueInverseRoots

theorem ArtinGalois.AutomorphicHeckeAnalysis.CapelliGelfandInvariants.sphericalEigenvalue_inverseRoots_holds : ArtinGalois.AutomorphicHeckeAnalysis.CapelliGelfandInvariants.SphericalEigenvalueInverseRootsClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.CapelliGelfandInvariants.SphericalEigenvalueInverseRootsClaim ArtinGalois.AutomorphicHeckeAnalysis.CapelliGelfandInvariants.SphericalEigenvalueInverseRoots₂
  intro k _ _ N v x t g ht hx
  unfold ArtinGalois.AdelicMeasuresSpectralDensities.evX
  have hex : ∃ t' : Fin N → ℂ, (∀ i, t' i ≠ 0) ∧ ∀ m, x v m = ∑ i, t' i ^ m :=
    ⟨fun i => (t i)⁻¹, fun i => inv_ne_zero (ht i), hx⟩
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  have hm : Finset.univ.val.map hex.choose = Finset.univ.val.map (fun i => (t i)⁻¹) :=
    AutomorphicRepresentationsGL.psum_inj fun m => by
      simp only [Multiset.map_map, Function.comp_def, Finset.sum_map_val]
      rw [← h2 m, hx m]
  obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.SphericalEigenvalueInverseRoots.perm_of_map_eq _ _ hm
  rw [hσ, ArtinGaloisProofs.a12_satake.lamG_comp_perm v (fun i => inv_ne_zero (ht i)) σ, ArtinGaloisProofs.SphericalEigenvalueInverseRoots.sphericalEigenvalue_inv_inv v ht]
