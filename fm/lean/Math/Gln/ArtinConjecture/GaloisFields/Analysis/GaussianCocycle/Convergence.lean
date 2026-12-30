import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.Comparison
import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianCocycle.Summability
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShuffleComparison.RepresentationMatching
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.CoefficientSystems.PolynomialMatching
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.Main
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolynomialRepresentations.Main
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GaussianConvergence
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass

theorem pullS : ArtinGalois.Z.PullbackHasSum := ArtinGalois.Z.pullM_holds ArtinGalois.Z.polHi_holds ArtinGalois.Z.polLo_holds ArtinGalois.Z.theta_decay_at_infinity_holds

theorem ptγ_cone {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (γ : GL (Fin N) K) :
    ptγ X γ ∈ X.cone := by
  intro σ
  rw [ArtinGaloisProofs.LabelCocycleComparison.hm_point_eq_mul_conjTranspose]
  apply Matrix.PosDef.mul_conjTranspose_self
  have hu : IsUnit (γ.val.map σ.1) := by
    have := γ.isUnit.map (RingHom.mapMatrix σ.1)
    simpa using this
  exact Matrix.vecMul_injective_of_isUnit hu

end ArtinGaloisProofs.GaussianConvergence

theorem ArtinGalois.GaussianShuffleComparison.gaussConv_holds : ArtinGalois.GaussianShuffleComparison.GaussConv := by
  unfold ArtinGalois.GaussianShuffleComparison.GaussConv
  intro K _ _ N X E _ _ e Φ 𝒱 k eq P φ hM hS hP hT h0 γ' γ a a' i j H α
  have hfr : α = X.frac P φ a a' (Pi.single (eq.symm j) 1) (Pi.single (eq.symm i) 1) := by
    funext l u
    rw [← ArtinGaloisProofs.LabelCocycleComparison.fracMatch_of_repMatch ArtinGalois.GaussianShuffleComparison.repMatch_holds K N X E e Φ 𝒱 k eq P φ hM hS hP h0 a a' _ _ l u]
    simp only [Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have hG : ArtinGalois.Z.Good α := by
    rw [hfr]
    exact ((ArtinGaloisProofs.GaussianConvergence.pullS _ N X).2 P φ a a' _ _ hP hT).1
  have hH : ∀ r, H r ∈ ArtinGalois.Z.Dom X.ι := fun r =>
    (((ArtinGaloisProofs.GaussianConvergence.pullS _ N X).2 P φ a a' 0 0 hP hT).2 _ (ArtinGaloisProofs.GaussianConvergence.ptγ_cone X (γ' r)) _
      (ArtinGaloisProofs.GaussianConvergence.ptγ_cone X (γ r))).1
  obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.LabelCocycleComparison.Φ_nonempty X
  have : Nonempty X.ι := ⟨(⟨σ, hσ⟩, ⟨0, X.pos⟩, ⟨0, X.pos⟩)⟩
  exact ArtinGaloisProofs.GaussianConvergence.conv_of_good H hH α hG
