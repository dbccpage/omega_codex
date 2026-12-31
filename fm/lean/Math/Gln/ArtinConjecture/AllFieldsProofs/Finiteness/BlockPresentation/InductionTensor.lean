import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.InducedModuleTensor.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.ExactFunctorPresentation
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
open scoped TensorProduct

theorem compactInduction_tensor_trivial {K : Type} [Field K] [NumberField K] {M : ℕ} {T : Set (Pl K)} {J : Subgroup (GA K M)}
    (hJ : IsCompactOpenSubgroupAt T J) (R : Type) [CommRing R] (V : Rep.{0} R J) (sm : IsSmoothRep V) (A : ModuleCat.{0} R) :
    ∃ e : (compactInductionFunctor R T J).obj V ⊗ Rep.trivial R (GA K M) A ≅ (compactInductionFunctor R T J).obj (V ⊗ Rep.trivial R J A),
      ∀ (f : (compactInductionFunctor R T J).obj V) (a : A) (g : GA K M), (e.hom.hom (f ⊗ₜ[R] a)).1 g = f.1 g ⊗ₜ[R] a := by
  obtain ⟨C, hC⟩ := hJ.exists_sum
  obtain ⟨e1, h1⟩ := hC R V sm
  obtain ⟨e2, h2⟩ := hC R _ (ArtinAllFieldsProofs.InducedTensorTrivial.isSmooth_tensor_trivial sm A)
  exact ArtinAllFieldsProofs.InducedTensorTrivial.exists_iso _ V A (ArtinAllFieldsProofs.InducedTensorTrivial.bij_of _ e1 e2 (TensorProduct.finsuppLeft R R V A C)
    fun f a => Finsupp.ext fun c => by
      rw [h2, TensorProduct.finsuppLeft_apply_tmul_apply, h1, ArtinAllFieldsProofs.InducedTensorTrivial.inducedTensorMap_tmul])

theorem par_tensor {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
    (X : Side p K) {T : Set (Pl K)} (fin : T.Finite) (nil : IsNilpotent (p : R)) {δ : Fin N → (Af K)ˣ →* Rˣ}
    (sm : ∀ i, IsLocallyConstant (δ i ∘ part T)) (B : Blk N M K) (le : B.V ⊆ T)
    (V : Rep.{0} R (GA K M)) (hV : IsSmoothRep V) (A : ModuleCat.{0} R) :
    ∃ e : (par X T δ B).obj V ⊗ Rep.trivial R (GA K N) A ≅ (par X T δ B).obj (V ⊗ Rep.trivial R (GA K M) A),
      ∀ (f : (par X T δ B).obj V) (a : A) (g : GA K N), (e.hom.hom (f ⊗ₜ[R] a)).1 g = f.1 g ⊗ₜ[R] a := by
  obtain ⟨C, s⟩ := Par.exists_sec X fin le
  obtain ⟨e1, h1⟩ := s.equiv R δ nil sm V hV
  obtain ⟨e2, h2⟩ := s.equiv R δ nil sm _ (ArtinAllFieldsProofs.InducedTensorTrivial.isSmooth_tensor_trivial hV A)
  obtain ⟨ι, e, b⟩ := s.basis
  obtain ⟨L, hL⟩ := ArtinAllFieldsProofs.InducedTensorTrivial.lc_tensor b R V A
  exact ArtinAllFieldsProofs.InducedTensorTrivial.exists_iso _ V A (ArtinAllFieldsProofs.InducedTensorTrivial.bij_of _ e1 e2 L
    fun f a => LocallyConstant.ext fun c => by rw [h2, hL, h1, ArtinAllFieldsProofs.InducedTensorTrivial.inducedTensorMap_tmul])

end ArtinAllFieldsProofs.ExactFunctorPresentation
