import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CharacterDefs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CoefficientSystem.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TriangularCharValues
open NumberField IsDedekindDomain
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinAllFieldsProofs.ResidualEigenfunction
open ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem (modelCompletionExtension continuous_modelCompletionExtension modelCompletionExtension_algebraMap modelPadicEmbeddingOfComplex modelComplexConjRingHom mem_placeOfEmbedding_asIdeal_iff unitaryElementAtSplitPlace_components over_of conj_conj)
open ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel (cj)
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n p : ℕ} [hp : Fact p.Prime]

theorem norm_aut (θ : AutomorphyLiftingStatement.Ql p ≃ₐ[ℚ_[p]] AutomorphyLiftingStatement.Ql p) (x : AutomorphyLiftingStatement.Ql p) : ‖θ x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv θ x).symm

theorem fixed_mem (x : AutomorphyLiftingStatement.Ql p) (h : ∀ θ : AutomorphyLiftingStatement.Ql p ≃ₐ[ℚ_[p]] AutomorphyLiftingStatement.Ql p, θ x = x) :
    ∃ c : ℚ_[p], x = algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) c := by
  have : IsGalois ℚ_[p] (AutomorphyLiftingStatement.Ql p) := inferInstanceAs (IsGalois ℚ_[p] (AlgebraicClosure ℚ_[p]))
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 h
  exact ⟨c, hc.symm⟩

def completionExtension (w : Pl k) (σ : k →+* AutomorphyLiftingStatement.Ql p) (h : DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w) : Fv k w →+* AutomorphyLiftingStatement.Ql p := h ▸ modelCompletionExtension σ

theorem continuous_completionExtension (w : Pl k) (σ : k →+* AutomorphyLiftingStatement.Ql p) (h : DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w) : Continuous (completionExtension w σ h) := by
  subst h; exact continuous_modelCompletionExtension σ

theorem completionExtension_algebraMap (w : Pl k) (σ : k →+* AutomorphyLiftingStatement.Ql p) (h : DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w) (x : k) :
    completionExtension w σ h (algebraMap k (Fv k w) x) = σ x := by
  subst h; exact modelCompletionExtension_algebraMap σ x

theorem placeOf_algEquiv_comp (θ : AutomorphyLiftingStatement.Ql p ≃ₐ[ℚ_[p]] AutomorphyLiftingStatement.Ql p) (σ : k →+* AutomorphyLiftingStatement.Ql p) :
    DefiniteUnitaryGroup.placeOfEmbedding₄ (θ.toRingEquiv.toRingHom.comp σ) = DefiniteUnitaryGroup.placeOfEmbedding₄ σ := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  rw [mem_placeOfEmbedding_asIdeal_iff, mem_placeOfEmbedding_asIdeal_iff]
  show ‖θ (σ x)‖ < 1 ↔ _
  rw [norm_aut]

theorem completionExtension_algEquiv_comp (w : Pl k) (θ : AutomorphyLiftingStatement.Ql p ≃ₐ[ℚ_[p]] AutomorphyLiftingStatement.Ql p) (σ : k →+* AutomorphyLiftingStatement.Ql p) (h : DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w)
    (h' : DefiniteUnitaryGroup.placeOfEmbedding₄ (θ.toRingEquiv.toRingHom.comp σ) = w) (y : Fv k w) :
    completionExtension w (θ.toRingEquiv.toRingHom.comp σ) h' y = θ (completionExtension w σ h y) := by
  have hθ : Continuous θ := (AddMonoidHomClass.isometry_of_norm θ (norm_aut θ)).continuous
  refine congrFun (DenseRange.equalizer (HeightOneSpectrum.denseRange_algebraMap k w) (continuous_completionExtension w _ h')
    (hθ.comp (continuous_completionExtension w σ h)) (funext fun x => ?_)) y
  show completionExtension w _ h' (algebraMap k (Fv k w) x) = θ (completionExtension w σ h (algebraMap k (Fv k w) x))
  rw [completionExtension_algebraMap, completionExtension_algebraMap]
  rfl

theorem placeOf_comp_conj_eq (σ : k →+* AutomorphyLiftingStatement.Ql p) : DefiniteUnitaryGroup.placeOfEmbedding₄ (σ.comp (modelComplexConjRingHom k)) = cP (DefiniteUnitaryGroup.placeOfEmbedding₄ σ) := by
  rw [show modelComplexConjRingHom k = (IsCMField.complexConj k).toRingEquiv.toRingHom from rfl, ArtinGaloisProofs.CoefficientPlaceEmbedding.placeOf_comp_complexConj]

theorem p_mem (σ : k →+* AutomorphyLiftingStatement.Ql p) : (p : 𝓞 k) ∈ (DefiniteUnitaryGroup.placeOfEmbedding₄ σ).asIdeal := by
  rw [mem_placeOfEmbedding_asIdeal_iff]
  simpa using (DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := p))

variable (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {W₀ P : Finset (Pl k)}

theorem auxElement_mem (hP : IsHalf p W₀ P) (j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I) : DefiniteUnitaryGroup.placeOfEmbedding₄ (IntegralHighestWeightModel.sg n ι P j) ∈ P := by
  unfold IntegralHighestWeightModel.sg
  split_ifs with h
  · exact h
  · rw [show cj k = modelComplexConjRingHom k from rfl, placeOf_comp_conj_eq]
    exact (hP.tot _ (p_mem _)).resolve_left h

theorem infinitePlace_mk_padicEmbedding_eq (j : InfinitePlace k) : InfinitePlace.mk (ι.toRingHom.comp (IntegralHighestWeightModel.sg n ι P j)) = j := by
  have h0 : ι.toRingHom.comp (modelPadicEmbeddingOfComplex ι j.embedding) = j.embedding := RingHom.ext fun x => by simp [modelPadicEmbeddingOfComplex]
  unfold IntegralHighestWeightModel.sg
  split_ifs
  · exact h0.symm ▸ InfinitePlace.mk_embedding j
  · have h1 : ι.toRingHom.comp ((modelPadicEmbeddingOfComplex ι j.embedding).comp (cj k)) = ComplexEmbedding.conjugate j.embedding :=
      RingHom.ext fun x => by simp [modelPadicEmbeddingOfComplex, cj, modelComplexConjRingHom, IsCMField.complexEmbedding_complexConj]
    exact h1.symm ▸ (InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding j)

theorem exists_padicEmbedding_eq_of_isHalf (hP : IsHalf p W₀ P) (σ : k →+* AutomorphyLiftingStatement.Ql p) (hσ : DefiniteUnitaryGroup.placeOfEmbedding₄ σ ∈ P) :
    ∃ j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I, IntegralHighestWeightModel.sg n ι P j = σ := by
  refine ⟨InfinitePlace.mk (ι.toRingHom.comp σ), ?_⟩
  unfold IntegralHighestWeightModel.sg
  rcases InfinitePlace.embedding_mk_eq (ι.toRingHom.comp σ) with h | h
  · have e : modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ (InfinitePlace.mk (ι.toRingHom.comp σ))) = σ :=
      RingHom.ext fun x => by
        show ι.symm ((InfinitePlace.mk (ι.toRingHom.comp σ)).embedding x) = σ x
        rw [h]; simp
    rw [e, if_pos hσ]
  · have e : modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ (InfinitePlace.mk (ι.toRingHom.comp σ))) = σ.comp (modelComplexConjRingHom k) :=
      RingHom.ext fun x => by
        show ι.symm ((InfinitePlace.mk (ι.toRingHom.comp σ)).embedding x) = σ (modelComplexConjRingHom k x)
        rw [h, ComplexEmbedding.conjugate_coe_eq]
        show ι.symm ((starRingEnd ℂ) ((ι.toRingHom.comp σ) x)) = σ (IsCMField.complexConj k x)
        rw [← IsCMField.complexEmbedding_complexConj]
        exact ι.symm_apply_apply _
    have hn : DefiniteUnitaryGroup.placeOfEmbedding₄ (σ.comp (modelComplexConjRingHom k)) ∉ P := by
      rw [placeOf_comp_conj_eq]
      exact (hP.mem _ hσ).2
    rw [e, if_neg hn, show cj k = modelComplexConjRingHom k from rfl, conj_conj]

theorem chi_triangular_eq_prod_embeddings (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (hP : IsHalf p W₀ P) (w : Pl k) (hwP : w ∈ P)
    (hw : w ∉ Z.SB) (b : GLv (Fin (2 * n + 1)) w) (c : Fin (2 * n + 1) → ℤ)
    (hc : ∀ σ : k →+* AutomorphyLiftingStatement.Ql p, DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w → ∀ i, l.a (ι.toRingHom.comp σ) i = c i) :
    ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.chi Z ι l P (unitaryElementAtSplitPlace Z w hw b) =
      ∏ j : {j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I // DefiniteUnitaryGroup.placeOfEmbedding₄ (IntegralHighestWeightModel.sg n ι P j) = w}, ∏ i, completionExtension w (IntegralHighestWeightModel.sg n ι P j.1) j.2 (b.val i i) ^ c i := by
  have hne : cP w ≠ w := fun h => (hP.mem w hwP).2 (h.symm ▸ hwP)
  obtain ⟨h1, h2⟩ := unitaryElementAtSplitPlace_components Z w hw hne b
  have hw1 : ∀ σ : k →+* AutomorphyLiftingStatement.Ql p, ∀ h : DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w, ∀ i,
      ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.glAt Z σ (unitaryElementAtSplitPlace Z w hw b) i i = completionExtension w σ h (b.val i i) := by
    intro σ h i
    subst h
    rw [ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.glAt, dif_pos hw, h1]
    rfl
  have hoff : ∀ σ : k →+* AutomorphyLiftingStatement.Ql p, DefiniteUnitaryGroup.placeOfEmbedding₄ σ ∈ P → DefiniteUnitaryGroup.placeOfEmbedding₄ σ ≠ w → ∀ i,
      ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.glAt Z σ (unitaryElementAtSplitPlace Z w hw b) i i = 1 := by
    intro σ hσ hne' i
    have : DefiniteUnitaryGroup.placeOfEmbedding₄ σ ≠ cP w := fun h => (hP.mem w hwP).2 (h ▸ hσ)
    unfold ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.glAt
    by_cases hs : DefiniteUnitaryGroup.placeOfEmbedding₄ σ ∉ Z.SB
    · rw [dif_pos hs, h2 _ hne' this, map_one]
      simp
    · rw [dif_neg hs, Matrix.one_apply_eq]
  unfold ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.chi
  symm
  refine (Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_).trans
    ((Finset.prod_subtype (Finset.univ.filter fun j => DefiniteUnitaryGroup.placeOfEmbedding₄ (IntegralHighestWeightModel.sg n ι P j) = w) (by simp)
      (fun j => ∏ i, ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.glAt Z (IntegralHighestWeightModel.sg n ι P j) (unitaryElementAtSplitPlace Z w hw b) i i ^
        l.a (ι.toRingHom.comp (IntegralHighestWeightModel.sg n ι P j)) i)).symm.trans
      (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_))
  · rw [hw1 _ j.2, hc _ j.2]
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [hoff _ (auxElement_mem ι hP j) (by simpa using hj), one_zpow]

theorem chi_mem (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (hP : IsHalf p W₀ P) (w : Pl k) (hwP : w ∈ P)
    (hw : w ∉ Z.SB) (b : GLv (Fin (2 * n + 1)) w) (c : Fin (2 * n + 1) → ℤ)
    (hc : ∀ σ : k →+* AutomorphyLiftingStatement.Ql p, DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w → ∀ i, l.a (ι.toRingHom.comp σ) i = c i) :
    ∃ x : ℚ_[p], ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.chi Z ι l P (unitaryElementAtSplitPlace Z w hw b) = algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) x := by
  rw [chi_triangular_eq_prod_embeddings ι Z l hP w hwP hw b c hc]
  refine fixed_mem _ fun θ => ?_
  let J := {j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I // DefiniteUnitaryGroup.placeOfEmbedding₄ (IntegralHighestWeightModel.sg n ι P j) = w}
  have hs : ∀ j : J, ∃ j' : J, IntegralHighestWeightModel.sg n ι P j'.1 = θ.toRingEquiv.toRingHom.comp (IntegralHighestWeightModel.sg n ι P j.1) := fun j => by
    have h : DefiniteUnitaryGroup.placeOfEmbedding₄ (θ.toRingEquiv.toRingHom.comp (IntegralHighestWeightModel.sg n ι P j.1)) = w := (placeOf_algEquiv_comp θ _).trans j.2
    obtain ⟨j', hj'⟩ := exists_padicEmbedding_eq_of_isHalf (n := n) ι hP _ (show DefiniteUnitaryGroup.placeOfEmbedding₄ _ ∈ P from h.symm ▸ hwP)
    exact ⟨⟨j', by rw [hj']; exact h⟩, hj'⟩
  choose f hf using hs
  have hinj : Function.Injective f := fun a a' e => by
    have h : θ.toRingEquiv.toRingHom.comp (IntegralHighestWeightModel.sg n ι P a.1) = θ.toRingEquiv.toRingHom.comp (IntegralHighestWeightModel.sg n ι P a'.1) := by
      rw [← hf, ← hf, e]
    have h' : IntegralHighestWeightModel.sg n ι P a.1 = IntegralHighestWeightModel.sg n ι P a'.1 := RingHom.ext fun x => θ.injective (RingHom.congr_fun h x)
    exact Subtype.ext ((infinitePlace_mk_padicEmbedding_eq (n := n) (P := P) ι a.1).symm.trans
      ((congrArg (fun σ => InfinitePlace.mk (ι.toRingHom.comp σ)) h').trans (infinitePlace_mk_padicEmbedding_eq (n := n) (P := P) ι a'.1)))
  rw [map_prod]
  refine Fintype.prod_bijective f (Finite.injective_iff_bijective.1 hinj) _ _ fun j => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀]
  congr 1
  have key : ∀ (σ' : k →+* AutomorphyLiftingStatement.Ql p) (h' : DefiniteUnitaryGroup.placeOfEmbedding₄ σ' = w), σ' = θ.toRingEquiv.toRingHom.comp (IntegralHighestWeightModel.sg n ι P j.1) →
      θ (completionExtension w (IntegralHighestWeightModel.sg n ι P j.1) j.2 (b.val i i)) = completionExtension w σ' h' (b.val i i) := by
    intro σ' h' e
    subst e
    exact (completionExtension_algEquiv_comp w θ _ j.2 h' _).symm
  exact key _ (f j).2 (hf j)

end ArtinAllFieldsProofs.TriangularCharValues
