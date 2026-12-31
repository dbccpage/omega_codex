import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalOperators.ConvolutionProducts
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalHeckeAction
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas

section evf
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}
variable (Top : (FiniteAdelicGL₁₁ D → Rb D c n 𝔞) → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc)

theorem heckeGeneratorPolynomial_in (hex : ∀ (w : AuxiliaryLevelPlace D n) (k : ℕ), ∃ t, LocPos D w.1 k t) (g : BlockGeneratorIndex (AuxiliaryLevelPlace D n) B.b) :
    InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) (heckeGeneratorIndicator D c n 𝔞 cc g) := by
  rcases g with ⟨w, j | j⟩
  · exact InGeneratedHeckeAlgebra.gen (show _ ∨ _ from Or.inl ⟨w, _, _, Classical.epsilon_spec (hex w (j.val + 1)), rfl⟩)
  · exact InGeneratedHeckeAlgebra.gen (show _ ∨ _ from Or.inl ⟨w, _, _, Classical.epsilon_spec (hex w (B.b + 1 + (j.val + 1))), rfl⟩)

theorem inGeneratedHeckeAlgebra_eval_and_operator_eq (i : ℕ) (h1 : Top (setIndicatorFun (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))) = 𝟙 _)
    (hm : ∀ f g, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) g →
      Top (f + g) = Top f + Top g ∧ Top (cosetConvolution₂ (LevelSubgroup D n cc) f g) = Top g ≫ Top f)
    (hz : ∀ (z : ℤ) f, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → Top (z • f) = z • Top f)
    (hex : ∀ (w : AuxiliaryLevelPlace D n) (k : ℕ), ∃ t, LocPos D w.1 k t) (ψP ψM : AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc)
    (hops : ∀ g, hop (Top (heckeGeneratorIndicator D c n 𝔞 cc g)) i = heckeGeneratorOperator ψP ψM i g) (F : List (GeneratorWordTerm (AuxiliaryLevelPlace D n) B.b)) :
    InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) (evF D c n 𝔞 cc F) ∧ hop (Top (evF D c n 𝔞 cc F)) i = evH ψP ψM i F := by
  unfold evF evH
  induction F with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨InGeneratedHeckeAlgebra.zero, by rw [top_zero Top hm, cohomologyOperator_zero]⟩
  | cons t F ih =>
    obtain ⟨hP, eP⟩ := top_foldr Top i h1 hm (heckeGeneratorIndicator D c n 𝔞 cc) (heckeGeneratorPolynomial_in hex) (heckeGeneratorOperator ψP ψM i) hops t.2
    simp only [List.map_cons, List.sum_cons]
    refine ⟨InGeneratedHeckeAlgebra.add (InGeneratedHeckeAlgebra.zsmul _ hP) ih.1, ?_⟩
    rw [(hm _ _ (InGeneratedHeckeAlgebra.zsmul _ hP) ih.1).1, hop_map_add, hz _ _ hP, hop_map_zsmul, eP, ih.2, Int.cast_smul_eq_zsmul]

theorem top_sum_apply (i : ℕ)
    (hm : ∀ f g, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) g →
      Top (f + g) = Top f + Top g ∧ Top (cosetConvolution₂ (LevelSubgroup D n cc) f g) = Top g ≫ Top f)
    {K : ℕ} (H : Fin K → FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (hH : ∀ k, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) (H k)) (x) :
    ∑ k, hop (Top (H k)) i x = hop (Top (∑ k, H k)) i x := by
  rw [(top_sum Top hm H hH Finset.univ).2, cohomologyOperator_sum, LinearMap.sum_apply]

end evf

theorem localHecke_of_convolution_operators : OpsIn2 → ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → ConvOpR → ConvolutionIdentityAtQOne → LocalHeckeResCorIdentity := by
  intro _ _ hA hB
  unfold LocalHeckeResCorIdentity
  intro _ _ B D c W0 n 𝔞 hp hk
  obtain ⟨c1, hA'⟩ := hA B D c W0 n 𝔞 hp hk
  obtain ⟨c2, hB'⟩ := hB B D c W0 n 𝔞 hp hk
  refine ⟨max c1 c2, fun cc hcc πU hπU ψU ψP ψM ψΥ hU hP hM hΥ i => ?_⟩
  obtain ⟨hex, Top, h1, hm, hz, hdc, hups⟩ :=
    hA' cc (le_of_max_le_left hcc) πU hπU ψU ψP ψM ψΥ hU hP hM hΥ i
  have hBB := hB' cc (le_of_max_le_right hcc) πU hπU ψU ψP ψM ψΥ hU hP hM hΥ i
  intro K F G hK x
  have hops : ∀ g, hop (Top (heckeGeneratorIndicator D c n 𝔞 cc g)) i = heckeGeneratorOperator ψP ψM i g := by
    rintro ⟨w, j | j⟩
    · show hop (Top (setIndicatorFun (doubleCosetSet₅ (LevelSubgroup D n cc) (tPos D w.1 (j.val + 1))))) i = hop (ψP w (j.val + 1)) i
      have hL : LocPos D w.1 (j.val + 1) (tPos D w.1 (j.val + 1)) := Classical.epsilon_spec (hex w (j.val + 1))
      obtain ⟨n', j', hOv, e, he, hloc⟩ := id hL
      have hpk : IsPosK D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w.1 (j.val + 1)
          (positiveMonoidAction D c W0 n (bI D c n 𝔞)) (ψP w (j.val + 1)) :=
        And.right (hP w (j.val + 1) (by have := j.isLt; omega))
      rw [hdc w _ (tPos D w.1 (j.val + 1)) (ψP w (j.val + 1)) hL (hpk n' j' hOv e he _ hloc)]
    · show hop (Top (setIndicatorFun (doubleCosetSet₅ (LevelSubgroup D n cc) (tPos D w.1 (B.b + 1 + (j.val + 1)))))) i = hop (ψM w (j.val + 1)) i
      have hL : LocPos D w.1 (B.b + 1 + (j.val + 1)) (tPos D w.1 (B.b + 1 + (j.val + 1))) :=
        Classical.epsilon_spec (hex w (B.b + 1 + (j.val + 1)))
      obtain ⟨n', j', hOv, e, he, hloc⟩ := id hL
      have hpk : IsPosK D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w.1 (B.b + 1 + (j.val + 1))
          (positiveMonoidAction D c W0 n (bI D c n 𝔞)) (ψM w (j.val + 1)) :=
        And.right (hM w (j.val + 1) (by have := j.isLt; omega))
      rw [hdc w _ (tPos D w.1 (B.b + 1 + (j.val + 1))) (ψM w (j.val + 1)) hL (hpk n' j' hOv e he _ hloc)]
  have hE := inGeneratedHeckeAlgebra_eval_and_operator_eq Top i h1 hm hz hex ψP ψM hops
  have hu : InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) (setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))) :=
    InGeneratedHeckeAlgebra.gen (show _ ∨ _ from Or.inr rfl)
  have hΥ' : hop ψΥ i = hop (Top (setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D)))) i := by rw [hups ψΥ hΥ]
  have hH1 : ∀ k, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) (cosetConvolution₂ (LevelSubgroup D n cc) (evF D c n 𝔞 cc (F k))
      (cosetConvolution₂ (LevelSubgroup D n cc) (setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))) (evF D c n 𝔞 cc (G k)))) :=
    fun k => InGeneratedHeckeAlgebra.conv (hE (F k)).1 (InGeneratedHeckeAlgebra.conv hu (hE (G k)).1)
  have hH2 : ∀ k, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc)
      (cosetConvolution₂ (LevelSubgroup D n cc) (evF D c n 𝔞 cc (F k)) (evF D c n 𝔞 cc (G k))) :=
    fun k => InGeneratedHeckeAlgebra.conv (hE (F k)).1 (hE (G k)).1
  calc ∑ k, evH ψP ψM i (F k) (hop ψΥ i (evH ψP ψM i (G k) x))
      = ∑ k, hop (Top (cosetConvolution₂ (LevelSubgroup D n cc) (evF D c n 𝔞 cc (F k))
          (cosetConvolution₂ (LevelSubgroup D n cc) (setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))) (evF D c n 𝔞 cc (G k))))) i x := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [(hm _ _ (hE (F k)).1 (InGeneratedHeckeAlgebra.conv hu (hE (G k)).1)).2, (hm _ _ hu (hE (G k)).1).2, cohomologyOperator_comp, cohomologyOperator_comp,
          (hE (F k)).2, (hE (G k)).2, hΥ']
        rfl
    _ = hop (Top (∑ k, cosetConvolution₂ (LevelSubgroup D n cc) (evF D c n 𝔞 cc (F k))
          (cosetConvolution₂ (LevelSubgroup D n cc) (setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))) (evF D c n 𝔞 cc (G k))))) i x :=
        top_sum_apply Top i hm _ hH1 x
    _ = hop (Top (∑ k, cosetConvolution₂ (LevelSubgroup D n cc) (evF D c n 𝔞 cc (F k)) (evF D c n 𝔞 cc (G k)))) i x := by
        rw [hBB K F G hK]
    _ = ∑ k, hop (Top (cosetConvolution₂ (LevelSubgroup D n cc) (evF D c n 𝔞 cc (F k)) (evF D c n 𝔞 cc (G k)))) i x :=
        (top_sum_apply Top i hm _ hH2 x).symm
    _ = ∑ k, evH ψP ψM i (F k) (evH ψP ψM i (G k) x) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [(hm _ _ (hE (F k)).1 (hE (G k)).1).2, cohomologyOperator_comp, (hE (F k)).2, (hE (G k)).2]
        rfl

end ArtinGaloisProofs.LocalHeckeAction
