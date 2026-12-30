import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.AffineWeylProduct
set_option autoImplicit false
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas MvPolynomial

theorem ArtinGalois.Fam.faithfulActionOfAffineWeyl_holds : ArtinGalois.Fam.FaithfulActionOfAffineWeyl := by
  unfold ArtinGalois.Fam.FaithfulActionOfAffineWeyl
  intro hL hR hM
  intro B D c W0 n 𝔞 hp hk
  obtain ⟨c1, h1⟩ := hR B D c W0 n 𝔞 hp hk
  refine ⟨c1, fun cc hcc πU hπ ψU ψP ψM ψΥ hU hP hM' hY i => ?_⟩
  obtain ⟨hfin, ι, hfaith, hconv, hJ, hK, hG⟩ := h1 cc hcc πU hπ ψU ψP ψM ψΥ hU hP hM' hY i
  obtain ⟨T, hcov, hdis, aJ, aK, aG, a0, aAC, aZ, hAct, hActsByMatrixKernel, hId, hEg, hUps, hFa⟩ :=
    hM (AuxiliaryLevelPlace D n) B.b (Rb D c n 𝔞)
  have key : ∀ f, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → biInvariantFiniteNonneg (fun x => f (ι x)) := by
    intro f hf
    induction hf with
    | gen hg =>
      rcases hg with ⟨w, k, t, ht, rfl⟩ | rfl
      · rw [show (fun x => (setIndicatorFun (doubleCosetSet₅ (LevelSubgroup D n cc) t) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (ι x)) = minusculeDoubleCosetIndicator w k from
          funext (hG w k t ht)]
        exact aG w k
      · rw [show (fun x => (setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D)) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (ι x)) = finiteWeylIndicator from funext hK]
        exact aK
    | one =>
      rw [show (fun x => (setIndicatorFun (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D)) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (ι x)) = leviWeylIndicator from funext hJ]
      exact aJ
    | zero => exact a0
    | add _ _ ih1 ih2 => exact (aAC _ _ ih1 ih2).1
    | zsmul z _ ih => exact aZ z _ ih
    | conv hf hg ih1 ih2 =>
      rw [show (fun x => cosetConvolution₂ (LevelSubgroup D n cc) _ _ (ι x)) = affineWeylConvolution T _ _ from funext (hconv T hcov hdis _ _ hf hg)]
      exact (aAC _ _ ih1 ih2).2
  have hN : D.N = 2 * B.b + 1 := B.hp
  have tpos : ∀ (w : AuxiliaryLevelPlace D n) (k : ℕ), k ≤ D.N → LocPos D w.1 k (tPos D w.1 k) := fun w k hkN =>
    Classical.epsilon_spec (hL B D n w k hkN)
  refine ⟨fun f y => affineWeylPolynomialAction T (fun x => f (ι x)) y, T, hcov, hdis, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g hf hg y hy
    have H := hAct _ _ (key f hf) (key g hg) y hy
    refine ⟨(hAct _ _ (key f hf) (key f hf) y hy).1, H.2.1, ?_⟩
    show affineWeylPolynomialAction T (fun x => cosetConvolution₂ (LevelSubgroup D n cc) f g (ι x)) y = _
    rw [show (fun x => cosetConvolution₂ (LevelSubgroup D n cc) f g (ι x)) = affineWeylConvolution T _ _ from funext (hconv T hcov hdis _ _ hf hg)]
    exact H.2.2
  · intro z f hf y hy
    exact hActsByMatrixKernel z _ (key f hf) y hy
  · intro y hy
    show affineWeylPolynomialAction T (fun x => (setIndicatorFun (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D)) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (ι x)) y = y
    rw [show (fun x => (setIndicatorFun (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D)) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (ι x)) = leviWeylIndicator from funext hJ]
    exact hId y hy
  · rintro ⟨w, j | j⟩ y hy
    · show affineWeylPolynomialAction T (fun x => (setIndicatorFun (doubleCosetSet₅ (LevelSubgroup D n cc) (tPos D w.1 (j.val + 1))) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (ι x)) y = _
      have hj := j.isLt
      rw [_root_.funext (hG w (j.val + 1) _ (tpos w (j.val + 1) (by omega)))]
      exact hEg (w, Sum.inl j) y hy
    · show affineWeylPolynomialAction T (fun x => (setIndicatorFun (doubleCosetSet₅ (LevelSubgroup D n cc) (tPos D w.1 (B.b + 1 + (j.val + 1)))) :
        FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (ι x)) y = _
      have hj := j.isLt
      rw [_root_.funext (hG w (B.b + 1 + (j.val + 1)) _ (tpos w (B.b + 1 + (j.val + 1)) (by omega)))]
      exact hEg (w, Sum.inr j) y hy
  · intro y hy
    show affineWeylPolynomialAction T (fun x => (setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D)) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (ι x)) y = _
    rw [show (fun x => (setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D)) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (ι x)) = finiteWeylIndicator from funext hK]
    exact hUps y hy
  · intro f hf h0
    exact hfaith f hf fun x => congrFun (hFa _ (key f hf) h0) x
