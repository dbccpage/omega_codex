import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CharacterNorm.ChosenEmbeddings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.Cong
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n p : ℕ} [hp : Fact p.Prime]

theorem glAt_w (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (σ : k →+* AutomorphyLiftingStatement.Ql p) {w : Pl k} (h : DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w) (hw : w ∉ Z.SB)
    (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) {b : GLv (Fin (2 * n + 1)) w} (hg : Z.gl hw (prW w g.1) = b) (i : Fin (2 * n + 1))
    {y : k} (hy : valuation k w y = WithZero.exp (-1)) {m : ℤ} (hm : Valued.v (b.val i i) = WithZero.exp m) :
    ‖glAt Z σ g i i‖ = ‖σ y‖ ^ (-m) := by
  subst h; subst hg
  unfold glAt
  rw [dif_pos hw, Matrix.map_apply]
  exact norm_modelCompletionExtension_eq_zpow σ hy hm

theorem glAt_one (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (σ : k →+* AutomorphyLiftingStatement.Ql p) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (hS : DefiniteUnitaryGroup.placeOfEmbedding₄ σ ∉ Z.SB)
    (h1 : prW (DefiniteUnitaryGroup.placeOfEmbedding₄ σ) g.1 = 1) : glAt Z σ g = 1 := by
  unfold glAt
  rw [dif_pos hS, h1, map_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem c2 (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (p : ℕ)
    [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (W₀ P : Finset (Pl k))
    (H : ThetaMeasures.CharacterCongruences.HighestWeightCharacterHypotheses k n p ι κ l W₀ P) (hD : ArtinAllFieldsProofs.EligibleFormCount.Count.SplitPlaceDecomposition) :
    ThetaMeasures.CharacterCongruences.C2 k n unr so p ι κ l W₀ P := by
  intro w hwW hw b hb
  have hwP : w ∈ P := H.half.sub hwW
  have hwp : (p : 𝓞 k) ∈ w.asIdeal := (H.W_p w hwW).1
  obtain ⟨hc, hq, -⟩ := H.over_p w hwp
  obtain ⟨hgl, hoff, -⟩ := hD k n unr so w hw H.one_le hc
  have hSB : ∀ u : Pl k, u ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB := fun u => by
    show u ∉ (∅ : Finset (Pl k)); simp
  have hS : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → u ∈ P ∪ P.image cP := by
    intro u hu
    rcases H.half.tot u hu with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨cP u, h, UnitaryLift.conjPlace_conjPlace₆ u⟩)
  obtain ⟨y, hy1, hy2, hy3⟩ := exists_unif (P ∪ P.image cP) w (Finset.mem_union_left _ hwP)
  have hyo : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → u ≠ w → y ∉ u.asIdeal := fun u hu h => hy3 u (hS u hu) h
  have habs : Ideal.absNorm w.asIdeal = p ^ 2 := by
    have := hq; rw [SymplecticTransfer.qv.eq_1] at this; exact_mod_cast this
  have hN := norm_unif p w hy1 hy2 hyo habs
  have hvy := val_unif (k := k) hy1 hy2
  have hprod : ∏ τ ∈ Finset.univ.filter (fun τ : k →+* AutomorphyLiftingStatement.Ql p => DefiniteUnitaryGroup.placeOfEmbedding₄ τ = w), ‖τ (y : k)‖ = ((p : ℝ) ^ 2)⁻¹ := by
    rw [← hN, ← prod_emb, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun τ : k →+* AutomorphyLiftingStatement.Ql p => DefiniteUnitaryGroup.placeOfEmbedding₄ τ = w),
      Finset.prod_eq_one (s := Finset.univ.filter fun τ : k →+* AutomorphyLiftingStatement.Ql p => ¬ DefiniteUnitaryGroup.placeOfEmbedding₄ τ = w)
        (fun τ hτ => norm_eq_one (hyo _ (p_mem τ) (Finset.mem_filter.1 hτ).2)), mul_one]
  have hdiag : ∀ i, b.val i i ≠ 0 := by
    have hdet : b.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero
    rw [Matrix.det_of_isUpperTriangular hb] at hdet
    exact fun i => Finset.prod_ne_zero_iff.1 hdet i (Finset.mem_univ i)
  choose m hm using fun i => val_exp (hdiag i)
  have hnb : ∀ i, ‖b.val i i‖ = SymplecticTransfer.qv w ^ (m i) := fun i => SymplecticTransfer.norm_of_val w (hm i)
  have hJ : ∀ (j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I) (i : Fin (2 * n + 1)),
      ‖glAt (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) (sg n ι P j) (ArtinAllFieldsProofs.EligibleFormCount.Count.unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w hw b) i i‖ ^
        (l.a (ι.toRingHom.comp (sg n ι P j)) i) =
      if DefiniteUnitaryGroup.placeOfEmbedding₄ (sg n ι P j) = w then (‖sg n ι P j (y : k)‖ ^ (-m i)) ^ (((κ : ℤ) - 1) * ((n : ℤ) - i.val)) else 1 := by
    intro j i
    by_cases hσ : DefiniteUnitaryGroup.placeOfEmbedding₄ (sg n ι P j) = w
    · rw [if_pos hσ]
      have ha : l.a (ι.toRingHom.comp (sg n ι P j)) i = ((κ : ℤ) - 1) * ((n : ℤ) - i.val) := by
        refine H.wt_W _ i ⟨w, hwW, fun x => ?_⟩
        rw [← hσ, norm_lt_one_iff_mem (sg n ι P j) x]
        simp
      rw [ha, glAt_w _ _ hσ hw _ (hgl b) i hvy (hm i)]
    · rw [if_neg hσ]
      have hne : DefiniteUnitaryGroup.placeOfEmbedding₄ (sg n ι P j) ≠ cP w := fun e =>
        (H.half.mem w hwP).2 (e ▸ plOf_sg_mem H.half ι j)
      rw [glAt_one _ _ _ (hSB _) (hoff b _ hσ hne)]
      simp
  unfold ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.chi
  rw [norm_prod]
  calc ∏ j, ‖∏ i, glAt (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) (sg n ι P j) (ArtinAllFieldsProofs.EligibleFormCount.Count.unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w hw b) i i ^
          l.a (ι.toRingHom.comp (sg n ι P j)) i‖
      = ∏ j, ∏ i, (if DefiniteUnitaryGroup.placeOfEmbedding₄ (sg n ι P j) = w then
          (‖sg n ι P j (y : k)‖ ^ (-m i)) ^ (((κ : ℤ) - 1) * ((n : ℤ) - i.val)) else 1) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [norm_prod]
        exact Finset.prod_congr rfl fun i _ => by rw [norm_zpow, hJ j i]
    _ = ∏ j ∈ Finset.univ.filter (fun j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I => DefiniteUnitaryGroup.placeOfEmbedding₄ (sg n ι P j) = w),
          ∏ i, (‖sg n ι P j (y : k)‖ ^ (-m i)) ^ (((κ : ℤ) - 1) * ((n : ℤ) - i.val)) := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun j _ => ?_
        split_ifs <;> simp
    _ = ∏ i, ∏ j ∈ Finset.univ.filter (fun j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I => DefiniteUnitaryGroup.placeOfEmbedding₄ (sg n ι P j) = w),
          (‖sg n ι P j (y : k)‖ ^ (-m i)) ^ (((κ : ℤ) - 1) * ((n : ℤ) - i.val)) := Finset.prod_comm
    _ = ∏ i, ((∏ τ ∈ Finset.univ.filter (fun τ : k →+* AutomorphyLiftingStatement.Ql p => DefiniteUnitaryGroup.placeOfEmbedding₄ τ = w), ‖τ (y : k)‖) ^ (-m i)) ^
          (((κ : ℤ) - 1) * ((n : ℤ) - i.val)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← prod_chosenEmbedding_over_place H.half ι hwP, Finset.prod_zpow, Finset.prod_zpow]
    _ = ∏ i, ‖b.val i i‖ ^ (((κ : ℤ) - 1) * ((n : ℤ) - i.val)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hprod, hnb, hq, inv_zpow', neg_neg]

end ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.Cong
