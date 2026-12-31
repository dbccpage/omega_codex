import Gln.Functoriality.Statements.ArchimedeanExactness.RegroupedSums
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.HeckeInfinityType
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.TwistedRestrictionIdentity
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
open ArchimedeanWeilGroup.ArchParameterSumRegrouping
theorem realCharacter_parity (e : ℕ) (u : ℂ) {y : ℝ} (hy : y ≠ 0) : chR e u y = chR (decide (Odd e)).toNat u y := by
  unfold chR
  congr 1
  rcases lt_or_gt_of_ne hy with c | c
  · rw [sign_neg c]
    rcases Nat.even_or_odd e with o | o
    · have : ¬ Odd e := Nat.not_odd_iff_even.2 o
      simp [this, o.neg_one_pow]
    · simp [o, o.neg_one_pow]
  · rw [sign_pos c]
    simp
theorem forall_mem_finset_sum_multiset {ι α : Type} (S : Finset ι) (f : ι → Multiset α) (P : α → Prop) (hf : ∀ i ∈ S, ∀ a ∈ f i, P a) :
    ∀ a ∈ ∑ i ∈ S, f i, P a := fun a m => by
  obtain ⟨i, hi, ha⟩ := Multiset.mem_sum.1 m
  exact hf i hi a ha
theorem forall_mem_multiset_add {α : Type} {X Y : Multiset α} {P : α → Prop} (hX : ∀ a ∈ X, P a) (hY : ∀ a ∈ Y, P a) :
    ∀ a ∈ X + Y, P a := fun a m => (Multiset.mem_add.1 m).elim (hX a) (hY a)
theorem small1 {X : RealParameter₃} (s : ∀ a ∈ X, |a.2| < 1 / 2) (e : ℕ) (t : ℝ) : ∀ a ∈ tensorRealParameter₂ X (realCharacterParameter e (t * I)), |a.2| < 1 / 2 := fun a m => by
  obtain ⟨x, hx, b, hb, -, h⟩ := SymmetricPowerDeduction.Loc.mem_tensorParameter.1 m
  have b0 : b = (.inl (decide (Odd e), t), 0) := Multiset.mem_singleton.1
    (show b ∈ ({(Sum.inl (decide (Odd e), t), 0)} : Multiset (SymmetricPowerDeduction.RI × ℝ)) from (realCharacterParameter_mul_I e t) ▸ hb)
  rw [h, b0]
  simpa using s x hx
theorem small2 {X : ComplexParameter₄} (s : ∀ a ∈ X, |a.2.re| < 1 / 2) (l : ℤ) (t : ℝ) : ∀ a ∈ tensorComplexParameter₂ X {(l, t * I)}, |a.2.re| < 1 / 2 := fun a m => by
  rw [tensorComplexParameter_singleton] at m
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 m
  simpa using s x hx
theorem small3 {X : ComplexParameter₄} (s : ∀ a ∈ X, |a.2.re| < 1 / 2) : ∀ a ∈ cjC X, |a.2.re| < 1 / 2 := fun a m => by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 m
  exact s x hx
section
set_option linter.unusedSectionVars false
variable {F K : Fld} [NumberField F] [NumberField K]
theorem tensorRealParameter_weilInduction (h5 : W5) (X : RealParameter₃) (c : ℤ × ℂ) : tensorRealParameter₂ X (weilInductionComplexReal {c}) = weilInductionComplexReal (tensorComplexParameter₂ (restrictRealParameterToComplex X) {c}) := by
  have a := h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 {c} X
  rw [tenC_singleton_comm] at a
  exact (WeilDeligneTheory.laws_real.tensorComm₂ _ _).trans a
theorem real_side (h5 : W5) (X : RealParameter₃) (S : Finset (RP K)) (T : Finset (CP K)) (a : RP K → RealParameter₃) (c : CP K → ℤ × ℂ) :
    tensorRealParameter₂ X (∑ w ∈ S, a w + ∑ w ∈ T, weilInductionComplexReal {c w}) =
      ∑ w ∈ S, tensorRealParameter₂ X (a w) + ∑ w ∈ T, weilInductionComplexReal (tensorComplexParameter₂ (restrictRealParameterToComplex X) {c w}) :=
  (SymmetricPowerDeduction.Loc.tensorParameter_add (l := locR) X _ _).trans (congrArg₂ (· + ·) (SymmetricPowerDeduction.Loc.tensorParameter_sum (l := locR) X _ _)
    ((SymmetricPowerDeduction.Loc.tensorParameter_sum (l := locR) X _ _).trans (Finset.sum_congr rfl fun w _ => tensorRealParameter_weilInduction h5 X (c w))))
end
end ArchimedeanWeilGroup.TwistedRestrictionIdentity
namespace ArchimedeanWeilGroup
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
open ArchimedeanWeilGroup.ArchParameterSumRegrouping ArchimedeanWeilGroup.TwistedRestrictionIdentity
theorem resId (h : ArchimedeanWeilGroup.WeakLiftArchimedeanExactness) (h5 : ArchimedeanWeilGroup.W5) (hI : AdmissibleField.In.InfInd) : ArchimedeanWeilGroup.ResId := by
  intro F K _ _ hFK hA A A' uA uA' W μ e t l t' uμ iμ
  have HI := ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd K μ _ _ _ _ uμ iμ
  set μc : CF K := cf μ.cusp one_pos with hμc
  have uc : μc.f.Unitary := HI.1
  have uμc : AutomorphicTensorProduct.Unit {μc} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uc
  obtain ⟨M, uM, WM⟩ := hA μ uμ
  have B := (LocalHarmonicAnalysis.locAll.2.1 : T.LocInf)
  have rP : ∀ w, μc.f.parR w = realCharacterParameter (e w) (t w * I) := fun w => by
    rw [realCharacterParameter_mul_I]
    refine Hecke.parR_cusp B μ w _ (t w) 0 fun y => (ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.re_eq iμ w y).trans ?_
    rw [Complex.ofReal_zero, zero_add]
    exact realCharacter_parity _ _ y.ne_zero
  have cP : ∀ w, μc.f.parC w = {(l w, t' w * I)} := fun w => Hecke.complexParam_cusp_eq B μ w _ _ (ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.co_eq iμ w)
  have hm := RankinSelbergTheory.Main.ms
  obtain ⟨G1, G2⟩ := h F _ _ (TotallyRealFunctoriality.RealPlaceInduction.pK hFK A' μc uA' uc) (TotallyRealFunctoriality.RealPlaceInduction.pF A M uA uM) (TotallyRealFunctoriality.RealPlaceInduction.eventually_eulerFactor_baseChange_eq hFK uA uM uA' uc W WM)
  obtain ⟨IR, IC⟩ := hI F K hFK {μc} M uμc uM WM
  refine ⟨fun v => ?_, fun v => ?_⟩
  · have L := sum_pairRealParameter_extension hFK uA' uc v
    simp only [rP, cP] at L
    have eM : realParameterOfSum M v = ∑ w : RP K with w.1.comap (incl hFK) = v.1, realCharacterParameter (e w) (t w * I) +
        ∑ w : CP K with w.1.comap (incl hFK) = v.1, weilInductionComplexReal {(l w, t' w * I)} := by
      refine (IR v).trans ?_
      simp only [AdmissibleField.In.isobaricFamily, realParameterOfSum, coI, Multiset.singleton_bind, rP, cP]
    have R := sum_pairRealParameter_pairFamily uA uM v
    rw [eM, real_side h5] at R
    have G := G1 v
    rw [L, R] at G
    have sA := TotallyRealFunctoriality.RealPlaceInduction.small_re hm uA v
    refine G (forall_mem_multiset_add (forall_mem_multiset_add (forall_mem_finset_sum_multiset _ _ _ fun w _ => small1 (TotallyRealFunctoriality.RealPlaceInduction.small_re hm uA' w) _ _)
      (forall_mem_finset_sum_multiset _ _ _ fun w _ => TotallyRealFunctoriality.RealPlaceInduction.small_ind (small2 (TotallyRealFunctoriality.RealPlaceInduction.small_co hm uA' w) _ _)))
      (forall_mem_multiset_add (forall_mem_finset_sum_multiset _ _ _ fun w _ => small1 sA _ _)
      (forall_mem_finset_sum_multiset _ _ _ fun w _ => TotallyRealFunctoriality.RealPlaceInduction.small_ind (small2 (TotallyRealFunctoriality.RealPlaceInduction.small_res sA) _ _))))
  · have cj : ∀ (a : ℤ) (b : ℂ), cjC {(a, b)} = {(-a, b)} := fun _ _ => rfl
    have L := sum_pairComplexParameter_extension hFK uA' uc v
    simp only [cP, cj] at L
    have eM : coI M v = ∑ w : CP K with w.1.comap (incl hFK) = v.1,
        ({(if w.1.embedding.comp (incl hFK) = v.1.embedding then l w else -l w, t' w * I)} : ComplexParameter₄) := by
      refine (IC v).trans ?_
      rw [sum_emb hFK v]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [atEm_one, embeddingParameter_embeddingOver, cP]
      split_ifs
      · rfl
      · rfl
    have R := sum_pairComplexParameter_pairFamily uA uM v
    rw [eM, tenC_sum_right₂] at R
    have G := G2 v
    rw [L, R] at G
    have sA := TotallyRealFunctoriality.RealPlaceInduction.small_co hm uA v
    refine G (forall_mem_multiset_add (forall_mem_finset_sum_multiset _ _ _ ?_) (forall_mem_finset_sum_multiset _ _ _ fun w _ => small2 sA _ _))
    intro w _
    have sw := TotallyRealFunctoriality.RealPlaceInduction.small_co hm uA' w
    split_ifs
    · exact small2 sw _ _
    · exact small2 (small3 sw) _ _
end ArchimedeanWeilGroup
end
