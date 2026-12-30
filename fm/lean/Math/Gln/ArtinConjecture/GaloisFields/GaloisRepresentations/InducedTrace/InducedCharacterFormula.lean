import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.WeilGroupFixer
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducedTraceFormula
open LocalCorrespondence CharactersWithLocalConditions

theorem pInd' : ParameterInductionCompat :=
  WeilDeligneDictionary.pInd WeilDeligneDictionary.flat WeilDeligneDictionary.pIso (WeilDeligneDictionary.pSum WeilDeligneDictionary.flat WeilDeligneDictionary.pIso) (WeilDeligneDictionary.ovFact LocalCorrespondence.resInj) WeilDeligneDictionary.inducedWeilDeligneExistence_holds WeilDeligneDictionary.indPar

theorem over_one_of_le {p p' : WeilDeligneTheory.Pt} (hl : p.IsLocalExtension p') : WeilDeligneTheory.Ov p p' 1 := ⟨hl.1, one_mem _, by simpa using hl.2.symm⟩

theorem parameterCharacter_ind {p p' : WeilDeligneTheory.Pt} (hl : p.IsLocalExtension p') (φ : WeilDeligneTheory.Par p') :
    WeilDeligneTheory.chP p (AutomorphicRepresentationsGL.indP p p' 1 φ) = WeilDeligneTheory.induceCharacter p.W p'.W (WeilDeligneTheory.chP p' φ) := by
  rw [LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_induced (over_one_of_le hl) φ]
  have hw : WeilDeligneTheory.WW p.k p'.P = p.W := by rw [← hl.2]
  rw [hw]
  funext g
  by_cases hg : g ∈ p.W
  · rw [WeilDeligneTheory.restrictConjCharacter_of_mem hg]; simp
  · rw [WeilDeligneTheory.restrictConjCharacter_of_not_mem hg]; exact (WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ hg).symm

theorem parameterCharacter_add₂ (p : WeilDeligneTheory.Pt) (φ ψ : WeilDeligneTheory.Par p) : WeilDeligneTheory.chP p (φ + ψ) = WeilDeligneTheory.chP p φ + WeilDeligneTheory.chP p ψ := by
  unfold WeilDeligneTheory.chP
  rw [Multiset.map_add, Multiset.sum_add]

theorem parameterCharacter_zero (p : WeilDeligneTheory.Pt) : WeilDeligneTheory.chP p 0 = 0 := by
  unfold WeilDeligneTheory.chP
  simp

theorem parameterCharacter_sum {ι : Type} (s : Finset ι) (p : WeilDeligneTheory.Pt) (φ : ι → WeilDeligneTheory.Par p) :
    WeilDeligneTheory.chP p (∑ i ∈ s, φ i) = ∑ i ∈ s, WeilDeligneTheory.chP p (φ i) := by
  induction s using Finset.induction_on with
  | empty => simp [parameterCharacter_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, parameterCharacter_add₂, ih]

theorem model_ch_theta_apply {x : LF} (M : LocalFieldModel x) (t : x.W → ℂ) (w : x.W) : M.ch t (M.θ w) = t w := by
  unfold LocalFieldModel.ch
  rw [WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (M.θ w).2]
  simp

theorem tr_ind {x : LF} (M : LocalFieldModel x) {ι : Type} [Fintype ι] {y : ι → LF} (e : ∀ i, Ext x (y i))
    (M' : ∀ i, LocalFieldModel (y i)) (hle : ∀ i, M.pt.IsLocalExtension (M' i).pt) (hi : ∀ i z, (e i).b (M.ι z) = (M' i).ι z)
    {m n : ℕ} (V : ∀ i, WD (y i) m) (U : WD x n) (hU : WD.IsInd e V U) (w : x.W) :
    U.tr w = ∑ i, WeilDeligneTheory.induceCharacter M.pt.W (M' i).pt.W ((M' i).ch (V i).tr) (M.θ w) := by
  have ov : ∀ i, LocalCorrespondence.ModelLiesOver (e i) M (M' i) 1 := fun i => ⟨(hle i).1, one_mem _, fun z => by simpa using hi i z⟩
  have hp := (pInd' x M ι y e M' (fun _ => 1) ov m n V U).1 hU
  rw [← model_ch_theta_apply M U.tr w, ← (((WeilDeligneDictionary.flat x M).2 n).1 U).2.2.1, hp, parameterCharacter_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [parameterCharacter_ind (hle i), (((WeilDeligneDictionary.flat (y i) (M' i)).2 m).1 (V i)).2.2.1]

end ArtinGaloisProofs.InducedTraceFormula
