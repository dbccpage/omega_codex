import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Functoriality.Statements.ArchimedeanParameters.InductionLemmas
import Gln.Functoriality.Statements.ArchimedeanParameters.Restriction
import Gln.Functoriality.Statements.ArchimedeanExactness.TwistedGammaFactor
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ParameterAlgebra
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RealGammaFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
section
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.InducedParameterOperations
open AutomorphicRepresentationsGL (restrictRealParameterToComplex weilInductionComplexReal RP CP incl)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄)
open AdmissibleField.In (atEm tenC cjC IndInf ResInf)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv)
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (locR)
open InfinitePlace (mk)
def complexParameterDual (X : ComplexParameter₄) : ComplexParameter₄ := X.map fun a => (-a.1, -a.2)
theorem complexParameterDual_add (X Y : ComplexParameter₄) : complexParameterDual (X + Y) = complexParameterDual X + complexParameterDual Y := Multiset.map_add ..
theorem complexParameterDual_sum {ι : Type} (S : Finset ι) (f : ι → ComplexParameter₄) : complexParameterDual (∑ i ∈ S, f i) = ∑ i ∈ S, complexParameterDual (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [complexParameterDual]
  | insert a S h ih => rw [Finset.sum_insert h, Finset.sum_insert h, complexParameterDual_add, ih]
theorem dual_add (X Y : RealParameter₃) : dualP (l := locR) (X + Y) = dualP (l := locR) X + dualP (l := locR) Y := Multiset.map_add ..
def realParameterDual (X : RealParameter₃) : RealParameter₃ := dualP (l := locR) X
theorem realParameterDual_add (X Y : RealParameter₃) : realParameterDual (X + Y) = realParameterDual X + realParameterDual Y := Multiset.map_add ..
theorem dual_sum {ι : Type} (S : Finset ι) (f : ι → RealParameter₃) : realParameterDual (∑ i ∈ S, f i) = ∑ i ∈ S, realParameterDual (f i) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S h ih => rw [Finset.sum_insert h, Finset.sum_insert h, realParameterDual_add, ih]
theorem dual_D (n : ℕ) (t x : ℝ) : dualP (l := locR) ((SymmetricPowerDeduction.RI.D n t).map fun c => (c, x)) =
    (SymmetricPowerDeduction.RI.D n (-t)).map fun c => (c, -x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dualP, ArchimedeanWeilGroup.ParameterAlgebra.D_zero, locR, SymmetricPowerDeduction.RI.dual]
  · simp [dualP, ArchimedeanWeilGroup.ParameterAlgebra.D_pos hn, locR, SymmetricPowerDeduction.RI.dual]
theorem dual_ind (X : ComplexParameter₄) : dualP (l := locR) (weilInductionComplexReal X) = weilInductionComplexReal (complexParameterDual X) := by
  induction X using Multiset.induction_on with
  | empty => rfl
  | cons a X ih =>
    have e : ∀ Y : ComplexParameter₄, ∀ b, b ::ₘ Y = {b} + Y := fun _ _ => rfl
    rw [e, ArchimedeanWeilGroup.ParameterAlgebra.ind_add, dual_add, ih, complexParameterDual_add, ArchimedeanWeilGroup.ParameterAlgebra.ind_add]
    congr 1
    have h1 : complexParameterDual {a} = {(-a.1, -a.2)} := by simp [complexParameterDual]
    rw [h1]
    refine (congrArg (dualP (l := locR)) (ArchimedeanWeilGroup.ParameterAlgebra.ind_single a)).trans ((dual_D _ _ _).trans ?_)
    rw [ArchimedeanWeilGroup.ParameterAlgebra.ind_single]
    simp only [Prod.snd_neg, Prod.fst_neg, Int.natAbs_neg, Complex.neg_im, Complex.neg_re]
    rfl
theorem LR_def (X : RealParameter₃) (s : ℂ) : LR X s = (X.map fun a => SymmetricPowerDeduction.RI.RealWeilLFactorInv a.1 (s + (a.2 : ℂ))).prod := rfl
theorem LR_add (X Y : RealParameter₃) (s : ℂ) : LR (X + Y) s = LR X s * LR Y s := by
  simp only [LR_def, Multiset.map_add, Multiset.prod_add]
theorem LR_zero (s : ℂ) : LR 0 s = 1 := by simp only [LR_def, Multiset.map_zero, Multiset.prod_zero]
theorem LR_sum {ι : Type} (S : Finset ι) (f : ι → RealParameter₃) (s : ℂ) : LR (∑ i ∈ S, f i) s = ∏ i ∈ S, LR (f i) s := by
  induction S using Finset.induction_on with
  | empty => simp [LR_zero]
  | insert a S h ih => rw [Finset.sum_insert h, Finset.prod_insert h, LR_add, ih]
theorem complexLFactor_add (X Y : ComplexParameter₄) (s : ℂ) : LC (X + Y) s = LC X s * LC Y s := by
  simp [LC, Multiset.map_add, Multiset.prod_add]
theorem complexLFactor_zero (s : ℂ) : LC 0 s = 1 := by simp [LC]
theorem complexLFactor_sum {ι : Type} (S : Finset ι) (f : ι → ComplexParameter₄) (s : ℂ) : LC (∑ i ∈ S, f i) s = ∏ i ∈ S, LC (f i) s := by
  induction S using Finset.induction_on with
  | empty => simp [complexLFactor_zero]
  | insert a S h ih => rw [Finset.sum_insert h, Finset.prod_insert h, complexLFactor_add, ih]
theorem complexLFactor_conjParameter (X : ComplexParameter₄) (s : ℂ) : LC (cjC X) s = LC X s := by
  simp [LC, cjC, Multiset.map_map, RankinSelbergTheory.iC]
theorem realLFactor_weilInductionComplexReal_singleton (a : ℤ × ℂ) (s : ℂ) : LR (weilInductionComplexReal {a}) s = LC {a} s := by
  obtain ⟨l, u⟩ := a
  rw [ArchimedeanWeilGroup.ParameterAlgebra.ind_single]
  rcases Nat.eq_zero_or_pos l.natAbs with h | h
  · have h0 : l = 0 := Int.natAbs_eq_zero.1 h
    subst h0
    simp only [Int.natAbs_zero, ArchimedeanWeilGroup.ParameterAlgebra.D_zero]
    simp only [LR, LC, ParameterLFactorInv, locR, RankinSelbergTheory.iC, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, SymmetricPowerDeduction.RI.RealWeilLFactorInv]
    rw [CompletedLFunctionTheory.RealGammaFactors.inv_gammaComplex_eq_mul_inv_gammaReal]
    simp only [Int.natAbs_zero, Nat.cast_zero, zero_div, add_zero, Bool.toNat_false, Bool.toNat_true, Nat.cast_one]
    have e : s + (u.re : ℂ) + u.im * I = s + u := by
      rw [add_assoc, Complex.re_add_im]
    rw [e]
  · simp only [ArchimedeanWeilGroup.ParameterAlgebra.D_pos h]
    simp only [LR, LC, ParameterLFactorInv, locR, RankinSelbergTheory.iC, Multiset.map_singleton, Multiset.prod_singleton, SymmetricPowerDeduction.RI.RealWeilLFactorInv]
    have e : s + (u.re : ℂ) + u.im * I = s + u := by
      rw [add_assoc, Complex.re_add_im]
    rw [e]
    rfl
theorem LR_ind (X : ComplexParameter₄) (s : ℂ) : LR (weilInductionComplexReal X) s = LC X s := by
  induction X using Multiset.induction_on with
  | empty => simp [LR_zero, complexLFactor_zero, ArchimedeanWeilGroup.ParameterAlgebra.ind_zero]
  | cons a X ih =>
    have e : ∀ Y : ComplexParameter₄, ∀ b, b ::ₘ Y = {b} + Y := fun _ _ => rfl
    rw [e, ArchimedeanWeilGroup.ParameterAlgebra.ind_add, LR_add, ih, realLFactor_weilInductionComplexReal_singleton, complexLFactor_add]
theorem tR_sum {ι : Type} (S : Finset ι) (f : ι → RealParameter₃) (c : RealParameter₃) :
    ArchimedeanWeilGroup.tensorRealParameter₂ (∑ i ∈ S, f i) c = ∑ i ∈ S, ArchimedeanWeilGroup.tensorRealParameter₂ (f i) c := by
  induction S using Finset.induction_on with
  | empty => simpa using ArchimedeanWeilGroup.ParameterAlgebra.tR_zero_l c
  | insert a S h ih => rw [Finset.sum_insert h, Finset.sum_insert h, ArchimedeanWeilGroup.ParameterAlgebra.tR_add_l, ih]
theorem complexTensor_sum_left {ι : Type} (S : Finset ι) (f : ι → ComplexParameter₄) (c : ComplexParameter₄) :
    tenC (∑ i ∈ S, f i) c = ∑ i ∈ S, tenC (f i) c := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]
    exact ArchimedeanWeilGroup.ParameterAlgebra.tenC_add_left _ _ _
section
variable {k : Fld} [NumberField k]
theorem at_dual (φ : TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) : atEm (dualF φ) t = complexParameterDual (atEm φ t) := by
  simp only [atEm]
  split
  · exact AutomorphicRepresentationsGL.GaloisRepresentationBasics.res_dual _
  · split
    · rfl
    · simp [cjC, complexParameterDual, dualF, Multiset.map_map]
theorem LW_eq_LR_plR (φ : TotallyRealAndCMFunctoriality.Fam k) (w : InfinitePlace k) (s : ℂ) : InfinitePlaceLFactor φ w s = LR (ArchimedeanWeilGroup.IndInfty.plR φ w) s := by
  unfold InfinitePlaceLFactor ArchimedeanWeilGroup.IndInfty.plR
  split
  · rfl
  · rw [LR_ind]
theorem complexLFactor_atEmbedding (φ : TotallyRealAndCMFunctoriality.Fam k) (u : k →+* ℂ) (hu : ¬ (mk u).IsReal) (s : ℂ) : LC (atEm φ u) s = InfinitePlaceLFactor φ (mk u) s := by
  unfold InfinitePlaceLFactor
  rw [dif_neg hu]
  by_cases e : u = (mk u).embedding
  · rw [ArchimedeanWeilGroup.IndInfty.atEm_pos φ u hu e]
  · rw [ArchimedeanWeilGroup.IndInfty.atEm_neg φ u hu e, complexLFactor_conjParameter]
end
end CompletedLFunctionTheory.InducedParameterOperations
end
end
section
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.InducedParameterOperations
open AutomorphicRepresentationsGL (restrictRealParameterToComplex weilInductionComplexReal RP CP incl)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄)
open AdmissibleField.In (atEm tenC cjC IndInf ResInf)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv)
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (locR)
open InfinitePlace (mk)
open ArchimedeanWeilGroup.ArchGammaFactorRegrouping (restrictedComplexEmbedding emb_re topE mk_top reidx)
section
variable {f k : Fld} [NumberField f] [NumberField k] (h : f ≤ k)
include h
theorem ind_dual {φ' : TotallyRealAndCMFunctoriality.Fam k} {φ : TotallyRealAndCMFunctoriality.Fam f} (hI : IndInf h φ' φ) : IndInf h (dualF φ') (dualF φ) := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · refine (congrArg realParameterDual (hI.1 v)).trans ?_
    rw [realParameterDual_add, dual_sum, dual_sum]
    congr 1
    exact Finset.sum_congr rfl fun w _ => dual_ind _
  · refine (congrArg complexParameterDual (hI.2 v)).trans ?_
    rw [complexParameterDual_sum]
    exact Finset.sum_congr rfl fun u _ => (at_dual φ' u).symm
theorem re_co {ψ : TotallyRealAndCMFunctoriality.Fam f} {ψ' : TotallyRealAndCMFunctoriality.Fam k} (hR : ResInf h ψ ψ') {v : RP f} {w : CP k} (e : w.1.comap (incl h) = v.1) :
    ψ'.co w = restrictRealParameterToComplex (ψ.re v) := by
  rw [hR.2 w, ← CompletedLFunctionTheory.RealGammaFactors.at_re]
  exact congrArg (atEm ψ) (emb_re h e)
theorem not_real {v : CP f} {u : k →+* ℂ} (e : u.comp (incl h) = v.1.embedding) : ¬ (mk u).IsReal := by
  refine ArchimedeanWeilGroup.IndInfty.not_real_of_comp (incl h) u ?_
  rw [e, InfinitePlace.mk_embedding]
  exact InfinitePlace.not_isReal_iff_isComplex.2 v.2
theorem inducedInfinite_tensorFamily {φ' ψ' : TotallyRealAndCMFunctoriality.Fam k} {φ ψ : TotallyRealAndCMFunctoriality.Fam f} (hI : IndInf h φ' φ) (hR : ResInf h ψ ψ') :
    IndInf h (tenF φ' ψ') (tenF φ ψ) := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · refine (congrArg (fun X => ArchimedeanWeilGroup.tensorRealParameter₂ X (ψ.re v)) (hI.1 v)).trans ?_
    refine (ArchimedeanWeilGroup.ParameterAlgebra.tR_add_l _ _ _).trans ?_
    rw [tR_sum, tR_sum]
    congr 1
    · refine Finset.sum_congr rfl fun w m => ?_
      have e := (Finset.mem_filter.1 m).2
      show _ = ArchimedeanWeilGroup.tensorRealParameter₂ (φ'.re w) (ψ'.re w)
      rw [hR.1 v w e]
    · refine Finset.sum_congr rfl fun w m => ?_
      have e := (Finset.mem_filter.1 m).2
      refine (ArchimedeanWeilGroup.ParameterAlgebra.tensor_weilInduction _ _).trans ?_
      show _ = weilInductionComplexReal (tenC (φ'.co w) (ψ'.co w))
      rw [re_co h hR e]
      rfl
  · refine (congrArg (fun X => tenC X (ψ.co v)) (hI.2 v)).trans ?_
    rw [complexTensor_sum_left]
    refine Finset.sum_congr rfl fun u m => ?_
    have e := (Finset.mem_filter.1 m).2
    rw [CompletedLFunctionTheory.RealGammaFactors.atEm_tenF, ArchimedeanWeilGroup.ArchRestrictionDictionary.atEm_res ArchimedeanWeilGroup.wAll.w5 h hR (not_real h e), e, CompletedLFunctionTheory.RealGammaFactors.at_co]
theorem LW_real_eq_prod_of_indInf {φ' : TotallyRealAndCMFunctoriality.Fam k} {φ : TotallyRealAndCMFunctoriality.Fam f} (hI : IndInf h φ' φ) (v : RP f) (s : ℂ) :
    InfinitePlaceLFactor φ v.1 s = ∏ w with w.comap (incl h) = v.1, InfinitePlaceLFactor φ' w s := by
  have e1 : InfinitePlaceLFactor φ v.1 s = LR (φ.re v) s := by
    unfold InfinitePlaceLFactor
    rw [dif_pos v.2]
  rw [e1, hI.1 v, ArchimedeanWeilGroup.IndInfty.sum_real_add_sum_weilInduction_eq, LR_sum]
  exact Finset.prod_congr rfl fun w _ => (LW_eq_LR_plR φ' w s).symm
theorem LW_complex_eq_prod_of_indInf {φ' : TotallyRealAndCMFunctoriality.Fam k} {φ : TotallyRealAndCMFunctoriality.Fam f} (hI : IndInf h φ' φ) (v : CP f) (s : ℂ) :
    InfinitePlaceLFactor φ v.1 s = ∏ w with w.comap (incl h) = v.1, InfinitePlaceLFactor φ' w s := by
  have e1 : InfinitePlaceLFactor φ v.1 s = LC (φ.co v) s := by
    unfold InfinitePlaceLFactor
    rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 v.2)]
  rw [e1, hI.2 v, complexLFactor_sum]
  have e2 : ∏ u : k →+* ℂ with u.comp (incl h) = v.1.embedding, LC (atEm φ' u) s =
      ∏ u : k →+* ℂ with u.comp (incl h) = v.1.embedding, InfinitePlaceLFactor φ' (mk u) s :=
    Finset.prod_congr rfl fun u m => complexLFactor_atEmbedding φ' u (not_real h (Finset.mem_filter.1 m).2) s
  rw [e2, ← reidx h v fun u => InfinitePlaceLFactor φ' (mk u) s]
  refine Finset.prod_bij (fun w _ => w.1) (fun w m => ?_) (fun a _ b _ e => Subtype.ext e) (fun w m => ?_) fun w _ => ?_
  · simpa using (Finset.mem_filter.1 m).2
  · have e := (Finset.mem_filter.1 m).2
    have c : w.IsComplex := by
      rw [← InfinitePlace.not_isReal_iff_isComplex]
      intro r
      have := r.comap (incl h)
      rw [e] at this
      exact (InfinitePlace.not_isReal_iff_isComplex.2 v.2) this
    exact ⟨⟨w, c⟩, by simpa using e, rfl⟩
  · rw [mk_top]
theorem isTemperedAtEmbedding_of_induced {φ' : TotallyRealAndCMFunctoriality.Fam k} {φ : TotallyRealAndCMFunctoriality.Fam f} (hI : IndInf h φ' φ) (H : ∀ t, IsTemperedAtEmbedding φ' t) (t) : IsTemperedAtEmbedding φ t := by
  obtain ⟨H1, H2⟩ := (CompletedLFunctionTheory.RealGammaFactors.at_all (fun x => x = 0) φ').1 H
  refine (CompletedLFunctionTheory.RealGammaFactors.at_all (fun x => x = 0) φ).2 ⟨fun v a ha => ?_, fun v a ha => ?_⟩ t
  · rw [hI.1 v] at ha
    rcases Multiset.mem_add.1 ha with ha | ha
    · obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 ha
      exact H1 w a hw
    · obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 ha
      obtain ⟨p, hp, hq⟩ := Multiset.mem_bind.1 hw
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hq
      exact H2 w p hp
  · rw [hI.2 v] at ha
    obtain ⟨u, -, hu⟩ := Multiset.mem_sum.1 ha
    exact H u a hu
theorem isTemperedAtEmbedding_of_restriction {ψ : TotallyRealAndCMFunctoriality.Fam f} {ψ' : TotallyRealAndCMFunctoriality.Fam k} (hR : ResInf h ψ ψ') (H : ∀ t, IsTemperedAtEmbedding ψ t) (t) : IsTemperedAtEmbedding ψ' t := by
  obtain ⟨H1, -⟩ := (CompletedLFunctionTheory.RealGammaFactors.at_all (fun x => x = 0) ψ).1 H
  refine (CompletedLFunctionTheory.RealGammaFactors.at_all (fun x => x = 0) ψ').2 ⟨fun w a ha => ?_, fun w a ha => ?_⟩ t
  · rw [hR.1 ⟨w.1.comap (incl h), w.2.comap _⟩ w rfl] at ha
    exact H1 _ a ha
  · rw [hR.2 w] at ha
    exact H _ a ha
end
section
variable {k : Fld} [NumberField k]
theorem isTemperedAtEmbedding_of_symmetricPower {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (H : ∀ t, IsTemperedAtEmbedding φ t) {j : ℕ} (hS : AutomorphicRepComparison.IsSymmetricPowerFamily j φ ψ) (t) : IsTemperedAtEmbedding ψ t := by
  obtain ⟨H1, H2⟩ := (CompletedLFunctionTheory.RealGammaFactors.at_all (fun x => x = 0) φ).1 H
  refine (CompletedLFunctionTheory.RealGammaFactors.at_all (fun x => x = 0) ψ).2 ⟨fun w a ha => ?_, fun w a ha => ?_⟩ t
  · rcases hS.2.1 w with ⟨e, e', y, y', x, x', h1, h2⟩ | ⟨m, y, x, h1, h2⟩
    · have a1 : x = 0 := H1 w (.inl (e, y), x) (by rw [h1]; simp)
      have a2 : x' = 0 := H1 w (.inl (e', y'), x') (by rw [h1]; simp)
      rw [h2] at ha
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
      simp [a1, a2]
    · have a1 : x = 0 := H1 w (.inr (m, y), x) (by rw [h1]; simp)
      rw [h2] at ha
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
      simp [a1]
  · obtain ⟨p, q, h1, h2⟩ := hS.2.2 w
    have a1 : p.2.re = 0 := H2 w p (by rw [h1]; simp)
    have a2 : q.2.re = 0 := H2 w q (by rw [h1]; simp)
    rw [h2] at ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    simp [a1, a2]
theorem isTemperedAtEmbedding_tensorFamily {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (H : ∀ t, IsTemperedAtEmbedding φ t) (H' : ∀ t, IsTemperedAtEmbedding ψ t) (t) : IsTemperedAtEmbedding (tenF φ ψ) t := by
  intro p hp
  rw [CompletedLFunctionTheory.RealGammaFactors.atEm_tenF] at hp
  obtain ⟨a, ha, c, hc, e⟩ := CompletedLFunctionTheory.RealGammaFactors.exists_re_eq_add_of_mem_complexTensor hp
  rw [e, H t a ha, H' t c hc, add_zero]
end
end CompletedLFunctionTheory.InducedParameterOperations
namespace CompletedLFunctionTheory
theorem fI2 : InducedParameterCompatibility := by
  refine ⟨?_, ?_⟩
  · intro f k _ _ h
    refine ⟨fun φ' φ hI => ⟨InducedParameterOperations.ind_dual h hI, fun ψ ψ' hR => InducedParameterOperations.inducedInfinite_tensorFamily h hI hR, fun v s => ?_, InducedParameterOperations.isTemperedAtEmbedding_of_induced h hI⟩,
      fun ψ ψ' hR => InducedParameterOperations.isTemperedAtEmbedding_of_restriction h hR⟩
    by_cases r : v.IsReal
    · exact InducedParameterOperations.LW_real_eq_prod_of_indInf h hI ⟨v, r⟩ s
    · exact InducedParameterOperations.LW_complex_eq_prod_of_indInf h hI ⟨v, InfinitePlace.not_isReal_iff_isComplex.1 r⟩ s
  · intro k _ φ ψ H
    exact ⟨fun j hS => InducedParameterOperations.isTemperedAtEmbedding_of_symmetricPower H hS, InducedParameterOperations.isTemperedAtEmbedding_tensorFamily H, fun χ hχ t => CompletedLFunctionTheory.RealGammaFactors.isTemperedAtEmbedding_of_exponents_eq_zero χ hχ.2.1 hχ.2.2 t⟩
end CompletedLFunctionTheory
end
end
