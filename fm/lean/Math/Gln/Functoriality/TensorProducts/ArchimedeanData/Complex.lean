import Gln.Functoriality.TensorProducts.Statements.TowersPairFamilies
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.Analysis.VerticalStrips.GammaBounds
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.ApproximateIdentity
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Z
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
namespace ComplexLocalData
def fk (k : ℤ) (w : ℂ) (t : ℂ) : ℂ := RankinSelbergTheory.iC k (t + w)
theorem differentiable_complexFactor (k : ℤ) (w : ℂ) : Differentiable ℂ (fk k w) :=
  (ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates.differentiable_inverseComplexGammaFactor k).comp (differentiable_id.add_const w)
theorem analyticOrderAt_fk_ne_top (k : ℤ) (w s : ℂ) : analyticOrderAt (fk k w) s ≠ ⊤ := by
  intro h
  rw [AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s (fun z => (differentiable_complexFactor k w).analyticAt z)] at h
  have := congr_fun h (1 - w)
  simp only [fk, sub_add_cancel, Pi.zero_apply] at this
  exact ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates.inverseComplexGammaFactor_ne_zero (l := k) (s := 1) (by simp) this
theorem coe_toNat_analyticOrderAt_fk (k : ℤ) (w s : ℂ) : ((analyticOrderAt (fk k w) s).toNat : ℕ∞) = analyticOrderAt (fk k w) s :=
  ENat.natCast_toNat (analyticOrderAt_fk_ne_top k w s)
theorem iC_ne_zero_of_im_ne_zero (k : ℤ) (s : ℂ) (h : s.im ≠ 0) : RankinSelbergTheory.iC k s ≠ 0 := by
  unfold RankinSelbergTheory.iC; refine inv_ne_zero ?_
  rw [Complex.Gammaℂ_def]
  have h0 : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl h0))) (Complex.Gamma_ne_zero fun m hm => h ?_)
  have := congr_arg Complex.im hm
  simpa using this
theorem iC_neg_eq (k : ℤ) : RankinSelbergTheory.iC (-k) = RankinSelbergTheory.iC k := by
  funext t; simp [RankinSelbergTheory.iC]
theorem ord_prod {ι : Type} (S : Finset ι) (F : ι → ℂ → ℂ) (hF : ∀ i, Differentiable ℂ (F i)) (s : ℂ) :
    analyticOrderAt (fun t => ∏ i ∈ S, F i t) s = ∑ i ∈ S, analyticOrderAt (F i) s := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact analyticOrderAt_eq_zero.2 (Or.inr one_ne_zero)
  | insert a S ha ih =>
    have hP : Differentiable ℂ (fun t => ∏ i ∈ S, F i t) := Differentiable.fun_finsetProd fun i _ => hF i
    simp_rw [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [show (fun t => F a t * ∏ i ∈ S, F i t) = F a * fun t => ∏ i ∈ S, F i t from rfl,
      analyticOrderAt_mul ((hF a).analyticAt s) (hP.analyticAt s), ih]
section
variable (C : CF ℂ) (e : ℤ ≃+ C.I) (hch : ∀ i u x, C.ch (e i) u x = chC i u x) (hg : ∀ i s, C.gam (e i) s = BaseChangeAndInduction.gC i 0 s)
include hch in
theorem character_eq_complexCharacter (i : C.I) (u x : ℂ) : C.ch i u x = chC (e.symm i) u x := by
  rw [← hch, e.apply_symm_apply]
def LC : LF C where
  ng i := e (-(e.symm i))
  iL i s := RankinSelbergTheory.iC (e.symm i) s
  ng_involutive i := by simp
  inv i u := by
    funext x
    rw [character_eq_complexCharacter C e hch, character_eq_complexCharacter C e hch, AddEquiv.symm_apply_apply]
    simp only [AutomorphicRepresentationsGL.chC, _root_.zpow_neg, mul_neg, Complex.cpow_neg, mul_inv]
  ent i := ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates.differentiable_inverseComplexGammaFactor _
  nz i s h := ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates.inverseComplexGammaFactor_ne_zero h
  nzi i s h := iC_ne_zero_of_im_ne_zero _ s h
  gr i R := by
    obtain ⟨B, -, hB⟩ := (UnitaryWhittaker.GammaStripBound.gd_iC_one_sub (e.symm i)).up (-R) R
    exact ⟨B, fun s hs => (hB s (by linarith [(abs_le.1 hs).1]) (abs_le.1 hs).2).1⟩
  gam i j := by
    refine ⟨Complex.I ^ (e.symm (i + j)).natAbs, pow_ne_zero _ Complex.I_ne_zero, fun s h0 h1 => ?_⟩
    have hk : e.symm (e (-(e.symm i)) + e (-(e.symm j))) = -(e.symm (i + j)) := by
      rw [← map_add, AddEquiv.symm_apply_apply, map_add]; ring
    have h1' : 0 < (1 - s).re := by simp; linarith
    rw [hk, iC_neg_eq, show i + j = e (e.symm (i + j)) from (e.apply_symm_apply _).symm, hg, AddEquiv.symm_apply_apply]
    simp only [BaseChangeAndInduction.gC, add_zero, sub_zero]
    rw [div_mul_cancel₀ _ (ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates.inverseComplexGammaFactor_ne_zero h1')]
@[reducible] def ComplexCharacterBlockSystem : BlockSystem (LC C e hch hg) where
  β := ℤ × ℂ
  lay X := [(e X.1, X.2)]
  cen X := X.2.re
  du X := (-X.1, -X.2)
  po X Y s := (analyticOrderAt (fk (X.1 + Y.1) (X.2 + Y.2)) s).toNat
  len X := Or.inl rfl
  layers_dual X := by simp [LF.du, LC]
  centre_dual_eq_neg X := by simp
  dualDual₂ X := by simp
  p1 X Y s h := by
    have h' : analyticOrderAt (fk (X.1 + Y.1) (X.2 + Y.2)) s ≠ 0 := fun h2 => h (by rw [h2]; rfl)
    have z := apply_eq_zero_of_analyticOrderAt_ne_zero h'
    by_contra hc
    refine ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates.inverseComplexGammaFactor_ne_zero ?_ z
    simp only [Complex.add_re]; linarith
  p2 X Y s := by
    have ea : (LC C e hch hg).aa [(e X.1, X.2)] [(e Y.1, Y.2)] = fk (X.1 + Y.1) (X.2 + Y.2) := by
      funext t; simp [LF.aa, LC, fk, add_assoc]
    have eb : (LC C e hch hg).bb [(e X.1, X.2)] [(e Y.1, Y.2)] = fk (-X.1 + -Y.1) (-X.2 + -Y.2) ∘ fun t => 1 - t := by
      funext t; simp [LF.bb, LF.aa, LF.du, LC, fk]; ring_nf
    rw [ea, eb, coe_toNat_analyticOrderAt_fk, coe_toNat_analyticOrderAt_fk, analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by
      rw [deriv_const_sub, deriv_id'']; norm_num), add_comm]
end
end ComplexLocalData
open ComplexLocalData
open CyclicBaseChange.C in
theorem complexLocalData_holds : ComplexBlockData := by
  obtain ⟨C, e, hch, hg⟩ := ArchimedeanWhittakerTheory.GodementSections.exC.2
  refine ⟨C, e, LC C e hch hg, ComplexCharacterBlockSystem C e hch hg, fun i u => funext (hch i u), fun {m} l z => List.ofFn fun i => (l i, z i),
    fun m l z => ⟨?_, fun ha hb => ⟨?_, ?_⟩, fun m' l' z' s => ?_⟩⟩
  · show (List.ofFn fun i => (l i, z i)).flatMap (fun X : ℤ × ℂ => [(e X.1, X.2)]) = _
    rw [show (fun X : ℤ × ℂ => [(e X.1, X.2)]) = pure ∘ (fun X : ℤ × ℂ => (e X.1, X.2)) from rfl,
      List.flatMap_pure_eq_map, List.map_ofFn]; rfl
  · exact List.pairwise_ofFn.2 fun i j hij => ha hij.le
  · intro X hX
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hX
    exact hb i
  · rw [show iLC (prC l z) (prC l' z') = fun s => ∏ i, ∏ j, fk (l i + l' j) (z i + z' j) s from
      funext fun s => ArchimedeanLFactorLemmas.invLComplex_prC_eq_prod l z l' z' s]
    rw [ord_prod _ _ (fun i => Differentiable.fun_finsetProd fun j _ => differentiable_complexFactor _ _)]
    simp only [BlockSystem.tot, List.map_ofFn, List.sum_ofFn, Function.comp_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ord_prod _ _ (fun j => differentiable_complexFactor _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (coe_toNat_analyticOrderAt_fk _ _ _).symm
end FontaineMazurTheory.Z
