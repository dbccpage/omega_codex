import Gln.Functoriality.TensorProducts.ArchimedeanData.RealBlocks
open Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.RealLocalData
open AutomorphicRepresentationsGL ArchimedeanWhittakerTheory.GodementSections SymmetricPowerDeduction
open TotallyRealFunctoriality.Rx (G tn Ex)
open UnitaryWhittaker.GammaStripBound (sc HasDisjointPairBlocksAt)

section
variable {C : CF ℝ} (E : ℕ ≃+ C.I) (hch : ∀ i u x, C.ch (E i) u x = chR i u x) (hg : ∀ i s, C.gam (E i) s = BaseChangeAndInduction.gR i 0 s)

def lay (X : RealBlock₂) : List (PP C) := X.blockCharacterList.map fun p => (E p.1, p.2)
def po (X Y : RealBlock₂) (s : ℂ) : ℕ := (analyticOrderAt (CyclicBaseChange.C.iLR {X.par} {Y.par}) s).toNat

theorem lProduct_real_eq (M M' : Multiset (ℕ × ℂ)) (s : ℂ) :
    (LFr E hch hg).aa (M.map fun p => (E p.1, p.2)) (M'.map fun p => (E p.1, p.2)) s = F1 M M' s := by
  simp only [LF.aa, LFr, Multiset.map_map, Function.comp_def, ← map_add, AddEquiv.symm_apply_apply, add_assoc, F1]

theorem dualLProduct_real_eq (M M' : Multiset (ℕ × ℂ)) (s : ℂ) :
    (LFr E hch hg).bb (M.map fun p => (E p.1, p.2)) (M'.map fun p => (E p.1, p.2)) s = F2 M M' s := by
  simp only [LF.bb, LF.aa, LF.du, LFr, id, Multiset.map_map, Function.comp_def, ← map_add, AddEquiv.symm_apply_apply, F2]
  congr 1
  refine Multiset.map_congr rfl fun p _ => ?_
  congr 1
  refine Multiset.map_congr rfl fun q _ => ?_
  congr 1
  ring

theorem gammaFactor_eq_blockLFactor_ratio (X Y : RealBlock₂) : BaseChangeAndInduction.MeromorphicEq (fun s => F1 X.blockCharacterList Y.blockCharacterList s / F2 X.blockCharacterList Y.blockCharacterList s) fun s =>
    ((((RI.realWeilTensorDecomposition X.par.1 Y.par.1).map fun c => (c, X.par.2 + Y.par.2)).map CompletedLFunctionTheory.GammaProductConstants.realRootNumber).prod / K1 X.blockCharacterList Y.blockCharacterList) *
      (CyclicBaseChange.C.iLR {X.par} {Y.par} s / CyclicBaseChange.C.iLR {X.du.par} {Y.du.par} (1 - s)) := by
  have h3 : ∀ᶠ s in codiscrete ℂ, G (tn (Ex X.par X.sg) (Ex Y.par Y.sg)) 0 s =
      CompletedLFunctionTheory.GammaProductConstants.multisetGammaFactor₂ ((RI.realWeilTensorDecomposition X.par.1 Y.par.1).map fun c => (c, X.par.2 + Y.par.2)) s := CompletedLFunctionTheory.GammaProductConstants.gammaProduct_tensor_irreducible _ _ _ _
  filter_upwards [h3] with s hs
  have e1 := rat (X.blockCharacterList : Multiset (ℕ × ℂ)) (Y.blockCharacterList : Multiset (ℕ × ℂ)) s
  rw [G_ex, hs, loc, ← RealBlock₂.realBlock_parameter_dual, ← RealBlock₂.realBlock_parameter_dual] at e1
  rw [← mul_div_cancel_right₀ (F1 _ _ s / F2 _ _ s) (K1_ne (X.blockCharacterList : Multiset (ℕ × ℂ)) (Y.blockCharacterList : Multiset (ℕ × ℂ))), e1]
  ring

theorem p2 (X Y : RealBlock₂) (s : ℂ) : ((po X.du Y.du (1 - s) : ℕ) : ℕ∞) + analyticOrderAt ((LFr E hch hg).aa (lay E X : Multiset (PP C)) (lay E Y : Multiset (PP C))) s =
    (po X Y s : ℕ∞) + analyticOrderAt ((LFr E hch hg).bb (lay E X : Multiset (PP C)) (lay E Y : Multiset (PP C))) s := by
  have hA : (LFr E hch hg).aa (lay E X : Multiset (PP C)) (lay E Y : Multiset (PP C)) = F1 X.blockCharacterList Y.blockCharacterList := funext fun s => by
    rw [lay, lay, ← Multiset.map_coe, ← Multiset.map_coe, lProduct_real_eq]
  have hB : (LFr E hch hg).bb (lay E X : Multiset (PP C)) (lay E Y : Multiset (PP C)) = F2 X.blockCharacterList Y.blockCharacterList := funext fun s => by
    rw [lay, lay, ← Multiset.map_coe, ← Multiset.map_coe, dualLProduct_real_eq]
  have tP : ((po X Y s : ℕ) : ℕ∞) = analyticOrderAt (CyclicBaseChange.C.iLR {X.par} {Y.par}) s := ENat.natCast_toNat ((analyticNonzero_invRealL _ _).2 s)
  have tQ : ((po X.du Y.du (1 - s) : ℕ) : ℕ∞) = analyticOrderAt (fun s => CyclicBaseChange.C.iLR {X.du.par} {Y.du.par} (1 - s)) s := by
    rw [po, ENat.natCast_toNat ((analyticNonzero_invRealL _ _).2 _), ord_refl]
  rw [hA, hB, tP, tQ]
  refine ord_eq (analyticNonzero_realProduct _ _) (analyticNonzero_dualRealProduct _ _) (analyticNonzero_invRealL _ _) (analyticNonzero_invRealL _ _).refl (div_ne_zero (prod_ne _ _ fun a _ => ?_) (K1_ne _ _)) (gammaFactor_eq_blockLFactor_ratio X Y) s
  obtain ⟨c | c, x⟩ := a <;> simp [CompletedLFunctionTheory.GammaProductConstants.realRootNumber]

theorem p1 (X Y : RealBlock₂) (s : ℂ) (h : po X Y s ≠ 0) : s.re + X.cen + Y.cen ≤ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [po, ((CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_differentiable _ _).analyticAt s).analyticOrderAt_eq_zero.2 (invRealL_singleton_ne_zero _ _ s (by rw [RealBlock₂.par_cen, RealBlock₂.par_cen]; linarith))]
  rfl

def BSr : BlockSystem (LFr E hch hg) where
  β := RealBlock₂
  lay := lay E
  cen := RealBlock₂.cen
  du := RealBlock₂.du
  po := po
  len X := by cases X <;> simp [lay, RealBlock₂.blockCharacterList]
  layers_dual X := by
    cases X with
    | ch a u => simp [lay, RealBlock₂.blockCharacterList, RealBlock₂.du, LF.du, LFr]
    | bk k t b c h =>
      simp only [lay, RealBlock₂.blockCharacterList, RealBlock₂.du, LF.du, LFr, id, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append]
      congr 2 <;> ring_nf
  centre_dual_eq_neg := RealBlock₂.centre_dual_eq_neg
  dualDual₂ := RealBlock₂.dual_dual₄
  p1 := p1
  p2 := p2 E hch hg
end
end FontaineMazurTheory.Z.RealLocalData
