import Gln.Functoriality.TensorProducts.ArchimedeanData.RealCharacterFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.SumsOfFamilies
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.EulerProductNonvanishing
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.StandardCharacterFactors
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.GammaProductConstants
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Gluing
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RealGammaFactors
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.HeckeProductFormula
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.LocalShape
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.GaloisConjugate
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
open Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.RealLocalData
open AutomorphicRepresentationsGL ArchimedeanWhittakerTheory.GodementSections SymmetricPowerDeduction
open TotallyRealFunctoriality.Rx (G tn Ex)

inductive RealBlock₂ where
  | ch (a : ℕ) (u : ℂ)
  | bk (k : ℕ+) (t b : ℕ) (c : ℂ) (h : (t + b + (k : ℕ) + 1) % 2 = 0)

namespace RealBlock₂
def blockCharacterList : RealBlock₂ → List (ℕ × ℂ)
  | ch a u => [(a, u)]
  | bk k t b c _ => [(t, c - ((k : ℕ) : ℂ) / 2), (b, c + ((k : ℕ) : ℂ) / 2)]
def cen : RealBlock₂ → ℝ
  | ch _ u => u.re
  | bk _ _ _ c _ => c.re
def du : RealBlock₂ → RealBlock₂
  | ch a u => ch a (-u)
  | bk k t b c h => bk k b t (-c) (by omega)
def par : RealBlock₂ → RI × ℝ
  | ch a u => (.inl (decide (Odd a), u.im), u.re)
  | bk k _ _ c _ => (.inr (k, c.im), c.re)
def sg : RealBlock₂ → ℕ
  | ch _ _ => 0
  | bk _ t _ _ _ => t
theorem dual_dual₄ (X : RealBlock₂) : X.du.du = X := by cases X <;> simp [du]
theorem centre_dual_eq_neg (X : RealBlock₂) : X.du.cen = -X.cen := by cases X <;> simp [du, cen]
theorem realBlock_parameter_dual (X : RealBlock₂) : X.du.par = (RI.dual X.par.1, -X.par.2) := by
  cases X <;> simp [du, par, RI.dual]
theorem par_cen (X : RealBlock₂) : X.par.2 = X.cen := by cases X <;> rfl
end RealBlock₂

def nm (p : ℕ × ℂ) : ℕ × ℂ := (p.1 % 2, p.2)

theorem odd_par (a : ℕ) : (decide (Odd a)).toNat % 2 = a % 2 := by
  rcases Nat.even_or_odd a with h | h
  · simp [Nat.not_odd_iff_even.2 h, Nat.even_iff.1 h]
  · simp [h, Nat.odd_iff.1 h]

theorem map_normalise_blockCharacterList (X : RealBlock₂) : (X.blockCharacterList : Multiset (ℕ × ℂ)).map nm = (Ex X.par X.sg).map nm := by
  cases X with
  | ch a u =>
    show ({(a % 2, u)} : Multiset (ℕ × ℂ)) = {((decide (Odd a)).toNat % 2, (u.re : ℂ) + u.im * I)}
    rw [odd_par, Complex.re_add_im]
  | bk k t b c h =>
    show ((t % 2, c - ((k : ℕ) : ℂ) / 2) ::ₘ {(b % 2, c + ((k : ℕ) : ℂ) / 2)} : Multiset (ℕ × ℂ)) =
      (((k : ℕ) + 1 + t) % 2, (c.re : ℂ) + c.im * I + ((k : ℕ) : ℂ) / 2) ::ₘ {(t % 2, (c.re : ℂ) + c.im * I - ((k : ℕ) : ℂ) / 2)}
    rw [Complex.re_add_im, show ((k : ℕ) + 1 + t) % 2 = b % 2 by omega]
    exact Multiset.cons_swap _ _ _

theorem gammaProduct_tensor (P P' : Multiset (ℕ × ℂ)) (q : ℕ) (s : ℂ) :
    G (tn P P') q s = (P.map fun p => (P'.map fun r => BaseChangeAndInduction.gR (p.1 + r.1 + q) (p.2 + r.2) s).prod).prod := by
  simp only [G, tn, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Function.comp_def]

theorem gammaProduct_tensor_normalise (P P' : Multiset (ℕ × ℂ)) (s : ℂ) : G (tn P P') 0 s = G (tn (P.map nm) (P'.map nm)) 0 s := by
  rw [gammaProduct_tensor, gammaProduct_tensor]
  simp only [Multiset.map_map, Function.comp_def, nm]
  exact congrArg _ (Multiset.map_congr rfl fun p _ => congrArg _ (Multiset.map_congr rfl fun r _ => CompletedLFunctionTheory.GammaProductConstants.realGammaFactor_eq_of_mod_two_eq (by omega) _ _))

theorem G_ex (X Y : RealBlock₂) (s : ℂ) : G (tn X.blockCharacterList Y.blockCharacterList) 0 s = G (tn (Ex X.par X.sg) (Ex Y.par Y.sg)) 0 s := by
  rw [gammaProduct_tensor_normalise, map_normalise_blockCharacterList, map_normalise_blockCharacterList, ← gammaProduct_tensor_normalise]

def F1 (M M' : Multiset (ℕ × ℂ)) (s : ℂ) : ℂ := (M.map fun p => (M'.map fun q => RankinSelbergTheory.iR (p.1 + q.1) (s + (p.2 + q.2))).prod).prod
def F2 (M M' : Multiset (ℕ × ℂ)) (s : ℂ) : ℂ := (M.map fun p => (M'.map fun q => RankinSelbergTheory.iR (p.1 + q.1) (1 - s - (p.2 + q.2))).prod).prod
def K1 (M M' : Multiset (ℕ × ℂ)) : ℂ := (M.map fun p => (M'.map fun q => I ^ ((p.1 + q.1) % 2)).prod).prod

theorem prod_ne {α : Type} (M : Multiset α) (f : α → ℂ) (h : ∀ a ∈ M, f a ≠ 0) : (M.map f).prod ≠ 0 :=
  Multiset.prod_ne_zero fun hm => by
    obtain ⟨a, ha, e⟩ := Multiset.mem_map.1 hm
    exact h a ha e

theorem K1_ne (M M' : Multiset (ℕ × ℂ)) : K1 M M' ≠ 0 :=
  prod_ne _ _ fun p _ => prod_ne _ _ fun q _ => pow_ne_zero _ I_ne_zero

theorem rat (M M' : Multiset (ℕ × ℂ)) (s : ℂ) : F1 M M' s / F2 M M' s * K1 M M' = G (tn M M') 0 s := by
  rw [gammaProduct_tensor, F1, F2, K1, ← Multiset.prod_map_div, ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun p _ => ?_)
  rw [← Multiset.prod_map_div, ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun q _ => ?_)
  simp only [BaseChangeAndInduction.gR, add_zero]
  ring

theorem analyticNonzero_invRealFactor_shift (n : ℕ) (w : ℂ) : Gd fun s => RankinSelbergTheory.iR n (s + w) :=
  analyticNonzero_of_ne_zero ((UnitaryWhittaker.GammaStripBound.gd_iR_one_sub n).dA.comp (f := fun s : ℂ => s + w) (by fun_prop)) (y := 1 - w)
    (by rw [sub_add_cancel]; exact (UnitaryWhittaker.GammaStripBound.gd_iR_one_sub _).nA 1 (by norm_num))

theorem gd_iR_one_sub₂ (n : ℕ) (w : ℂ) : Gd fun s => RankinSelbergTheory.iR n (1 - s - w) :=
  analyticNonzero_of_ne_zero ((UnitaryWhittaker.GammaStripBound.gd_iR_one_sub n).dA.comp (f := fun s : ℂ => 1 - s - w) (by fun_prop)) (y := -w)
    (by rw [show 1 - -w - w = (1 : ℂ) by ring]; exact (UnitaryWhittaker.GammaStripBound.gd_iR_one_sub _).nA 1 (by norm_num))

theorem analyticNonzero_realProduct (M M' : Multiset (ℕ × ℂ)) : Gd (F1 M M') := by
  unfold F1
  exact Gd.mprod M _ fun p _ => Gd.mprod M' _ fun q _ => analyticNonzero_invRealFactor_shift _ _

theorem analyticNonzero_dualRealProduct (M M' : Multiset (ℕ × ℂ)) : Gd (F2 M M') := by
  unfold F2
  exact Gd.mprod M _ fun p _ => Gd.mprod M' _ fun q _ => gd_iR_one_sub₂ _ _

theorem analyticNonzero_invRealL (a b : Multiset (RI × ℝ)) : Gd (CyclicBaseChange.C.iLR a b) := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 (CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_ne_zero a b)
  exact analyticNonzero_of_ne_zero (CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_differentiable a b) hy

theorem tensorParameter_singleton₃ (a b : RI × ℝ) :
    SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) {a} {b} = (RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2) := by
  show ({a} : Multiset (RI × ℝ)).bind (fun a => ({b} : Multiset (RI × ℝ)).bind fun b => (RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)) = _
  simp only [Multiset.singleton_bind]

theorem loc (a b : RI × ℝ) (s : ℂ) :
    CompletedLFunctionTheory.GammaProductConstants.multisetGammaFactor₂ ((RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)) s =
      (((RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)).map CompletedLFunctionTheory.GammaProductConstants.realRootNumber).prod *
        (CyclicBaseChange.C.iLR {a} {b} s / CyclicBaseChange.C.iLR {(RI.dual a.1, -a.2)} {(RI.dual b.1, -b.2)} (1 - s)) := by
  have h1 : CompletedLFunctionTheory.LR ((RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)) s = CyclicBaseChange.C.iLR {a} {b} s := by
    show SymmetricPowerDeduction.Loc.ParameterLFactorInv (l := WeilDeligneTheory.locR) _ s = SymmetricPowerDeduction.Loc.ParameterLFactorInv (l := WeilDeligneTheory.locR) (SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) {a} {b}) s
    rw [tensorParameter_singleton₃]
  have h2 : CompletedLFunctionTheory.LR (SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) ((RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2))) (1 - s) =
      CyclicBaseChange.C.iLR {(RI.dual a.1, -a.2)} {(RI.dual b.1, -b.2)} (1 - s) := by
    show SymmetricPowerDeduction.Loc.ParameterLFactorInv (l := WeilDeligneTheory.locR) _ (1 - s) =
      SymmetricPowerDeduction.Loc.ParameterLFactorInv (l := WeilDeligneTheory.locR) (SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) {(RI.dual a.1, -a.2)} {(RI.dual b.1, -b.2)}) (1 - s)
    rw [tensorParameter_singleton₃]
    congr 1
    have dt : (RI.realWeilTensorDecomposition a.1 b.1).map RI.dual = RI.realWeilTensorDecomposition (RI.dual a.1) (RI.dual b.1) := WeilDeligneTheory.laws_real.dual_tensor₂ a.1 b.1
    show ((RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)).map (fun x : RI × ℝ => (RI.dual x.1, -x.2)) =
      (RI.realWeilTensorDecomposition (RI.dual a.1) (RI.dual b.1)).map fun c => (c, -a.2 + -b.2)
    rw [← dt, Multiset.map_map, Multiset.map_map]
    congr 1
    funext c
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    ring
  rw [← CompletedLFunctionTheory.GammaProductConstants.re_loc, CompletedLFunctionTheory.GammaProductConstants.realEpsilon_one_eq_prod_realRootNumber, mul_div_assoc, h1]
  exact congrArg (_ * ·) (congrArg (_ / ·) h2)
end FontaineMazurTheory.Z.RealLocalData
