import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.RatioRelations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Forms

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def e3_I_atEveryPrime (T : Pre0AtEveryPrime A) : Type := {i : Subgroup X.F × (X.F → ℂ_[p]) × (X.F → ℂ_[p]) //
  IsOpen (i.1 : Set X.F) ∧ i.2.1 ∈ WeightOneHomomorphismsAtEveryPrime A i.1 ∧ i.2.2 ∈ WeightOneHomomorphismsAtEveryPrime A i.1 ∧ formOfWeightFunction₂AtEveryPrime T i.1 i.2.2 ≠ 0}

def e3_ι_atEveryPrime (T T' : Pre0AtEveryPrime A) (i : e3_I_atEveryPrime T) : T'.KK := formRatio₂AtEveryPrime T' i.1.1 i.1.2.1 i.1.2.2

theorem e3_zero_iff_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T T' : PreAtEveryPrime A) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) (hS : T.SameQuotientCurve T'.toPre0AtEveryPrime W) {u : X.F → ℂ_[p]} (hu : u ∈ WeightOneHomomorphismsAtEveryPrime A W) :
    formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime W u = 0 ↔ formOfWeightFunction₂AtEveryPrime T'.toPre0AtEveryPrime W u = 0 := by
  have h := hS 1 ![u] ![formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime W u] ![formOfWeightFunction₂AtEveryPrime T'.toPre0AtEveryPrime W u]
    (fun j => by
      fin_cases j
      exact ⟨hu, om_formOfWeightFunction_atEveryPrime hGal hOm T hW hu, om_formOfWeightFunction_atEveryPrime hGal hOm T' hW hu⟩) 1 (MvPolynomial.X 0) (isHomogeneous_X _ _)
  simpa using h

theorem e3_rel_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T T' : PreAtEveryPrime A)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameQuotientCurve T'.toPre0AtEveryPrime W)
    (P : MvPolynomial (e3_I_atEveryPrime T.toPre0AtEveryPrime) (Qb p)) :
    aeval (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime) P = 0 ↔ aeval (e3_ι_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime) P = 0 := by
  obtain ⟨n, f, _, P0, rfl⟩ := exists_fin_rename P
  rw [aeval_rename, aeval_rename]
  set N : Subgroup X.F := ⨅ j, (f j).1.1 with hNdef
  have hN : IsOpen (N : Set X.F) := by
    rw [hNdef, Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun j => (f j).2.1
  obtain ⟨W, hW, hWN, hS⟩ := hgood N hN
  have hWj : ∀ j, W ≤ (f j).1.1 := fun j => le_trans hWN (iInf_le _ j)
  set u : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.1
  set u' : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.2
  have hu : ∀ j, u j ∈ WeightOneHomomorphismsAtEveryPrime A W := fun j => (e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).1
  have hu' : ∀ j, u' j ∈ WeightOneHomomorphismsAtEveryPrime A W := fun j => (e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).1
  set a : Fin n → T.KK := fun j => formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime W (u j)
  set b : Fin n → T.KK := fun j => formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime W (u' j)
  set a' : Fin n → T'.KK := fun j => formOfWeightFunction₂AtEveryPrime T'.toPre0AtEveryPrime W (u j)
  set b' : Fin n → T'.KK := fun j => formOfWeightFunction₂AtEveryPrime T'.toPre0AtEveryPrime W (u' j)
  have hb : ∀ j, b j ≠ 0 := fun j => by
    show formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime W (u' j) ≠ 0
    rw [(e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]; exact (f j).2.2.2.2
  have hb' : ∀ j, b' j ≠ 0 := fun j => fun h => hb j ((e3_zero_iff_atEveryPrime hGal hOm T T' hW hS (hu' j)).2 h)
  have e1 : e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime ∘ f = fun j => a j / b j := by
    funext j
    simp only [Function.comp_apply, e3_ι_atEveryPrime, formRatio₂AtEveryPrime, a, b, u, u']
    rw [(e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).2,
      (e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]
  have e2 : e3_ι_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime ∘ f = fun j => a' j / b' j := by
    funext j
    simp only [Function.comp_apply, e3_ι_atEveryPrime, formRatio₂AtEveryPrime, a', b', u, u']
    have h1 : (f j).1.2.1 ∈ WeightOneHomomorphismsAtEveryPrime A (f j).1.1 := (f j).2.2.1
    have h2 : (f j).1.2.2 ∈ WeightOneHomomorphismsAtEveryPrime A (f j).1.1 := (f j).2.2.2.1
    rw [(e3_res_atEveryPrime hGal hOm T' (f j).2.1 hW (hWj j) h1).2, (e3_res_atEveryPrime hGal hOm T' (f j).2.1 hW (hWj j) h2).2]
  rw [e1, e2]
  set Q := homogenizeRatios P0 P0.totalDegree
  have k1 : aeval (fun j => a j / b j) P0 = 0 ↔ aeval (Sum.elim a b) Q = 0 := by
    rw [homogenizeRatios_eval P0 a b hb, mul_eq_zero, or_iff_right]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j)
  have k2 : aeval (fun j => a' j / b' j) P0 = 0 ↔ aeval (Sum.elim a' b') Q = 0 := by
    rw [homogenizeRatios_eval P0 a' b' hb', mul_eq_zero, or_iff_right]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb' j)
  rw [k1, k2]
  have hQ : (rename (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)) Q).IsHomogeneous (n * P0.totalDegree) :=
    (homogenizeRatios_hom P0).rename_isHomogeneous
  have key := hS (n + n) (fun i => Sum.elim u u' (finSumFinEquiv.symm i))
    (fun i => Sum.elim a b (finSumFinEquiv.symm i)) (fun i => Sum.elim a' b' (finSumFinEquiv.symm i))
    (fun i => by
      rcases finSumFinEquiv.symm i with j | j
      · exact ⟨hu j, om_formOfWeightFunction_atEveryPrime hGal hOm T hW (hu j), om_formOfWeightFunction_atEveryPrime hGal hOm T' hW (hu j)⟩
      · exact ⟨hu' j, om_formOfWeightFunction_atEveryPrime hGal hOm T hW (hu' j), om_formOfWeightFunction_atEveryPrime hGal hOm T' hW (hu' j)⟩)
    _ _ hQ
  rw [aeval_rename, aeval_rename] at key
  have c1 : ((fun i => Sum.elim a b (finSumFinEquiv.symm i)) ∘ (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))) =
      Sum.elim a b := by funext i; simp
  have c2 : ((fun i => Sum.elim a' b' (finSumFinEquiv.symm i)) ∘ (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))) =
      Sum.elim a' b' := by funext i; simp
  rw [c1, c2] at key
  exact key

end

end AbsoluteGrothendieck.CrossedProductTowers.E3
