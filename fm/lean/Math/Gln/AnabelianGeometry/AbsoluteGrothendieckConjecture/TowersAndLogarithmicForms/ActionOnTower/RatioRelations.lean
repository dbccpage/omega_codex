import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Forms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Homogenization

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

def e3_I (T : Pre0 A) : Type := {i : Subgroup X.F × (X.F → ℂ_[p]) × (X.F → ℂ_[p]) //
  IsOpen (i.1 : Set X.F) ∧ i.2.1 ∈ WeightOneHomomorphisms A i.1 ∧ i.2.2 ∈ WeightOneHomomorphisms A i.1 ∧ formOfWeightFunction₂ T i.1 i.2.2 ≠ 0}

def e3_ι (T T' : Pre0 A) (i : e3_I T) : T'.KK := formRatio₂ T' i.1.1 i.1.2.1 i.1.2.2

theorem e3_zero_iff (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) (hS : T.SameQuotientCurve T'.toPre0 W) {u : X.F → ℂ_[p]} (hu : u ∈ WeightOneHomomorphisms A W) :
    formOfWeightFunction₂ T.toPre0 W u = 0 ↔ formOfWeightFunction₂ T'.toPre0 W u = 0 := by
  have h := hS 1 ![u] ![formOfWeightFunction₂ T.toPre0 W u] ![formOfWeightFunction₂ T'.toPre0 W u]
    (fun j => by
      fin_cases j
      exact ⟨hu, om_formOfWeightFunction hGal hOm T hW hu, om_formOfWeightFunction hGal hOm T' hW hu⟩) 1 (MvPolynomial.X 0) (isHomogeneous_X _ _)
  simpa using h

theorem e3_rel (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameQuotientCurve T'.toPre0 W)
    (P : MvPolynomial (e3_I T.toPre0) (Qb p)) :
    aeval (e3_ι T.toPre0 T.toPre0) P = 0 ↔ aeval (e3_ι T.toPre0 T'.toPre0) P = 0 := by
  obtain ⟨n, f, _, P0, rfl⟩ := exists_fin_rename P
  rw [aeval_rename, aeval_rename]
  set N : Subgroup X.F := ⨅ j, (f j).1.1 with hNdef
  have hN : IsOpen (N : Set X.F) := by
    rw [hNdef, Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun j => (f j).2.1
  obtain ⟨W, hW, hWN, hS⟩ := hgood N hN
  have hWj : ∀ j, W ≤ (f j).1.1 := fun j => le_trans hWN (iInf_le _ j)
  set u : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.1
  set u' : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.2
  have hu : ∀ j, u j ∈ WeightOneHomomorphisms A W := fun j => (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).1
  have hu' : ∀ j, u' j ∈ WeightOneHomomorphisms A W := fun j => (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).1
  set a : Fin n → T.KK := fun j => formOfWeightFunction₂ T.toPre0 W (u j)
  set b : Fin n → T.KK := fun j => formOfWeightFunction₂ T.toPre0 W (u' j)
  set a' : Fin n → T'.KK := fun j => formOfWeightFunction₂ T'.toPre0 W (u j)
  set b' : Fin n → T'.KK := fun j => formOfWeightFunction₂ T'.toPre0 W (u' j)
  have hb : ∀ j, b j ≠ 0 := fun j => by
    show formOfWeightFunction₂ T.toPre0 W (u' j) ≠ 0
    rw [(e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]; exact (f j).2.2.2.2
  have hb' : ∀ j, b' j ≠ 0 := fun j => fun h => hb j ((e3_zero_iff hGal hOm T T' hW hS (hu' j)).2 h)
  have e1 : e3_ι T.toPre0 T.toPre0 ∘ f = fun j => a j / b j := by
    funext j
    simp only [Function.comp_apply, e3_ι, formRatio₂, a, b, u, u']
    rw [(e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).2,
      (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]
  have e2 : e3_ι T.toPre0 T'.toPre0 ∘ f = fun j => a' j / b' j := by
    funext j
    simp only [Function.comp_apply, e3_ι, formRatio₂, a', b', u, u']
    have h1 : (f j).1.2.1 ∈ WeightOneHomomorphisms A (f j).1.1 := (f j).2.2.1
    have h2 : (f j).1.2.2 ∈ WeightOneHomomorphisms A (f j).1.1 := (f j).2.2.2.1
    rw [(e3_res hGal hOm T' (f j).2.1 hW (hWj j) h1).2, (e3_res hGal hOm T' (f j).2.1 hW (hWj j) h2).2]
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
      · exact ⟨hu j, om_formOfWeightFunction hGal hOm T hW (hu j), om_formOfWeightFunction hGal hOm T' hW (hu j)⟩
      · exact ⟨hu' j, om_formOfWeightFunction hGal hOm T hW (hu' j), om_formOfWeightFunction hGal hOm T' hW (hu' j)⟩)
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
