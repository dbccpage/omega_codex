import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.GeneralHyperplaneSection.CoefficientIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.GeneralHyperplaneSection.AlgebraicOverSubfield

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

def optionSumIndex (r m : ℕ) : Option (Fin r ⊕ Fin m) → Fin (r + 1) ⊕ Fin m
  | none => Sum.inl 0
  | some (Sum.inl j) => Sum.inl j.succ
  | some (Sum.inr j) => Sum.inr j

theorem optionSumIndex_injective (r m : ℕ) : Function.Injective (optionSumIndex r m) := by
  rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [optionSumIndex, eq_comm (a := (0 : Fin (r + 1)))]

theorem algebraicIndependent_fieldRange_of_hyperplane {k' : Type} [Field k'] [Algebra k k'] {r m : ℕ} (θ : Fin (r + 2) → k')
    (τ : Fin m → k') (h0 : θ 0 = 1)
    (hθτ : AlgebraicIndependent k (Sum.elim (fun i : Fin (r + 1) => θ i.succ) τ))
    (f : Fin (r + 2) → F) (hf : LinearIndependent k f) (φ : F →ₐ[k] k')
    (hZ : ∑ i, θ i * φ (f i) = 0) :
    AlgebraicIndependent φ.fieldRange (Sum.elim (fun j : Fin r => θ j.succ.succ) τ) := by
  set T := Sum.elim (fun j : Fin r => θ j.succ.succ) τ with hTdef
  have hind : AlgebraicIndependent k (fun o : Option (Fin r ⊕ Fin m) => o.elim (θ 1) T) := by
    have := hθτ.comp (optionSumIndex r m) (optionSumIndex_injective r m)
    convert this using 1
    funext o
    rcases o with _ | j | j <;> simp [optionSumIndex, T]
  set A := IntermediateField.adjoin φ.fieldRange (Set.range T)
  have hK : ∀ b, φ b ∈ A := fun b => A.algebraMap_mem ⟨φ b, AlgHom.mem_fieldRange.2 ⟨b, rfl⟩⟩
  have hTm : ∀ j : Fin r, θ j.succ.succ ∈ A := fun j =>
    IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩
  have h1 : φ (f 1) ≠ 0 := (map_ne_zero φ).2 (hf.ne_zero 1)
  have hsplit : θ 1 * φ (f 1) = -(φ (f 0) + ∑ j : Fin r, θ j.succ.succ * φ (f j.succ.succ)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h0] at hZ
    simp only [Fin.succ_zero_eq_one] at hZ
    linear_combination hZ
  have ha : θ 1 ∈ A := by
    have : θ 1 = -(φ (f 0) + ∑ j : Fin r, θ j.succ.succ * φ (f j.succ.succ)) / φ (f 1) := by
      rw [eq_div_iff h1, hsplit]
    rw [this]
    exact div_mem (neg_mem (add_mem (hK _) (sum_mem fun j _ => mul_mem (hTm j) (hK _)))) (hK _)
  exact algebraicIndependent_exchange_key φ.fieldRange (c := φ (algebraMap (RatFunc k) F RatFunc.X))
    (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩) (img_alg φ) T (θ 1) hind ha

theorem cross_mul_eq_of_two_hyperplane_relations {k' : Type} [Field k'] [Algebra k k'] {r m : ℕ} (θ : Fin (r + 2) → k')
    (τ : Fin m → k') (h0 : θ 0 = 1) (φ : F →ₐ[k] k')
    (hTK : AlgebraicIndependent φ.fieldRange (Sum.elim (fun j : Fin r => θ j.succ.succ) τ))
    (f g : Fin (r + 2) → F) (hZf : ∑ i, θ i * φ (f i) = 0) (hZg : ∑ i, θ i * φ (g i) = 0) :
    f 1 * g 0 = g 1 * f 0 := by
  set K := φ.fieldRange
  let θ' : Fin (r + 1) → k' := fun j => θ ((1 : Fin (r + 2)).succAbove j)
  have h0' : θ' 0 = 1 := by simp [θ', h0]
  have hind : AlgebraicIndependent K (fun j : Fin r => θ' j.succ) := by
    have := hTK.comp Sum.inl Sum.inl_injective
    convert this using 1
    funext j
    simp [θ']
  have hlin := linearIndependent_of_algebraicIndependent_succ θ' h0' hind
  let e := AlgEquiv.ofInjectiveField φ
  let G : Fin (r + 1) → K := fun j =>
    e (f 1 * g ((1 : Fin (r + 2)).succAbove j) - g 1 * f ((1 : Fin (r + 2)).succAbove j))
  have hfull : ∑ i, θ i * φ (f 1 * g i - g 1 * f i) = 0 := by
    have : ∑ i, θ i * φ (f 1 * g i - g 1 * f i) =
        φ (f 1) * ∑ i, θ i * φ (g i) - φ (g 1) * ∑ i, θ i * φ (f i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sub, map_mul, map_mul]; ring
    rw [this, hZf, hZg]; ring
  rw [Fin.sum_univ_succAbove _ 1] at hfull
  have hself : f 1 * g 1 - g 1 * f 1 = 0 := by ring
  rw [hself, map_zero, mul_zero, zero_add] at hfull
  have hG : ∑ j, G j • θ' j = 0 := by
    rw [← hfull]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl
  have h2 := Fintype.linearIndependent_iff.1 hlin G hG 0
  have h3 : f 1 * g ((1 : Fin (r + 2)).succAbove 0) - g 1 * f ((1 : Fin (r + 2)).succAbove 0) = 0 :=
    e.injective (by rw [map_zero]; exact h2)
  have h4 : (1 : Fin (r + 2)).succAbove 0 = 0 := by simp
  rw [h4] at h3
  linear_combination h3

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
