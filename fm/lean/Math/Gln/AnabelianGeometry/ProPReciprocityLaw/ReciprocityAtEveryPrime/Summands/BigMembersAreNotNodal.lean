import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Summands.IrreducibleWeilMembersArePartsOfAbelianVarieties
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Summands.GoodReduction
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Summands.LocalEndomorphismsAreScalar
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.Inflation
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ConditionalLawAtEveryPrime

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands

open Filter Matrix Module ProP.Count ProP.Count.Members ProP.Motives
open Eigenforms (Automorphism InInertia IsBig IsNodal)
open Eigenforms.Summands hiding LocalEndomorphismsAreScalar

theorem not_isNodal_of_isBig_of_localEndomorphismsAreScalar {r : ℕ} {ι : ℂ ≃+* ℂ_[2]} (scalar : LocalEndomorphismsAreScalar ι) (hr : 2 ≤ r) :
    ∃ e, ∀ (V : Type) [AddCommGroup V] [Module (PadicAlgCl 2) V] (R : Automorphism 2 → End (PadicAlgCl 2) V)
      (b : Basis (Fin r) (PadicAlgCl 2) V) (τ : Automorphism 2), Part (embedding ι) ∅ R → InInertia τ →
      IsBig (fun σ => LinearMap.toMatrix b b (R σ)) τ e → ¬IsNodal fun σ => LinearMap.toMatrix b b (R σ) := by
  refine (scalar r hr).imp fun e scalar V _ _ R b τ A inertial big nodal => ?_
  have rank : finrank (PadicAlgCl 2) V = r := by simp [finrank_eq_card_basis b]
  have : Nontrivial V := nontrivial_of_finrank_pos (R := PadicAlgCl 2) (by omega)
  have good := goodReduction_of_coinvariants A fun f hf => b.ext <| congrFun <|
    nodal.no_hyperplane (f ∘ b) <| hf.mono fun σ hσ => .intro 1 <| funext fun j => by
      rw [one_smul, Function.comp_apply, ← hσ, ← b.sum_repr (R σ (b j)), map_sum]
      simp [vecMul, dotProduct, LinearMap.toMatrix_apply, mul_comm]
  obtain ⟨W, a, hW, -⟩ := Two.Count.exists_summand_two A rank
  obtain ⟨τ', hτ, above⟩ := exists_isInertial ι inertial
  have unit := @isUnit_of_invertible _ _ _ (a.invertibleToMatrix b)
  have eq (σ) : a.toMatrix b * LinearMap.toMatrix b b (R σ) = LinearMap.toMatrix a a (R σ) * a.toMatrix b := by simp
  replace big := isBig_of_isUnit unit eq big
  have isometry (i : ℕ) : Isometry (τ ^ i) := by
    induction i with
    | zero => exact isometry_id
    | succ i ih => exact pow_succ τ i ▸ ih.comp inertial.1
  have lines : ¬HasLineOrHyperplane (decomposition ι) (W.rep ι) := fun h => by
    obtain ⟨v, ne, h⟩ | ⟨v, ne, h⟩ := (h.of_inflation hW).twist (ρ' := fun σ => LinearMap.toMatrix b b (R σ))
      (@isUnit_of_invertible _ _ _ (b.invertibleToMatrix a)) (.of_forall fun σ => ⟨1, one_ne_zero, by simp⟩)
    · exact ne (nodal.no_line v h)
    · exact ne (nodal.no_hyperplane v (by simpa only [mulVec_transpose] using h))
  obtain ⟨π, idempotent, ne_zero, ne_one, commutes⟩ := nodal.decomposes
  let change := (LinearMap.toMatrixAlgEquiv b).symm.trans (LinearMap.toMatrixAlgEquiv a)
  have change_eq (f) : change (LinearMap.toMatrix b b f) = LinearMap.toMatrix a a f :=
    congrArg (LinearMap.toMatrix a a) ((LinearMap.toMatrix b b).symm_apply_apply f)
  obtain ⟨c, hc⟩ := scalar _ _ W τ' ((change π).map (algebraMap _ ℂ_[2])) (by simpa using isVarietyOver A) good hτ
    (isFull_inflation hW big.1) (fun i pos le h => big.2 i pos le (isLinked_of_inflation hW (hW.shift above i) h))
    lines (fun i w hw => hasHodgeTateWeight_inflation (hW.shift above i) <|
      hasWeight_of_isUnit unit (fun σ => by rw [shift_pow_one]; exact eq _) (nodal.weights _ (isometry i) w hw))
    (hW.intertwines hW (commutes.mono fun σ h => change_eq (R σ) ▸ (h.map change).eq))
  obtain ⟨z, hz⟩ := exists_eq_smul_of_map (X := change π) (Y := 1) (c := c)
    (by rwa [Matrix.map_one _ (map_zero _) (map_one _)])
  obtain rfl : π = z • 1 := change.injective (by simpa using hz)
  exact ne_one (smul_right_injective _ (left_ne_zero_of_smul ne_zero) (by simpa using idempotent))

theorem bigMembersAreNotNodal_of_periodBound (H : Two.Inputs) (parts : WeilMembersAreParts 2) : BigMembersAreNotNodal 2 := by
  intro r hr
  obtain ⟨ι⟩ := Seeds.Place.nonempty_ringEquiv (q := 2)
  have scalar := localEndomorphismsAreScalar H.tate H.mumfordTate H.hilbert (Two.smallDiscFacts H.tate (H.bound ι))
  refine (not_isNodal_of_isBig_of_localEndomorphismsAreScalar scalar hr).imp fun e he g K _ _ X θ Ψ V t b τ hX hΨ ht inertial big => ?_
  obtain ⟨A⟩ := parts g K X θ Ψ V t (embedding ι) hX hΨ ht (by rw [finrank_eq_card_basis b, Fintype.card_fin]; omega)
    (actsIrreducibly_of_isFull (hΨ.restrict V.isOpen) ht hr b big.1)
  exact he _ _ b τ A inertial big

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands
