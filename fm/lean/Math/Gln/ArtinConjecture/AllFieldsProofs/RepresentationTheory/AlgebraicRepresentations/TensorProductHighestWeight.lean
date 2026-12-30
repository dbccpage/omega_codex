import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.TensorProductIrreducible
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Matrix
open NumberField ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosG
namespace ArtinAllFieldsLemmas.LeviRepDerivativeSlots

variable {E : CharactersWithLocalConditions.Fld} [NumberField E]

def slot : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → (E →+* ℂ) :=
  Sum.elim AutomorphicRepresentationsGL.coE fun i => ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)

theorem slot_inj : Function.Injective (slot (E := E)) := by
  have hmk : ∀ i : AutomorphicRepresentationsGL.CP E, InfinitePlace.mk (AutomorphicRepresentationsGL.coE i) = i.1 := fun i => InfinitePlace.mk_embedding i.1
  have hc : ∀ i : AutomorphicRepresentationsGL.CP E, InfinitePlace.mk (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) = i.1 := fun i => by
    rw [InfinitePlace.mk_conjugate_eq]; exact hmk i
  have key : ∀ i i' : AutomorphicRepresentationsGL.CP E, AutomorphicRepresentationsGL.coE i ≠ ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i') := fun i i' h => by
    have : i = i' := Subtype.ext ((hmk i).symm.trans ((congrArg InfinitePlace.mk h).trans (hc i')))
    subst this
    exact InfinitePlace.isComplex_iff.1 i.2 (ComplexEmbedding.isReal_iff.2 h.symm)
  rintro (i | i) (i' | i') h
  · exact congrArg Sum.inl (Subtype.ext ((hmk i).symm.trans ((congrArg InfinitePlace.mk h).trans (hmk i'))))
  · exact (key i i' h).elim
  · exact (key i' i h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext ((hc i).symm.trans ((congrArg InfinitePlace.mk h).trans (hc i'))))

theorem slot_surj [IsTotallyComplex E] : Function.Surjective (slot (E := E)) := fun τ => by
  let i : AutomorphicRepresentationsGL.CP E := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
  rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding i.1) with h | h
  · exact ⟨.inl i, h⟩
  · exact ⟨.inr i, h⟩

variable {N : ℕ} (l : ArtinGalois.RCt.WeightWithModels E N)

abbrev D : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → ℕ := Sum.elim l.d l.d'

def eD : l.δ ≃ ∀ j, Fin (D l j) where
  toFun p := fun j => match j with
    | .inl i => (p i).1
    | .inr i => (p i).2
  invFun x := fun i => (x (.inl i), x (.inr i))
  left_inv _ := rfl
  right_inv x := by funext j; cases j <;> rfl

def xi : ∀ j, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (D l j) ℂ
  | .inl i => l.ξ i
  | .inr i => l.ξ' i

theorem isHighestWeight_slot : ∀ j, DefiniteUnitaryGroup.IsHighestWeightRep (l.a (slot j)) (xi l j)
  | .inl i => l.hw i
  | .inr i => l.hw' i

theorem lR_prod (x : (E →+* ℂ) → GL (Fin N) ℂ) (p q : l.δ) :
    lR l x p q = ∏ j, xi l j (x (slot j)) (eD l p j) (eD l q j) := by
  rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  rfl

theorem slotDerivative_eq_slotOperator (j : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E) (k k' : Fin N) :
    Ebm l (slot j) k k' = om (eD l) j (KosD.derivElementaryMatrix (xi l j) k k') := by
  ext p q
  simp only [Ebm, om, KosD.derivElementaryMatrix, Matrix.of_apply]
  have h : ∀ s : ℂ, lR l (Pi.mulSingle (slot j) (KosD.gE k k' s)) p q =
      xi l j (KosD.gE k k' s) (eD l p j) (eD l q j) *
        if ∀ i, i ≠ j → eD l p i = eD l q i then 1 else 0 := fun s => by
    rw [lR_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Pi.mulSingle_eq_same]
    congr 1
    rw [Finset.prod_congr rfl (g := fun i => if eD l p i = eD l q i then (1 : ℂ) else 0) fun i hi => by
      rw [Pi.mulSingle_eq_of_ne (slot_inj.ne (Finset.ne_of_mem_erase hi)), map_one, Matrix.one_apply]]
    rw [Finset.prod_boole]
    simp
  rw [funext h, deriv_mul_const_field]
  congr

theorem hwIrr [IsTotallyComplex E] (hD : DerivativeHighestWeightModule) : KosM.IsJointIrreducibleHighestWeight (EbM l) fun t => l.a (eT E t) := by
  have hH : ∀ j, KosA.IsIrreducibleHighestWeight (KosD.dE (xi l j)) (l.a (slot j)) := fun j => (hD N _ _ _ (isHighestWeight_slot l j)).2
  choose v v0 vd vu using fun j => (hH j).1
  refine ⟨⟨fun p => ∏ j, v j (eD l p j), prod_ne (eD l) v v0, fun t k => ?_, fun t k k' hk => ?_⟩, fun U hU => ?_⟩
  · obtain ⟨j, hj⟩ := slot_surj (eT E t)
    show Matrix.toLin' (Ebm l (eT E t) k k) _ = (l.a (eT E t) k : ℂ) • _
    rw [← hj, slotDerivative_eq_slotOperator, Matrix.toLin'_apply]
    exact slotOperator_mulVec_prod (eD l) v j _ _ ((Matrix.toLin'_apply _ _).symm.trans (vd j k))
  · obtain ⟨j, hj⟩ := slot_surj (eT E t)
    show Matrix.toLin' (Ebm l (eT E t) k k') _ = _
    rw [← hj, slotDerivative_eq_slotOperator, Matrix.toLin'_apply,
      slotOperator_mulVec_prod (eD l) v j _ 0 (by rw [zero_smul]; exact (Matrix.toLin'_apply _ _).symm.trans (vu j k k' hk)), zero_smul]
  · refine irr (eD l) (fun j => Set.range fun kk : Fin N × Fin N => KosD.derivElementaryMatrix (xi l j) kk.1 kk.2) (fun j W hW => ?_) U ?_
    · exact (hH j).2 W fun k k' u hu => by
        rw [KosD.dE, Matrix.toLin'_apply]; exact hW _ ⟨(k, k'), rfl⟩ u hu
    · rintro j _ ⟨⟨k, k'⟩, rfl⟩ u hu
      have h := hU ((eT E).symm (slot j)) k k' u hu
      change Matrix.toLin' (Ebm l (eT E ((eT E).symm (slot j))) k k') u ∈ U at h
      rwa [Equiv.apply_symm_apply, slotDerivative_eq_slotOperator, Matrix.toLin'_apply] at h

end ArtinAllFieldsLemmas.LeviRepDerivativeSlots

namespace ArtinAllFieldsProofs.P3_11

theorem jointHighestWeightIrreducible_holds : ArtinAllFieldsProofs.P3_11.JointHighestWeightIrreducible := by
  unfold ArtinAllFieldsProofs.P3_11.JointHighestWeightIrreducible
  intro hD E _ _ N l
  exact ArtinAllFieldsLemmas.LeviRepDerivativeSlots.hwIrr l hD

end ArtinAllFieldsProofs.P3_11
