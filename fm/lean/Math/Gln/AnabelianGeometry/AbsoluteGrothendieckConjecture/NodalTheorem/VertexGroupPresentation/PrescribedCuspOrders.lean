import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.Heis

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
open AbsoluteGrothendieck.TransportRankOne.Cof

def heisenbergCentreInclusion (m : ℕ) : Multiplicative (ZMod m) →* cf_H m where
  toFun a := ⟨0, 0, a.toAdd⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp

theorem prescribedCuspOrders_statement : Ord_Cut := by
  classical
  intro g n m hm h1 h3
  have : NeZero m := ⟨hm.ne'⟩
  have ho : orderOf (Multiplicative.ofAdd (1 : ZMod m)) = m := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  by_cases h2 : 2 ≤ n
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 h2
    choose σ hσ using fun c : Fin n => exists_ne c
    let η : Fin n → Fin n → ZMod m := fun c d => (Pi.single d 1 - Pi.single (σ d) 1 : Fin n → ZMod m) c
    refine ⟨Multiplicative (Fin n → ZMod m), inferInstance, inferInstance, fun _ => 1, fun _ => 1,
      fun c => Multiplicative.ofAdd (η c), ?_, fun c => ?_⟩
    · have e : ∑ c : Fin n, η c = 0 := by
        funext d
        simp [η, Finset.sum_apply, Finset.sum_sub_distrib]
      rw [rel, List.prod_ofFn, List.prod_ofFn, ← ofAdd_sum, e]
      simp
    · rw [orderOf_ofAdd_eq_addOrderOf]
      apply Nat.dvd_antisymm
      · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
        funext d
        simp
      · have e : η c c = 1 := by simp [η, (hσ c).symm]
        have h := congrFun (addOrderOf_nsmul_eq_zero (η c)) c
        rw [Pi.smul_apply, e, Pi.zero_apply, ← addOrderOf_dvd_iff_nsmul_eq_zero, ZMod.addOrderOf_one] at h
        exact h
  · obtain rfl : n = 1 := by omega
    have : Finite (cf_H m) := Finite.of_equiv _ cofinalityDef1.symm
    let i0 : Fin g := ⟨0, by omega⟩
    let s : Fin g → ZMod m := Pi.single i0 (-1)
    refine ⟨cf_H m, inferInstance, this, fun i => ⟨s i, 0, 0⟩, fun _ => ⟨0, 1, 0⟩,
      fun _ => heisenbergCentreInclusion m (Multiplicative.ofAdd 1), ?_, fun _ => ?_⟩
    · have e1 : (fun i : Fin g => (⟨s i, 0, 0⟩ : cf_H m) * ⟨0, 1, 0⟩ * (⟨s i, 0, 0⟩ : cf_H m)⁻¹ * (⟨0, 1, 0⟩ : cf_H m)⁻¹) =
          heisenbergCentreInclusion m ∘ fun i : Fin g => Multiplicative.ofAdd (s i) := funext fun i => by
        rw [cofinality_lemma2]
        ext <;> simp [heisenbergCentreInclusion]
      rw [rel, e1, ← List.map_ofFn, ← map_list_prod, List.prod_ofFn, ← ofAdd_sum]
      simp only [s, Finset.sum_pi_single', Finset.mem_univ, if_true, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one]
      rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    · rw [orderOf_injective (heisenbergCentreInclusion m) (fun a b h => Multiplicative.toAdd.injective (congrArg cf_H.z h)), ho]

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂
