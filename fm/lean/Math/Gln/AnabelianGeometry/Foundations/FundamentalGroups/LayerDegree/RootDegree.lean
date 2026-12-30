import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerInduction.Statement

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem finrank_adjoin_root_le_mul (K Nb Mb : Type) [Field K] [Field Nb] [Field Mb] [Algebra K Nb] [Algebra K Mb]
    [Algebra Nb Mb] [IsScalarTower K Nb Mb] (l : ℕ) (hl : 0 < l) (a : Nb) (y : Mb)
    (h : algebraMap Nb Mb a = y ^ l) :
    Module.finrank (adjoin K {y}) Mb ≤
      Module.finrank Nb Mb * Module.finrank (adjoin K {a}) Nb := by
  set Ka := adjoin K {a}
  set Ky := adjoin K {y}
  have hmem : ∀ x : Ka, algebraMap Ka Mb x ∈ Ky := by
    intro x
    have h1 : (Ka.map (IsScalarTower.toAlgHom K Nb Mb)) ≤ Ky := by
      rw [IntermediateField.adjoin_map, Set.image_singleton, adjoin_simple_le_iff]
      show algebraMap Nb Mb a ∈ Ky
      rw [h]; exact pow_mem (mem_adjoin_simple_self K y) l
    exact h1 ⟨(x : Nb), x.2, rfl⟩
  let T : IntermediateField Ka Mb := { Ky.toSubfield with algebraMap_mem' := hmem }
  let E : IntermediateField Ka Mb := adjoin Ka {y}
  have hint : IsIntegral Ka y := by
    refine ⟨Polynomial.X ^ l - Polynomial.C ⟨a, mem_adjoin_simple_self K a⟩,
      Polynomial.monic_X_pow_sub_C _ hl.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    show y ^ l - algebraMap Nb Mb a = 0
    rw [h, sub_self]
  haveI : FiniteDimensional Ka E := adjoin.finiteDimensional hint
  have hET : E ≤ T := adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K y : y ∈ Ky)
  have hE : ∀ x : Mb, x ∈ E ↔ x ∈ Ky := by
    intro x
    constructor
    · intro hx; exact hET hx
    · intro hx
      have h2 : Ky ≤ E.restrictScalars K :=
        adjoin_simple_le_iff.mpr (mem_adjoin_simple_self Ka y)
      exact h2 hx
  have hfr : Module.finrank E Mb = Module.finrank Ky Mb := by
    refine Algebra.finrank_eq_of_equiv_equiv
      { toFun := fun x => ⟨x.1, (hE x.1).1 x.2⟩, invFun := fun x => ⟨x.1, (hE x.1).2 x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl } (RingEquiv.refl Mb) ?_
    ext x; rfl
  have t1 := Module.finrank_mul_finrank Ka Nb Mb
  have t2 := Module.finrank_mul_finrank Ka E Mb
  have hpos : 0 < Module.finrank Ka E := Module.finrank_pos
  rw [← hfr]
  calc Module.finrank E Mb ≤ Module.finrank Ka E * Module.finrank E Mb :=
        Nat.le_mul_of_pos_left _ hpos
    _ = Module.finrank Nb Mb * Module.finrank Ka Nb := by rw [t2, ← t1, mul_comm]

theorem frat_succ_le_frat (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (l j : ℕ) : FrattiniFrame.frattiniSeries₂ G l (j + 1) ≤ FrattiniFrame.frattiniSeries₂ G l j := by
  have hcl : IsClosed (FrattiniFrame.frattiniSeries₂ G l j : Set G) := by
    cases j with
    | zero => rw [FrattiniFrame.frattiniSeries₂.eq_1]; exact isClosed_univ
    | succ j => rw [FrattiniFrame.frattiniSeries₂.eq_2]; exact Subgroup.isClosed_topologicalClosure _
  rw [FrattiniFrame.frattiniSeries₂.eq_2]
  refine Subgroup.topologicalClosure_minimal _ ?_ hcl
  apply Subgroup.normalClosure_le_normal
  rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
  · exact pow_mem hy l
  · exact mul_mem (mul_mem (mul_mem ha hc) (inv_mem ha)) (inv_mem hc)

theorem finrank_adjoin_root_le_bound_mul (K F Nb Mb : Type) [Field K] [Field F] [Field Nb] [Field Mb]
    [Algebra K Nb] [Algebra K Mb] [Algebra F Nb] [Algebra F Mb] [Algebra Nb Mb]
    (h1 : IsScalarTower K Nb Mb) (h2 : IsScalarTower F Nb Mb) (hfd : FiniteDimensional F Mb)
    (N l : ℕ) (hl : 0 < l) (hN : Module.finrank F Mb ≤ N) (a : Nb) (y : Mb)
    (h : algebraMap Nb Mb a = y ^ l) :
    Module.finrank (adjoin K {y}) Mb ≤ N * Module.finrank (adjoin K {a}) Nb := by
  have hc := finrank_adjoin_root_le_mul K Nb Mb l hl a y h
  have t := Module.finrank_mul_finrank F Nb Mb
  have hp : 0 < Module.finrank F Mb := Module.finrank_pos
  have hd : Module.finrank Nb Mb ≤ N := by
    have h0 : 0 < Module.finrank F Nb := by
      rcases Nat.eq_zero_or_pos (Module.finrank F Nb) with h0 | h0
      · rw [h0, zero_mul] at t; omega
      · exact h0
    calc _ ≤ Module.finrank F Nb * Module.finrank Nb Mb := Nat.le_mul_of_pos_left _ h0
      _ = _ := t
      _ ≤ N := hN
  exact hc.trans (Nat.mul_le_mul_right _ hd)

theorem layer_root_degree_bound : UltralimitFunctionField.RootDegreeBoundInLayer := by
  intro K F E _ _ _ _ _ l S j N y _ _ hl hyl hy hfd hN
  have hle : UltralimitFunctionField.FrattiniLayerField K F E l j S ≤ UltralimitFunctionField.FrattiniLayerField K F E l (j + 1) S :=
    IntermediateField.fixedField_le (frat_succ_le_frat _ l j)
  unfold UltralimitFunctionField.layerDegree₂
  rw [dif_pos hy, dif_pos hyl]
  unfold UltralimitFunctionField.functionDegree₂
  let iN : Algebra K (UltralimitFunctionField.FrattiniLayerField K F E l j S) :=
    ((algebraMap F (UltralimitFunctionField.FrattiniLayerField K F E l j S)).comp (algebraMap K F)).toAlgebra
  let iM : Algebra K (UltralimitFunctionField.FrattiniLayerField K F E l (j + 1) S) :=
    ((algebraMap F (UltralimitFunctionField.FrattiniLayerField K F E l (j + 1) S)).comp (algebraMap K F)).toAlgebra
  let iNM : Algebra (UltralimitFunctionField.FrattiniLayerField K F E l j S) (UltralimitFunctionField.FrattiniLayerField K F E l (j + 1) S) :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  exact @finrank_adjoin_root_le_bound_mul K F (UltralimitFunctionField.FrattiniLayerField K F E l j S) (UltralimitFunctionField.FrattiniLayerField K F E l (j + 1) S) _ _ _ _ iN iM _ _ iNM
    (@IsScalarTower.of_algebraMap_eq K _ _ _ _ _ iN iNM iM (fun _ => rfl))
    (@IsScalarTower.of_algebraMap_eq F _ _ _ _ _ _ iNM _ (fun _ => rfl))
    hfd N l hl hN ⟨y ^ l, hyl⟩ ⟨y, hy⟩ (Subtype.ext (by rw [SubmonoidClass.coe_pow]; rfl))

end G
end PadicSections
