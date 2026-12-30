import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.BoundedMatrices.Descent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.TateSenDescent.Descent

open Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices

namespace AbsoluteGrothendieck.SenDataFromTilt.WeakDecompletion

def weakDecompletionMatrices : Prop :=
  ∀ (S : Type) [NormedCommRing S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
    (I : Type) [Nonempty I] (γ : S ≃+* S) (Sm : Subring S) (R : S →+ S) (C₂ C₃ β : ℝ)
    (U : I → I → S),
    (∀ x, ‖γ x‖ = ‖x‖) → IsClosed (Sm : Set S) →
    (∀ x, R x ∈ Sm) → (∀ x, ‖R x‖ ≤ C₂ * ‖x‖) →
    (∀ x, ∃ V, x - R x = V - γ V ∧ ‖V‖ ≤ C₂ * C₃ * ‖x‖) →
    1 ≤ C₂ → 1 ≤ C₃ → 0 ≤ β → C₂ ^ 2 * C₃ * β < 1 →
    isNullColMatrix U → matrixSupNorm (U - infiniteIdentityMatrix) ≤ β →
    ∃ X Y : I → I → S, isNullColMatrix X ∧ matrixSupNorm X ≤ C₂ * C₃ * β ∧
      (∃ X' : I → I → S, isNullColMatrix X' ∧ tsumMatrixMul ((infiniteIdentityMatrix : I → I → S) + X) X' = infiniteIdentityMatrix ∧
        tsumMatrixMul X' ((infiniteIdentityMatrix : I → I → S) + X) = infiniteIdentityMatrix) ∧
      isNullColMatrix Y ∧ (∀ i j, Y i j ∈ Sm) ∧
      tsumMatrixMul ((infiniteIdentityMatrix : I → I → S) + X) Y = tsumMatrixMul U (fun i j => γ (((infiniteIdentityMatrix : I → I → S) + X) i j)) ∧
      matrixSupNorm (Y - infiniteIdentityMatrix) ≤ C₂ * β

theorem weak_decompletion_matrices : weakDecompletionMatrices := by
  intro S _ _ _ _ I _ γ Sm R C₂ C₃ β U hγ hSm hRm hRb hV hC₂ hC₃ hβ hβ' hU hU1
  have hγs : ∀ x, ‖γ.symm x‖ = ‖x‖ := fun x => by
    rw [← hγ (γ.symm x), RingEquiv.apply_symm_apply]
  let f : nullColMatrix S I →+* nullColMatrix S I := nullColMatrixMap (γ : S →+* S) (fun x => hγ x)
  let g : nullColMatrix S I →+* nullColMatrix S I := nullColMatrixMap (γ.symm : S →+* S) (fun x => hγs x)
  let γM : nullColMatrix S I ≃+* nullColMatrix S I := RingEquiv.ofRingHom f g
    (RingHom.ext fun a => Subtype.ext (by
      funext i j
      show γ (γ.symm (a.1 i j)) = a.1 i j
      simp))
    (RingHom.ext fun a => Subtype.ext (by
      funext i j
      show γ.symm (γ (a.1 i j)) = a.1 i j
      simp))
  have hγM : ∀ a, (γM a).1 = fun i j => γ (a.1 i j) := fun a => rfl
  let Mm : Subring (nullColMatrix S I) :=
    { carrier := {a | ∀ i j, a.1 i j ∈ Sm}
      mul_mem' := by
        intro a b ha hb i j
        exact hSm.mem_of_tendsto (nullColMatrix_hasSum_mul a b i j)
          (Eventually.of_forall fun s => Sm.sum_mem fun k _ => Sm.mul_mem (ha i k) (hb k j))
      one_mem' := by
        intro i j
        show (1 : nullColMatrix S I).1 i j ∈ Sm
        rw [nullColMatrix_val_one]; unfold infiniteIdentityMatrix; split_ifs
        · exact Sm.one_mem
        · exact Sm.zero_mem
      add_mem' := by
        intro a b ha hb i j
        show (a + b).1 i j ∈ Sm
        rw [nullColMatrix_val_add]; exact Sm.add_mem (ha i j) (hb i j)
      zero_mem' := by
        intro i j
        show (0 : nullColMatrix S I).1 i j ∈ Sm
        rw [nullColMatrix_val_zero]; exact Sm.zero_mem
      neg_mem' := by
        intro a ha i j
        show (-a).1 i j ∈ Sm
        rw [nullColMatrix_val_neg]; exact Sm.neg_mem (ha i j) }
  have hMmC : IsClosed (Mm : Set (nullColMatrix S I)) := by
    have : (Mm : Set (nullColMatrix S I)) = ⋂ i, ⋂ j, (nullColMatrixEntry (S := S) i j) ⁻¹' (Sm : Set S) := by
      ext a; simp only [Set.mem_iInter, Set.mem_preimage]; exact Iff.rfl
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      hSm.preimage (nullColMatrixEntry_continuous i j)
  have hC₂0 : 0 ≤ C₂ := le_trans zero_le_one hC₂
  let RM : nullColMatrix S I →+ nullColMatrix S I :=
    { toFun := fun a => ⟨fun i j => R (a.1 i j),
        isMat_of_bound _ a.1 C₂ a.2 (fun i j => hRb _)⟩
      map_zero' := by
        apply Subtype.ext; funext i j
        show R ((0 : nullColMatrix S I).1 i j) = (0 : nullColMatrix S I).1 i j
        exact (congrArg R (congrFun (congrFun (nullColMatrix_val_zero (S := S) (I := I)) i) j)).trans
          ((map_zero R).trans (congrFun (congrFun (nullColMatrix_val_zero (S := S) (I := I)) i) j).symm)
      map_add' := fun a b => by
        apply Subtype.ext; funext i j
        show R ((a + b).1 i j) = (_ + _ : nullColMatrix S I).1 i j
        exact (congrArg R (congrFun (congrFun (nullColMatrix_val_add a b) i) j)).trans
          ((map_add R _ _).trans (congrFun (congrFun (nullColMatrix_val_add
            (⟨fun i j => R (a.1 i j), isMat_of_bound _ a.1 C₂ a.2 (fun i j => hRb _)⟩ :
              nullColMatrix S I)
            ⟨fun i j => R (b.1 i j), isMat_of_bound _ b.1 C₂ b.2 (fun i j => hRb _)⟩) i) j).symm) }
  have hRMv : ∀ a, (RM a).1 = fun i j => R (a.1 i j) := fun a => rfl
  let U' : nullColMatrix S I := ⟨U, hU⟩
  have hDii := weak_decompletion
  obtain ⟨X, hX, hXu, Y, hYm, hXY, hY1⟩ := hDii (nullColMatrix S I) γM Mm RM C₂ C₃ β U'
    (fun a => by rw [nullColMatrix_norm_eq, nullColMatrix_norm_eq, hγM]; simp only [matrixSupNorm, hγ])
    hMmC
    (fun a i j => by rw [hRMv]; exact hRm _)
    (fun a => nullColMatrix_norm_le_of_forall_le _ _ (mul_nonneg hC₂0 (norm_nonneg _)) (fun i j => by
      rw [hRMv]
      exact (hRb _).trans (mul_le_mul_of_nonneg_left (nullColMatrix_norm_entry_le a i j) hC₂0)))
    (fun a => by
      choose V hV1 hV2 using fun (ij : I × I) => hV (a.1 ij.1 ij.2)
      have hVm : isNullColMatrix (fun i j => V (i, j)) :=
        isMat_of_bound _ a.1 (C₂ * C₃) a.2 (fun i j => hV2 (i, j))
      let Vt : nullColMatrix S I := ⟨fun i j => V (i, j), hVm⟩
      refine ⟨Vt, ?_, ?_⟩
      · apply Subtype.ext; funext i j
        exact (congrFun (congrFun (nullColMatrix_val_sub a (RM a)) i) j).trans ((hV1 (i, j)).trans
          (congrFun (congrFun (nullColMatrix_val_sub Vt (γM Vt)) i) j).symm)
      · refine nullColMatrix_norm_le_of_forall_le _ _ (mul_nonneg (mul_nonneg hC₂0 (le_trans zero_le_one hC₃))
          (norm_nonneg _)) (fun i j => ?_)
        exact (hV2 (i, j)).trans (mul_le_mul_of_nonneg_left (nullColMatrix_norm_entry_le a i j)
          (mul_nonneg hC₂0 (le_trans zero_le_one hC₃))))
    hC₂ hC₃ hβ hβ'
    (by rw [nullColMatrix_norm_eq, nullColMatrix_val_sub, nullColMatrix_val_one]; exact hU1)
  obtain ⟨u, hu⟩ := hXu
  have h1X : (1 + X).1 = (infiniteIdentityMatrix : I → I → S) + X.1 := by
    rw [nullColMatrix_val_add, nullColMatrix_val_one]
  refine ⟨X.1, Y.1, X.2, ?_, ⟨((u⁻¹ : (nullColMatrix S I)ˣ) : nullColMatrix S I).1,
    ((u⁻¹ : (nullColMatrix S I)ˣ) : nullColMatrix S I).2, ?_, ?_⟩, Y.2, hYm, ?_, ?_⟩
  · rw [← nullColMatrix_norm_eq]; exact hX
  · have h := congrArg Subtype.val u.mul_inv
    rw [nullColMatrix_val_mul, nullColMatrix_val_one, hu, h1X] at h; exact h
  · have h := congrArg Subtype.val u.inv_mul
    rw [nullColMatrix_val_mul, nullColMatrix_val_one, hu, h1X] at h; exact h
  · have h := congrArg Subtype.val hXY
    rw [nullColMatrix_val_mul, nullColMatrix_val_mul, hγM, h1X] at h; exact h
  · have h := hY1
    rw [nullColMatrix_norm_eq, nullColMatrix_val_sub, nullColMatrix_val_one] at h; exact h

end AbsoluteGrothendieck.SenDataFromTilt.WeakDecompletion
