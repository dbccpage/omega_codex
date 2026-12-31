import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarParts.Representation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarParts.RootNormBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem LtL_W1_C_holds : W1 := by
  intro r O _ D
  refine ⟨MaxGapSucc D, Nat.succ_pos _, ?_⟩
  intro S K _ _ C F z hF hzh hz1 hzF
  have hul := C.ul.1
  let aF : Fin (r + 1) → ℕ → F := fun j k => ⟨C.co z j (-((k : ℤ) + 1)), hzF j _⟩
  have hfac := fun j => exists_eq_prod_one_sub_C_mul_X (MaxGapSucc D) (aF j)
  choose yF hyF hPF using hfac
  refine ⟨fun j i => (yF j i : S), fun j i => ⟨(yF j i).2, ?_⟩, ?_⟩
  · show ‖(yF j i : S)‖ ^ MaxGapSucc D ≤ ‖z‖
    rcases hyF j i with h | ⟨hne, hroot⟩
    · rw [h]
      simp only [ZeroMemClass.coe_zero, norm_zero]
      rw [zero_pow (by unfold MaxGapSucc; omega)]; exact norm_nonneg _
    · refine norm_pow_le_of_reciprocal_root (MaxGapSucc D) (fun k => C.co z j (-((k : ℤ) + 1))) ‖z‖ hz1
        (fun k => (C.nr z ‖z‖ (norm_nonneg _)).1 le_rfl j _) _ (by exact_mod_cast hne) ?_
      have := congrArg Subtype.val hroot
      simpa [aF] using this
  · have hj : ∀ j, ∏ i, C.pt j (yF j i : S) = 1 + InvDiscCoordinate C j *
        ∑ k ∈ Finset.range (MaxGapSucc D), C.c (C.co z j (-((k : ℤ) + 1))) * InvDiscCoordinate C j ^ k := by
      intro j
      have := congrArg (Polynomial.eval₂RingHom (C.c.comp F.subtype) (InvDiscCoordinate C j)) (hPF j)
      simp only [map_add, map_one, map_sum, map_mul, map_prod, map_sub, map_pow, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply] at this
      simp only [show ∀ x : F, F.subtype x = (x : S) from fun _ => rfl] at this
      simp_rw [pt_eq_one_sub_mul_invDiscCoordinate]
      rw [← this, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [aF]
      ring
    rw [Finset.prod_congr rfl (fun j _ => hj j), prod_one_add_invDiscCoordinate_mul]
    conv_lhs => rw [eq_sum_coeff_mul_invDiscCoordinate_pow C z hzh]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
