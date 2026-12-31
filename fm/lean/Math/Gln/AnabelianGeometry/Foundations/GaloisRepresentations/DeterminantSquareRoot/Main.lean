import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DeterminantSquareRoot.Continuity

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem sqrtNearOne_mul {l : ℕ} [Fact l.Prime] (d d' : EllAdicAlgClosure l) (h : ‖d - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3)
    (h' : ‖d' - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3) (hdd : ‖d * d' - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3) :
    sqrtNearOne l (d * d') = sqrtNearOne l d * sqrtNearOne l d' := by
  obtain ⟨e1, n1⟩ := sqrtNearOne_spec d h
  obtain ⟨e2, n2⟩ := sqrtNearOne_spec d' h'
  obtain ⟨e3, n3⟩ := sqrtNearOne_spec (d * d') hdd
  refine eq_of_sq_eq_sq_of_near_one _ _ (by rw [e3, mul_pow, e1, e2]) n3 ?_
  have hr2 := norm_le_one_of_norm_sub_one_le_norm_ell_sq _ n2
  have e : sqrtNearOne l d * sqrtNearOne l d' - 1 =
      (sqrtNearOne l d - 1) * sqrtNearOne l d' + (sqrtNearOne l d' - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ n2)
  rw [norm_mul]
  calc ‖sqrtNearOne l d - 1‖ * ‖sqrtNearOne l d'‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 * 1 :=
        mul_le_mul n1 hr2 (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

theorem sqrtNearOne_ne_zero {l : ℕ} [Fact l.Prime] (d : EllAdicAlgClosure l) (h : ‖d - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3) :
    sqrtNearOne l d ≠ 0 := by
  intro h0
  have n := (sqrtNearOne_spec d h).2
  rw [h0, zero_sub, norm_neg, norm_one] at n
  have h0' := norm_prime_Om_pos l
  have h1 := norm_prime_Om_lt_one l
  nlinarith

theorem determinantSqrtExists_holds : DeterminantSqrtExists := by
  intro l _ C _ E _ _ _ _ _ j W hW
  set F : HE.GK C → EllAdicAlgClosure l := fun g => j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E)) with hFdef
  have hF : ∀ g, ‖F g - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3 := fun g => norm_det_sub_one_le_norm_ell_pow_three j W hW g
  have hFm : ∀ g h, F (g * h) = F g * F h := fun g h => by
    simp only [hFdef, map_mul, Units.val_mul, Matrix.det_mul]
  have hF1 : F 1 = 1 := by simp [hFdef]
  have hR1 : sqrtNearOne l 1 = 1 := by
    have hb : ‖(1 : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3 := by simp
    obtain ⟨e, n⟩ := sqrtNearOne_spec 1 hb
    exact eq_of_sq_eq_sq_of_near_one _ _ (by rw [e, one_pow]) n (by simp)
  let s : HE.GK C →* (EllAdicAlgClosure l)ˣ :=
    { toFun := fun g => Units.mk0 (sqrtNearOne l (F g)) (sqrtNearOne_ne_zero _ (hF g))
      map_one' := Units.ext (by simp only [Units.val_mk0, Units.val_one]; rw [hF1, hR1])
      map_mul' := fun g h => Units.ext (by
        simp only [Units.val_mk0, Units.val_mul]
        rw [hFm]
        exact sqrtNearOne_mul _ _ (hF g) (hF h) (hFm g h ▸ hF (g * h))) }
  refine ⟨s, ?_, fun g => (sqrtNearOne_spec _ (hF g)).1, fun g => ?_⟩
  · exact continuousOn_sqrtNearOne.comp_continuous (continuous_algHom_det_rep j W hW) (fun g => hF g)
  · have := (sqrtNearOne_spec _ (hF g)).2
    have h0 := norm_prime_Om_pos l
    have h1 := norm_prime_Om_lt_one l
    exact this
end FunctionFieldLFunctionRoots
end G
end PadicSections
