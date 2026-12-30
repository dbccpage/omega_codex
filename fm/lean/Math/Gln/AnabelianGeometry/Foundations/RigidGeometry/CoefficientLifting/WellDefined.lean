import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.ClassOfPower
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.ApproximateSums
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section
variable {r : ℕ} {O S K S' K' : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] [NormedCommRing S'] [NormedCommRing K'] {D : PolarGapData r O}
  {C : PolarGapLaurentChart D S K} {C' : PolarGapLaurentChart D S' K'} {s : S → S'} {ρ : ℝ}

theorem norm_sub_one_le_of_isCoeffLift_one (hy : IsCompatibleApproximateHom C C' s ρ) {w : K'} (h : IsCoeffLift C C' s ρ 1 w) : ‖w - 1‖ ≤ ρ := by
  have : IsUltrametricDist S' := C'.ul.1
  obtain ⟨hρ0, hρ1, hN, -⟩ := hy
  refine boundedLaurent_norm_le_of_coeff C'.toLr hρ0.le fun j i => ?_
  have hw := h j i
  rw [boundedLaurent_coeff_one₂] at hw
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, boundedLaurent_coeff_one₂]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte] at hw ⊢
    have : C'.co w j 0 - 1 = (C'.co w j 0 - s 1) + (s 1 - 1) := by ring
    rw [this]; exact ultrametric_norm_add_le₅ hw hN.1
  · simp only [hi, ↓reduceIte, sub_zero] at hw ⊢
    have : C'.co w j i = (C'.co w j i - s 0) + s 0 := by ring
    rw [this]; exact ultrametric_norm_add_le₅ hw (approximateHom_norm_zero_le hN hρ0.le)

theorem isCoeffLift_one (hy : IsCompatibleApproximateHom C C' s ρ) : IsCoeffLift C C' s ρ 1 1 := by
  intro j i
  rw [boundedLaurent_coeff_one₂, boundedLaurent_coeff_one₂]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]; rw [norm_sub_rev]; exact hy.2.2.1.1
  · simp only [hi, ↓reduceIte, zero_sub, norm_neg]; exact approximateHom_norm_zero_le hy.2.2.1 hy.1.le

theorem oneUnit_of_isCoeffLift (hy : IsCompatibleApproximateHom C C' s ρ) {u : K} {u' : K'} (hu : U1 u) (h : IsCoeffLift C C' s ρ u u') : U1 u' :=
  lt_of_le_of_lt (norm_sub_one_le_max_of_isCoeffLift hy hu h) (max_lt hu hy.2.1)

theorem norm_sub_pow_le_of_isCoeffLift_pow (hy : IsCompatibleApproximateHom C C' s ρ) {u : K} {u' : K'} (hu : ‖u‖ ≤ 1) (h : IsCoeffLift C C' s ρ u u') :
    ∀ (k : ℕ) (w : K'), IsCoeffLift C C' s ρ (u ^ k) w → ‖w - u' ^ k‖ ≤ ρ := by
  have : IsUltrametricDist K' := C'.um.1
  have hu' := norm_le_one_of_isCoeffLift hy hu h
  intro k
  induction k with
  | zero => intro w hw; rw [pow_zero] at hw ⊢; exact norm_sub_one_le_of_isCoeffLift_one hy hw
  | succ k ih =>
    intro w hw
    have hk := norm_pow_le_one_of_norm_le_one₅ C.toCe hu k
    obtain ⟨m, hm, -⟩ := existsCoeffLift_holds r O S K S' K' D C C' s ρ hy (u ^ k) hk
    have e1 := ih m hm
    rw [pow_succ] at hw
    have e2 := coeffLiftMultiplicative_holds r O S K S' K' D C C' s ρ hy (u ^ k) u m u' w hk hu hm h hw
    have : w - u' ^ (k + 1) = (w - m * u') + (m - u' ^ k) * u' := by ring
    rw [this]
    exact ultrametric_norm_add_le₅ e2 ((norm_mul_le _ _).trans (by nlinarith [norm_nonneg (m - u' ^ k), norm_nonneg u', hy.1.le]))

theorem class_lift_mul_sub_add_mem (hN1 : N1) (hy : IsCompatibleApproximateHom C C' s ρ) {u v : K} {u' v' w' : K'} (hu : U1 u) (hv : U1 v)
    (hu' : IsCoeffLift C C' s ρ u u') (hv' : IsCoeffLift C C' s ρ v v') (hw : IsCoeffLift C C' s ρ (u * v) w') :
    C'.toCe.cl w' - (C'.toCe.cl u' + C'.toCe.cl v') ∈ C'.toCe.G ρ := by
  have e := coeffLiftMultiplicative_holds r O S K S' K' D C C' s ρ hy u v u' v' w' (oneUnit_norm_le_one C.toCe hu)
    (oneUnit_norm_le_one C.toCe hv) hu' hv' hw
  have U1u' := oneUnit_of_isCoeffLift hy hu hu'
  have U1v' := oneUnit_of_isCoeffLift hy hv hv'
  have hnear := oneUnit_and_class_sub_mem_of_near hN1 C'.toCe (oneUnit_mul_oneUnit C'.toCe U1u' U1v') hy.2.1 e
  rw [← ((hN1 K' C'.toCe).2.1 u' v' (isUnit_and_exists_inv_of_oneUnit hN1 C'.toCe U1u').1 (isUnit_and_exists_inv_of_oneUnit hN1 C'.toCe U1v').1).1]
  exact hnear.2

theorem class_lift_sub_mem_of_class_eq (hN1 : N1) (hy : IsCompatibleApproximateHom C C' s ρ) {u1 u2 : K} {u1' u2' : K'} (h1 : U1 u1) (h2 : U1 u2)
    (he : C.toCe.cl u1 = C.toCe.cl u2) (a1 : IsCoeffLift C C' s ρ u1 u1') (a2 : IsCoeffLift C C' s ρ u2 u2') :
    C'.toCe.cl u1' - C'.toCe.cl u2' ∈ C'.toCe.G ρ := by
  have : IsUltrametricDist K' := C'.um.1
  obtain ⟨a, haA, b, hbB, ha, hb, hu⟩ := ((hN1 K C.toCe).2.1 u1 u2 (isUnit_and_exists_inv_of_oneUnit hN1 C.toCe h1).1
    (isUnit_and_exists_inv_of_oneUnit hN1 C.toCe h2).1).2.1 he
  obtain ⟨a', ha'A, ha'⟩ := coeffLiftInSubring_holds r O S K S' K' D C C' s ρ hy a haA (oneUnit_norm_le_one C.toCe ha)
  obtain ⟨b', hb', hbpo⟩ := existsCoeffLift_holds r O S K S' K' D C C' s ρ hy b (oneUnit_norm_le_one C.toCe hb)
  have hb'B : b' ∈ C'.B := (C'.ft b').2.1.2 (hbpo ((C.ft b).2.1.1 hbB))
  have hm := oneUnit_mul_oneUnit C.toCe h2 ha
  obtain ⟨m, hm', -⟩ := existsCoeffLift_holds r O S K S' K' D C C' s ρ hy (u2 * a) (oneUnit_norm_le_one C.toCe hm)
  have e1 := coeffLiftMultiplicative_holds r O S K S' K' D C C' s ρ hy u2 a u2' a' m (oneUnit_norm_le_one C.toCe h2)
    (oneUnit_norm_le_one C.toCe ha) a2 ha' hm'
  have a1' : IsCoeffLift C C' s ρ (u2 * a * b) u1' := by rw [← hu]; exact a1
  have e2 := coeffLiftMultiplicative_holds r O S K S' K' D C C' s ρ hy (u2 * a) b m b' u1' (oneUnit_norm_le_one C.toCe hm)
    (oneUnit_norm_le_one C.toCe hb) hm' hb' a1'
  have Ua' := oneUnit_of_isCoeffLift hy ha ha'
  have Ub' := oneUnit_of_isCoeffLift hy hb hb'
  have Uu2' := oneUnit_of_isCoeffLift hy h2 a2
  have hb'1 := oneUnit_norm_le_one C'.toCe Ub'
  have e3 : ‖u1' - u2' * a' * b'‖ ≤ ρ := by
    have : u1' - u2' * a' * b' = (u1' - m * b') + (m - u2' * a') * b' := by ring
    rw [this]
    exact ultrametric_norm_add_le₅ e2 ((norm_mul_le _ _).trans (by nlinarith [norm_nonneg (m - u2' * a'), norm_nonneg b', hy.1.le]))
  have Um := oneUnit_mul_oneUnit C'.toCe Uu2' Ua'
  have hv := oneUnit_mul_oneUnit C'.toCe Um Ub'
  have hn := (oneUnit_and_class_sub_mem_of_near hN1 C'.toCe hv hy.2.1 e3).2
  have hcl : C'.toCe.cl (u2' * a' * b') = C'.toCe.cl u2' := by
    rw [((hN1 K' C'.toCe).2.1 _ _ (isUnit_and_exists_inv_of_oneUnit hN1 C'.toCe Um).1 (isUnit_and_exists_inv_of_oneUnit hN1 C'.toCe Ub').1).1,
      ((hN1 K' C'.toCe).2.1 _ _ (isUnit_and_exists_inv_of_oneUnit hN1 C'.toCe Uu2').1 (isUnit_and_exists_inv_of_oneUnit hN1 C'.toCe Ua').1).1,
      class_eq_zero_of_mem_A_or_B hN1 C'.toCe Ua' (Or.inl ha'A), class_eq_zero_of_mem_A_or_B hN1 C'.toCe Ub' (Or.inr hb'B), add_zero, add_zero]
  rwa [hcl] at hn
end
end PadicSections.G.LocalCurveModels
