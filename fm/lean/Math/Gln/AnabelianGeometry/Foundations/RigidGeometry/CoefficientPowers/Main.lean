import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientPowers.ApproximateHomomorphism
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientPowers.RootLift
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem LtL_W3_holds (hN1 : N1) (hN2 : N2) : W3 := by
  intro l r f O S K _ _ _ D C ρ ψ hl hS hlρ hρ0 hρ1 hcomp hLf
  have : IsUltrametricDist S := C.ul.1
  have hq : l ^ f ≠ 0 := (pow_pos hl.pos f).ne'
  have hNh : IsApproximateHom (fun x : S => x ^ l ^ f) ρ := isApproximateHom_pow_prime_pow hl hρ0.le hlρ
  have hy : IsCompatibleApproximateHom C C (· ^ l ^ f) ρ := ⟨hρ0, hρ1, hNh, hcomp⟩
  have hlK : ‖(l : K)‖ < 1 := lt_of_le_of_lt (boundedLaurent_norm_natCast_le C.toLr hlρ) hρ1
  have hR := (lift_iff_forall_isClassLift ψ).1 hLf
  set ρ' : ℝ := ρ ^ (((l ^ f : ℕ) : ℝ)⁻¹) with hρ'd
  have hρ'0 : 0 < ρ' := Real.rpow_pos_of_pos hρ0 _
  have hρ'q : ρ' ^ (l ^ f) = ρ := Real.rpow_inv_natCast_pow hρ0.le hq
  have hρ'1 : ρ' < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ h (n := l ^ f)
    linarith
  have Obj37 : ∀ z : K, ‖z‖ < 1 → U1 (1 + z) := fun z hz => by
    show ‖1 + z - 1‖ < 1; rwa [add_sub_cancel_left]
  have nf : ∀ {t : ℝ}, 0 ≤ t → ∀ g ∈ C.toCe.G t,
      ∃ z, C.h z = z ∧ ‖z‖ < 1 ∧ ‖z‖ ≤ t ∧ g = C.toCe.cl (1 + z) :=
    fun ht g hg => (((hN1 K C.toCe).2.2 _ ht).1 g).1 hg
  have gt : ∀ Z : K, C.h Z = Z → ‖Z‖ < 1 → C.toCe.cl (1 + Z) ∈ C.toCe.G ρ → ‖Z‖ ≤ ρ := by
    intro Z hZ hZ1 hm
    have h0 := (((hN1 K C.toCe).2.2 ρ hρ0.le).2 Z 0 hZ (map_zero _) hZ1 (by simp)).1
    have h1 : C.toCe.cl (1 + (0 : K)) = 0 := by
      rw [add_zero]
      exact class_eq_zero_of_mem_A_or_B hN1 C.toCe (by show ‖(1 : K) - 1‖ < 1; simp) (Or.inl C.A.one_mem)
    rw [h1, sub_zero, sub_zero] at h0
    exact h0 hm
  have key : ∀ z Z : K, C.h z = z → ‖z‖ < 1 → (∀ j i, C.co Z j i = C.co z j i ^ l ^ f) →
      IsClassLift C C (· ^ l ^ f) ρ (C.toCe.cl (1 + z)) (C.toCe.cl (1 + Z)) := by
    intro z Z hz hz1 hZ
    exact isClassLift_of_isCoeffLift hN1 hy (Obj37 z hz1) rfl (isCoeffLift_pow_one_add C hq hρ0.le hz hZ) (by rw [sub_self]; exact zero_mem _)
  have hGmono : C.toCe.G ρ' ≤ C.toCe.G 1 :=
    AddSubgroup.closure_mono (Set.image_mono fun u hu => ⟨hu.1, hu.2.trans hρ'1.le⟩)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hsmall : ∀ n, C.toCe.at x n ∈ C.toCe.G ρ' := by
      intro n
      obtain ⟨z, hz, hz1, -, he⟩ := nf zero_le_one _ (x.1 n).2
      obtain ⟨Z, hZ, hZz⟩ := exists_coeff_eq_pow_norm_le C hq hz1
      have h1 := hR x n
      rw [hx] at h1
      have h2 := h1 (1 + z) (1 + Z) (Obj37 z hz1) he.symm (isCoeffLift_pow_one_add C hq hρ0.le hz hZ)
      have h0 : C.toCe.at (0 : C.toCe.Z l) n = 0 := rfl
      rw [h0, sub_zero] at h2
      have h3 := gt Z (h_eq_self_of_coeff_eq_pow C hq hz hZ) (lt_of_le_of_lt hZz hz1) h2
      have hzl := norm_le_of_coeff_eq_pow C hq hZ hρ'0.le (by rwa [hρ'q])
      have he' : C.toCe.at x n = C.toCe.cl (1 + z) := he
      rw [he']; exact class_mem_of_norm_sub_one_le C.toCe (Obj37 z hz1) (by rwa [add_sub_cancel_left])
    obtain ⟨y0, -, hu0⟩ := hN2 l K C.toCe ρ' (fun _ => 0) hl hlK hρ'0.le hρ'1
      (fun n => ⟨zero_mem _, by rw [smul_zero, sub_zero]; exact zero_mem _⟩)
    exact (hu0 x (fun n => by rw [sub_zero]; exact hsmall n)).trans
      (hu0 0 (fun n => by rw [sub_zero]; exact zero_mem _)).symm
  · intro y
    choose w hw hw1 hw2 hwe using fun n => nf zero_le_one _ (y.1 n).2
    choose z hz hz1 hzw using fun n => exists_coeff_root_of_norm_lt_one C hq (hw n) (hw1 n)
    let X : ℕ → C.toCe.Q := fun n => C.toCe.cl (1 + z n)
    have hX1 : ∀ n, X n ∈ C.toCe.G 1 := fun n =>
      class_mem_of_norm_sub_one_le C.toCe (Obj37 _ (hz1 n)) (by rw [add_sub_cancel_left]; exact (hz1 n).le)
    have RX : ∀ n, IsClassLift C C (· ^ l ^ f) ρ (X n) (C.toCe.at y n) := by
      intro n
      have h1 := key (z n) (w n) (hz n) (hz1 n) (hzw n)
      rwa [← hwe n] at h1
    have hsys : ∀ n, X n ∈ C.toCe.G 1 ∧ l • X (n + 1) - X n ∈ C.toCe.G ρ' := by
      intro n
      refine ⟨hX1 n, ?_⟩
      have hd1 : l • X (n + 1) - X n ∈ C.toCe.G 1 := sub_mem (AddSubgroup.nsmul_mem _ (hX1 (n + 1)) l) (hX1 n)
      obtain ⟨e, he, he1, -, hde⟩ := nf zero_le_one _ hd1
      obtain ⟨E, hE, hEe⟩ := exists_coeff_eq_pow_norm_le C hq he1
      have r1 := key e E he he1 hE
      rw [← hde] at r1
      have r2 := liftRelation_add hN1 hy hd1 (hX1 n) r1 (RX n)
      rw [sub_add_cancel] at r2
      have r3 := isClassLift_nsmul hN1 hy (hX1 (n + 1)) (RX (n + 1)) l
      rw [nsmul_at_succ y n] at r3
      have h4 := sub_mem_of_isClassLift hN1 hy (AddSubgroup.nsmul_mem _ (hX1 (n + 1)) l) r2 r3
      rw [add_sub_cancel_right] at h4
      have h5 := gt E (h_eq_self_of_coeff_eq_pow C hq he hE) (lt_of_le_of_lt hEe he1) h4
      have h6 := norm_le_of_coeff_eq_pow C hq hE hρ'0.le (by rwa [hρ'q])
      rw [hde]; exact class_mem_of_norm_sub_one_le C.toCe (Obj37 e he1) (by rwa [add_sub_cancel_left])
    obtain ⟨x, hx1, -⟩ := hN2 l K C.toCe ρ' X hl hlK hρ'0.le hρ'1 hsys
    refine ⟨x, ?_⟩
    have Rx : ∀ n, IsClassLift C C (· ^ l ^ f) ρ (C.toCe.at x n) (C.toCe.at y n) := by
      intro n
      have hg1 : C.toCe.at x n - X n ∈ C.toCe.G 1 := hGmono (hx1 n)
      obtain ⟨e, he, he1, he2, hge⟩ := nf hρ'0.le _ (hx1 n)
      obtain ⟨E, hE, hEe⟩ := exists_coeff_eq_pow_norm_le C hq he1
      have r1 := key e E he he1 hE
      rw [← hge] at r1
      have hEs : ‖E‖ ≤ ρ := by
        rw [← hρ'q]
        refine boundedLaurent_norm_le_of_coeff C.toLr (pow_nonneg hρ'0.le _) fun j i => ?_
        rw [hE j i, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((boundedLaurent_norm_coeff_le C.toLr e j i).trans he2) _
      have r1' := isClassLift_of_sub_mem r1 (show C.toCe.cl (1 + E) - 0 ∈ C.toCe.G ρ by
        rw [sub_zero]; exact class_mem_of_norm_sub_one_le C.toCe (Obj37 E (lt_of_le_of_lt hEe he1)) (by rwa [add_sub_cancel_left]))
      have r2 := liftRelation_add hN1 hy (hX1 n) hg1 (RX n) r1'
      rwa [add_sub_cancel, add_zero] at r2
    obtain ⟨y0, -, hu0⟩ := hN2 l K C.toCe ρ (fun n => C.toCe.at y n) hl hlK hρ0.le hρ1
      (fun n => ⟨(y.1 n).2, by rw [nsmul_at_succ y n, sub_self]; exact zero_mem _⟩)
    exact (hu0 (ψ x) fun n => sub_mem_of_isClassLift hN1 hy (x.1 n).2 (hR x n) (Rx n)).trans
      (hu0 y fun n => by rw [sub_self]; exact zero_mem _).symm
end PadicSections.G.LocalCurveModels
