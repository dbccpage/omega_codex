import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.NearIdentityAutomorphisms.GaussFieldPerturbation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.NearIdentityAutomorphisms.EulerLemma

noncomputable section

namespace AbsoluteGrothendieck.W80.NearIdentityAutomorphisms

open Polynomial AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC]

theorem norm_perturbed_eval_sub_aeval_le {K : Subfield CC} (ψ : K →+* CC) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hψ : ∀ a, ‖ψ a - a‖ ≤ η * ‖(a : CC)‖) {x r : CC} (hx : ‖x‖ ≤ 1) (hr : ‖r - x‖ ≤ η) (q : K[X])
    (hq : ∀ i, ‖((q.coeff i : K) : CC)‖ ≤ 1) : ‖eval₂ ψ r q - aeval x q‖ ≤ η := by
  rw [aeval_def, eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i _ => ?_
  have h2 : ‖ψ (q.coeff i) - (q.coeff i : K)‖ ≤ η :=
    (hψ _).trans (mul_le_of_le_one_right h0 (hq i))
  refine ultrametric_norm_mul_sub_mul_le₂ ?_ (norm_le_one_of_near_unit_ball h1 (hq i) h2) h2 (ultrametric_norm_pow_sub_pow_le₂ h0 hx (norm_le_one_of_near_unit_ball h1 hx hr) hr i)
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx

theorem norm_derivative_minpoly_coeff_le_one (S : gaussFieldSetting p CC) (i : ℕ) :
    ‖(((derivative (minpoly S.FF0 S.x)).coeff i : S.FF0) : CC)‖ ≤ 1 := by
  rw [coeff_derivative]
  push_cast
  rw [norm_mul]
  refine mul_le_one₀ (min_coeff S _) (norm_nonneg _) ?_
  exact_mod_cast IsUltrametricDist.norm_natCast_le_one CC (i + 1)

theorem exists_near_root_of_perturbed_minpoly (S : gaussFieldSetting p CC) (ψ : S.FF0 →+* CC) {la : ℝ} (h0 : 0 ≤ la)
    (hl : la < ‖S.de‖ ^ 2) (hψ : ∀ a, ‖ψ a - a‖ ≤ la * ‖(a : CC)‖ ∧ ψ a ∈ S.FF) :
    ∃ r ∈ S.FF, eval₂ ψ r (minpoly S.FF0 S.x) = 0 ∧ ‖r - S.x‖ ≤ la / ‖S.de‖ := by
  have hd1 := gaussFieldSetting_norm_de_le_one S
  have hd0 : 0 < ‖S.de‖ := norm_pos_iff.2 (de_ne_zero_of_charZero S)
  have hld : la < ‖S.de‖ := hl.trans_le (by nlinarith)
  have hl1 : la ≤ 1 := hld.le.trans hd1
  have hx := norm_x_le_one S
  have hxx : ‖S.x - S.x‖ ≤ la := by simpa using h0
  have e1 := norm_perturbed_eval_sub_aeval_le ψ h0 hl1 (fun a => (hψ a).1) hx hxx _ (min_coeff S)
  have e2 := norm_perturbed_eval_sub_aeval_le ψ h0 hl1 (fun a => (hψ a).1) hx hxx _ (norm_derivative_minpoly_coeff_le_one S)
  rw [minpoly.aeval, sub_zero, ← eval_map] at e1
  rw [← de_eq_aeval_derivative_minpoly, ← eval_map, ← derivative_map] at e2
  have e3 : ‖(derivative ((minpoly S.FF0 S.x).map ψ)).eval S.x‖ = ‖S.de‖ := by
    have := norm_add_eq_left_of_norm_lt (e2.trans_lt hld)
    rwa [add_sub_cancel] at this
  obtain ⟨r, h1, h2, h3⟩ := exists_root_newton_of_norm_lt_sq ((minpoly S.FF0 S.x).map ψ) (fun n => by
      rw [coeff_map]
      exact norm_le_one_of_near_unit_ball hl1 (min_coeff S n)
        ((hψ _).1.trans (mul_le_of_le_one_right h0 (min_coeff S n))))
    S.x hx (by rw [e3]; exact e1.trans_lt hl) S.FF (fun n => by rw [coeff_map]; exact (hψ _).2)
    (generator_x_mem_FF S)
  rw [(isClosed_FF S).closure_eq] at h3
  rw [e3] at h2
  exact ⟨r, h3, by rw [← eval_map]; exact h1, h2.trans (div_le_div_of_nonneg_right e1 hd0.le)⟩

theorem gaussField_aeval_mem (S : gaussFieldSetting p CC) (q : S.FF0[X]) : aeval S.x q ∈ S.FF := by
  rw [aeval_def, eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (mem_FF_of_mem_FF0 S _ (q.coeff i).2) (pow_mem (generator_x_mem_FF S) i)

theorem exists_ringHom_extending_at_root (S : gaussFieldSetting p CC) (ψ : S.FF0 →+* CC) (hψ : ∀ a, ψ a ∈ S.FF) (r : CC)
    (hr : r ∈ S.FF) (h : eval₂ ψ r (minpoly S.FF0 S.x) = 0) :
    ∃ φ : S.FF →+* S.FF, ∀ (q : S.FF0[X]) (f : S.FF), (f : CC) = aeval S.x q →
      (φ f : CC) = eval₂ ψ r q := by
  let π : S.FF0[X] →+* S.FF := (aeval S.x : S.FF0[X] →ₐ[S.FF0] CC).toRingHom.codRestrict _
    (gaussField_aeval_mem S)
  let j : S.FF0[X] →+* S.FF := (eval₂RingHom ψ r).codRestrict _ fun q => by
    rw [coe_eval₂RingHom, eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hψ _) (pow_mem hr i)
  have hπ : Function.Surjective π := by
    rintro ⟨f, hf⟩
    obtain ⟨P, hP, rfl⟩ := exists_polynomial_eval_x_of_mem_FF S f hf
    have hl : P ∈ Polynomial.lifts (algebraMap S.FF0 CC) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n; exact ⟨⟨P.coeff n, hP n⟩, rfl⟩
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts P).1 hl
    refine ⟨q, Subtype.ext ?_⟩
    change aeval S.x q = P.eval S.x
    rw [← hq, eval_map, aeval_def]
  have hk : RingHom.ker π ≤ RingHom.ker j := by
    intro q hq
    have h1 : aeval S.x q = 0 := congrArg Subtype.val (RingHom.mem_ker.1 hq)
    obtain ⟨u, rfl⟩ := minpoly.dvd S.FF0 S.x h1
    refine RingHom.mem_ker.2 (Subtype.ext ?_)
    change eval₂ ψ r _ = 0
    rw [eval₂_mul, h, zero_mul]
  refine ⟨π.liftOfSurjective hπ ⟨j, hk⟩, fun q f hf => ?_⟩
  have he : f = π q := Subtype.ext hf
  rw [he, RingHom.liftOfSurjective_comp_apply π hπ ⟨j, hk⟩ q]
  rfl

end AbsoluteGrothendieck.W80.NearIdentityAutomorphisms
