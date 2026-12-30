import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial Filter

theorem rootSpanAbsoluteValueBound_of_monicRootBound (bnd : HilbertianFields.MonicRootAbsoluteValueBound) (nar : HilbertianFields.NonarchimedeanOfTwoLeOne) : HilbertianFields.RootSpanAbsoluteValueBound := by
  intro I K V _ U t g v hv Δ hΔ
  classical
  have le1 : ∀ a : K, ∀ᶠ p in cofinite, v p a ≤ 1 := fun a => by
    by_cases a0 : a = 0
    · exact Eventually.of_forall fun p => by rw [a0, map_zero]; exact zero_le_one
    · exact (eventually_cofinite.2 (hv a a0)).mono fun p h => le_of_eq h
  have na : ∀ᶠ p in cofinite, IsNonarchimedean (v p) := (le1 2).mono fun p h => nar K (v p) h
  have pos : ∀ p j, 0 ≤ max 1 (v p (t j)) ^ g := fun p j => pow_nonneg (zero_le_one.trans (le_max_left _ _)) g
  suffices H : ∃ B : V → ℝ, (∀ᶠ p in cofinite, B p = 1) ∧ (∀ p, 1 ≤ B p) ∧
      ∀ᶠ j in U, ∀ p, v p (Δ j) ≤ B p * max 1 (v p (t j)) ^ g from
    H.imp fun B h => ⟨eventually_cofinite.1 h.1, h.2⟩
  induction hΔ using Submodule.span_induction with
  | mem ξ hξ =>
    obtain ⟨h, hm, hd, hr⟩ := hξ
    choose B h1 h2 using fun p => bnd K (v p) h g hm hd
    have co : ∀ᶠ p in cofinite, ∀ i ∈ h.support, ∀ j ∈ (h.coeff i).support, v p ((h.coeff i).coeff j) ≤ 1 :=
      (eventually_all_finset _).2 fun i _ => (eventually_all_finset _).2 fun j _ => le1 _
    refine ⟨fun p => max 1 (B p), (na.and co).mono fun p hp => ?_, fun p => le_max_left _ _,
      hr.mono fun j hj p => (h1 p _ _ hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pos p j))⟩
    beta_reduce
    rw [h2 p hp.1 fun i j => ?_, max_self]
    by_cases h0 : (h.coeff i).coeff j = 0
    · rw [h0, map_zero]; exact zero_le_one
    · exact hp.2 i (mem_support_iff.2 fun e => h0 (by rw [e, coeff_zero])) j (mem_support_iff.2 h0)
  | zero =>
    exact ⟨fun _ => 1, Eventually.of_forall fun _ => rfl, fun _ => le_rfl, Eventually.of_forall fun j p => by
      rw [Pi.zero_apply, map_zero, one_mul]; exact pos p j⟩
  | add x y _ _ hx hy =>
    obtain ⟨A, a1, a2, a3⟩ := hx
    obtain ⟨B, b1, b2, b3⟩ := hy
    refine ⟨fun p => if IsNonarchimedean (v p) then max (A p) (B p) else A p + B p,
      (na.and (a1.and b1)).mono fun p hp => by simp [hp.1, hp.2.1, hp.2.2], fun p => ?_,
      (a3.and b3).mono fun j hj p => ?_⟩
    · beta_reduce
      split_ifs
      · exact (a2 p).trans (le_max_left _ _)
      · linarith [a2 p, b2 p]
    · beta_reduce
      rw [Pi.add_apply]
      split_ifs with h
      · exact (h _ _).trans (max_le ((hj.1 p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pos p j)))
          ((hj.2 p).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pos p j))))
      · rw [add_mul]
        exact ((v p).add_le _ _).trans (add_le_add (hj.1 p) (hj.2 p))
  | smul c x _ hx =>
    obtain ⟨A, a1, a2, a3⟩ := hx
    refine ⟨fun p => max 1 (v p c) * A p, ((le1 c).and a1).mono fun p hp => ?_,
      fun p => one_le_mul_of_one_le_of_one_le (le_max_left _ _) (a2 p), a3.mono fun j hj p => ?_⟩
    · beta_reduce
      rw [max_eq_left hp.1, hp.2, one_mul]
    · beta_reduce
      rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
      exact mul_le_mul (le_max_right _ _) (hj p) ((v p).nonneg _) (zero_le_one.trans (le_max_left _ _))

end HilbertianFields.HilbertianProofs
