import Gln.GaussianModel.FormsAsCovers.SheafTests.SumOverPatches

namespace FormsAsCovers.Boundary.Good
open FormsAsCovers.Tests Filter
variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k m : ℕ} {Y : Space P} {A : Atlas Y k Λ ι L} (N : A.Net) {H : P → ℝ}

theorem exists_small (h : N.Bounded H m) (C : ℕ) : ∃ d : ℕ, ∃ E ≥ 0, ∀ {S B D c f K ε}, A.Admits S B c → Y.ConvexOn {p | 0 < B p} (-B) → N.Rapid S f →
    0 < K → N.Decays f (2 * d) (K ^ 2) → 0 < ε → D ∈ Y.Div → (∀ i p, 0 < D p → 0 < (A.patch i).e p → |f (A.point i p)| ≤ ε ^ 2) →
    ∀ᶠ T in Y.rich, T.C = C → ∀ (R a : ℝ) χ, 1 ≤ R → R • T.H - H ∈ T.Nef → T.IsTest (T.LiesOn B) a χ →
      ∀ M, T.LiesOn B M → T.LiesOn D M → |N.test T f B χ M| ≤ E * R ^ d * (ε * K) * a * T.mass M := by
  obtain ⟨d, E, bound⟩ := N.exists_bound h C
  refine ⟨d, |E|, abs_nonneg _, fun {S B D c f K ε} admits cv rapid hK decays hε div small => ?_⟩
  have pos := pow_pos hε 2
  set g : L → ℝ := fun x => max (-ε ^ 2) (min (ε ^ 2) (f x))
  have le (x) : |g x| ≤ ε ^ 2 ∧ |g x| ≤ |f x| ∧ |f x - g x| ≤ |f x| := by grind
  have smooth : g ∈ A.smooth := fun i => have ⟨w, e⟩ := rapid.smooth i
    ⟨.mk _ ((w.lipschitz.const_min (ε ^ 2)).const_max (-ε ^ 2)), fun p q => by simp [g, e p q]⟩
  have part {g} (s : g ∈ A.smooth) (l : ∀ x, |g x| ≤ |f x|) : N.Rapid S g := ⟨s, fun x ne => rapid.support (abs_pos.1 ((abs_pos.2 ne).trans_le (l x))),
    fun d => (rapid.decays d).imp fun _ h => ⟨h.1, fun j x m => (l x).trans (h.2 j x m)⟩⟩
  have a := part smooth (le · |>.2.1)
  have b := part (sub_mem rapid.smooth smooth) (le · |>.2.2)
  have quick : N.Decays g d (ε * K) := ⟨by positivity, fun j x m => le_of_sq_le_sq (by
    rw [sq]; exact (mul_le_mul (le x).1 ((le x).2.1.trans (decays.2 j x m)) (abs_nonneg _) pos.le).trans_eq (by rw [pow_mul']; field_simp)) (by positivity)⟩
  filter_upwards [bound admits cv smooth a.support quick, N.linear h admits cv a b 1 1,
    N.vanishes admits b.smooth b.support div le_rfl fun i p x y _ ne => (ne (by have := small i p x y; rw [Pi.sub_apply]; grind)).elim]
    with T bound linear zero const R a χ one nef test M on lies
  have := linear a χ test M on
  rw [one_smul, one_smul, add_sub_cancel, zero a χ test M on lies, mul_zero, add_zero, one_mul] at this
  have := test.nonneg
  have := T.mass_nonneg M
  grw [‹N.test T f B χ M = _›, (bound const R a χ one nef test).2.le on, ← le_abs_self E]

end FormsAsCovers.Boundary.Good
