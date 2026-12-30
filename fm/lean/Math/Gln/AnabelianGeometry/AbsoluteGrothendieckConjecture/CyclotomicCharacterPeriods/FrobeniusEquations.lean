import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.SuccessiveApproximation

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

theorem exists_frobenius_eq_xi_mul (hB : cyclotomicWittMapValues p k) (hD : cyclotomicWittAdicComplete p k) (hA : artinSchreierTiltEquations p) (α : TiltIntegers p)
    (hα : α ≠ 0) : ∃ y : cyclotomicWittRing p k, cyclotomicWittFrobenius p k y = cyclotomicWittXi k α * y ∧ cyclotomicWittReduction p k y = α := by
  let T : cyclotomicWittRing p k →+ cyclotomicWittRing p k :=
    (cyclotomicWittFrobenius p k).toAddMonoidHom - AddMonoidHom.mulLeft (cyclotomicWittXi k α)
  have hTa : ∀ a : cyclotomicWittRing p k, T a = cyclotomicWittFrobenius p k a - cyclotomicWittXi k α * a := fun a => rfl
  have hT : ∀ a : cyclotomicWittRing p k, T (cyclotomicWittRootSubOne p k * a) = cyclotomicWittRootSubOne p k * T a := by
    intro a; rw [hTa, hTa, map_mul, cyclotomicWittFrobenius_rootSubOne hB]; ring
  have hred : ∀ x : TiltIntegers p, cyclotomicWittReduction p k (T (cyclotomicWittTeichmuller p k x)) = x ^ p - α ^ (p - 1) * x := by
    intro x; rw [hTa, map_sub, map_mul, hB.red_phi, hB.reduction_teichmuller₃, cyclotomicWittReduction_xi hB]
  obtain ⟨r, hr⟩ := surjective_of_reduction_surjective hD T hT
    (fun c => (hA.surj α c hα).imp fun x hx => by rw [hred]; exact hx) (-cyclotomicWittTeichmuller p k α)
  have h1 : T (cyclotomicWittTeichmuller p k α) = cyclotomicWittRootSubOne p k * cyclotomicWittTeichmuller p k α := by
    rw [hTa, hB.frobenius_teichmuller₈, cyclotomicWittXi, sub_mul, ← map_mul, ← pow_succ α (p - 1),
      Nat.sub_add_cancel hp.out.one_le]
    ring
  refine ⟨cyclotomicWittTeichmuller p k α + cyclotomicWittRootSubOne p k * r, ?_, ?_⟩
  · rw [← sub_eq_zero, ← hTa, map_add, hT, hr, h1]; ring
  · rw [map_add, map_mul, hB.reduction_teichmuller₃, reduction_rootSubOne_of_mapValues hB, zero_mul, add_zero]

theorem exists_aeval_mul_approx_of_frobenius_eq_xi_mul (hB : cyclotomicWittMapValues p k) (hD : cyclotomicWittAdicComplete p k) (hA : artinSchreierTiltEquations p) (α : TiltIntegers p)
    (y y' : cyclotomicWittRing p k) (hy : cyclotomicWittFrobenius p k y = cyclotomicWittXi k α * y) (hry : cyclotomicWittReduction p k y = α)
    (hy' : cyclotomicWittFrobenius p k y' = cyclotomicWittXi k α * y') (N : ℕ) :
    ∃ (P : ℤ[X]) (r : cyclotomicWittRing p k), y' = aeval (cyclotomicWittRoot p k) P * y + cyclotomicWittRootSubOne p k ^ N * r := by
  have key : ∀ N : ℕ, ∃ (P : ℤ[X]) (r : cyclotomicWittRing p k),
      y' = aeval (cyclotomicWittRoot p k) P * y + cyclotomicWittRootSubOne p k ^ N * r ∧ cyclotomicWittFrobenius p k r = cyclotomicWittXi k α * r := by
    intro N
    induction N with
    | zero => exact ⟨0, y', by simp, hy'⟩
    | succ N ih =>
      obtain ⟨P, r, hP, hr⟩ := ih
      obtain ⟨m, hm⟩ := hA.ker α (cyclotomicWittReduction p k r)
        (by rw [← hB.red_phi, hr, map_mul, cyclotomicWittReduction_xi hB])
      obtain ⟨r', hr'⟩ := hD.ker (r - (m : cyclotomicWittRing p k) * y)
        (by rw [map_sub, map_mul, map_natCast, hry, hm, sub_self])
      have hr2 : r = (m : cyclotomicWittRing p k) * y + cyclotomicWittRootSubOne p k * r' := sub_eq_iff_eq_add'.mp hr'
      refine ⟨P + C (m : ℤ) * (X - 1) ^ N, r', ?_, ?_⟩
      · simp only [map_add, map_mul, map_pow, map_sub, aeval_X, map_one, map_natCast]
        rw [← cyclotomicWittRootSubOne_eq, hP, hr2]
        ring
      · apply sub_eq_zero.mp (hD.nzd _ _)
        have h := hr
        rw [hr2, map_add, map_mul, map_mul, map_natCast, hy, cyclotomicWittFrobenius_rootSubOne hB] at h
        linear_combination h
  obtain ⟨P, r, h, -⟩ := key N
  exact ⟨P, r, h⟩

theorem exists_one_add_teichmuller_mul_eq_mul_frobenius (hB : cyclotomicWittMapValues p k) (hD : cyclotomicWittAdicComplete p k) (hA : artinSchreierTiltEquations p) (ϖ : TiltIntegers p)
    (a : cyclotomicWittRing p k) (hϖ : ‖untiltHom p ϖ‖ < 1) : ∃ b : cyclotomicWittRing p k,
    1 + cyclotomicWittTeichmuller p k ϖ * b = (1 + cyclotomicWittTeichmuller p k ϖ * a) * cyclotomicWittFrobenius p k (1 + cyclotomicWittTeichmuller p k ϖ * b) := by
  obtain ⟨u, hu⟩ : ∃ u : cyclotomicWittRing p k, u = cyclotomicWittTeichmuller p k ϖ := ⟨_, rfl⟩
  have hphu : cyclotomicWittFrobenius p k u = u ^ p := by rw [hu, hB.frobenius_teichmuller₈, map_pow]
  have hru : cyclotomicWittReduction p k u = ϖ := by rw [hu, hB.reduction_teichmuller₃]
  have hup : u ^ p = u * u ^ (p - 1) := by
    rw [← pow_succ' u (p - 1), Nat.sub_add_cancel hp.out.one_le]
  let T : cyclotomicWittRing p k →+ cyclotomicWittRing p k := AddMonoidHom.id _ -
    (AddMonoidHom.mulLeft ((1 + u * a) * u ^ (p - 1))).comp (cyclotomicWittFrobenius p k).toAddMonoidHom
  have hTa : ∀ b : cyclotomicWittRing p k, T b = b - (1 + u * a) * u ^ (p - 1) * cyclotomicWittFrobenius p k b := fun b => rfl
  have hT : ∀ b : cyclotomicWittRing p k, T (cyclotomicWittRootSubOne p k * b) = cyclotomicWittRootSubOne p k * T b := by
    intro b; rw [hTa, hTa, map_mul, cyclotomicWittFrobenius_rootSubOne hB]; ring
  have hred : ∀ x : TiltIntegers p, cyclotomicWittReduction p k (T (cyclotomicWittTeichmuller p k x)) =
      x - (1 + ϖ * cyclotomicWittReduction p k a) * ϖ ^ (p - 1) * x ^ p := by
    intro x
    rw [hTa]
    simp only [map_sub, map_mul, map_add, map_one, map_pow, hB.red_phi, hB.reduction_teichmuller₃, hru]
  have hsm : ‖untiltHom p ((1 + ϖ * cyclotomicWittReduction p k a) * ϖ ^ (p - 1))‖ < 1 := by
    rw [map_mul, map_pow, norm_mul, norm_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_right (untiltHom_le _) (by positivity)
      (pow_lt_one₀ (norm_nonneg _) hϖ (Nat.sub_pos_of_lt hp.out.one_lt).ne')
  obtain ⟨b, hb⟩ := surjective_of_reduction_surjective hD T hT
    (fun d => (hA.small _ d hsm).imp fun x hx => by rw [hred]; exact hx) a
  rw [hTa] at hb
  refine ⟨b, ?_⟩
  rw [← hu, map_add, map_one, map_mul, hphu, hup]
  linear_combination u * hb

theorem cyclotomicWittFrobenius_bijective (hB : cyclotomicWittMapValues p k) (hD : cyclotomicWittAdicComplete p k) : Function.Bijective (cyclotomicWittFrobenius p k) := by
  have hT : ∀ a : cyclotomicWittRing p k, (cyclotomicWittFrobenius p k).toAddMonoidHom (cyclotomicWittRootSubOne p k * a) =
      cyclotomicWittRootSubOne p k * (cyclotomicWittFrobenius p k).toAddMonoidHom a := by
    intro a
    change cyclotomicWittFrobenius p k (cyclotomicWittRootSubOne p k * a) = cyclotomicWittRootSubOne p k * cyclotomicWittFrobenius p k a
    rw [map_mul, cyclotomicWittFrobenius_rootSubOne hB]
  refine ⟨injective_of_reduction_injective hD _ hT fun a h => ?_, surjective_of_reduction_surjective hD _ hT fun x => ?_⟩
  · change cyclotomicWittReduction p k (cyclotomicWittFrobenius p k a) = 0 at h
    rw [hB.red_phi] at h
    exact (pow_eq_zero_iff hp.out.ne_zero).mp h
  · obtain ⟨y, hy⟩ := (PerfectRing.bijective_frobenius (R := TiltIntegers p) (p := p)).2 x
    refine ⟨y, ?_⟩
    change cyclotomicWittReduction p k (cyclotomicWittFrobenius p k (cyclotomicWittTeichmuller p k y)) = x
    rw [hB.red_phi, hB.reduction_teichmuller₃]
    exact hy

theorem frobeniusEquationSolutions_of_artinSchreier (hB : cyclotomicWittMapValues p k) (hD : cyclotomicWittAdicComplete p k) (hA : artinSchreierTiltEquations p) : frobeniusEquationSolutions p k where
  ex := exists_frobenius_eq_xi_mul hB hD hA
  rank := fun α y y' hy hry hy' N => exists_aeval_mul_approx_of_frobenius_eq_xi_mul hB hD hA α y y' hy hry hy' N
  prod := fun ϖ a hϖ => exists_one_add_teichmuller_mul_eq_mul_frobenius hB hD hA ϖ a hϖ
  bij := cyclotomicWittFrobenius_bijective hB hD

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
