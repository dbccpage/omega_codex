import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.IntermediateStatements

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 AbsoluteGrothendieck.HodgeTateRankTwoLattice.FontaineTheta₂ WittVector Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

theorem ringHom_map_eval_cyclotomic {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (x : R) :
    f ((cyclotomic n R).eval x) = (cyclotomic n S).eval (f x) := by
  rw [← eval₂_hom, ← eval_map, map_cyclotomic]

theorem ringHom_map_eval_derivative_cyclotomic {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (x : R) :
    f ((derivative (cyclotomic n R)).eval x) = (derivative (cyclotomic n S)).eval (f x) := by
  rw [← eval₂_hom, ← eval_map, ← derivative_map, map_cyclotomic]

theorem wittTheta_teichmuller_eq_untilt (hB : cyclotomicWittMapValues p k) (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1)))
    (x : TiltIntegers p) : fontaineThetaComplexPadic p (teichmuller p x) = untiltHom p x :=
  (hB.th_of η hη _).symm.trans (hB.theta_teichmuller₂ η hη x)

theorem ker_thW (x : wittTiltIntegers p) (hx : fontaineThetaComplexPadic p x = 0) : ∃ s : wittTiltIntegers p, x = s * thetaKernelGenerator p := by
  have hk : x ∈ RingHom.ker (fontaineTheta (unitBallSubring ℂ_[p]) p) := by
    rw [RingHom.mem_ker]; exact Subtype.ext hx
  rw [kerThetaEqSpanXi_holds, Ideal.mem_span_singleton'] at hk
  obtain ⟨s, hs⟩ := hk
  exact ⟨s, hs.symm⟩

theorem ne_zero_of_untilt_pow_eq_primitiveRoot_sub_one (hB : cyclotomicWittMapValues p k) (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1)))
    (α : TiltIntegers p) (hα : untiltHom p α ^ (p - 1) = η - 1) : α ≠ 0 := by
  intro h
  have h1 := (hB.pi_norm η η hη hη).1
  rw [← hα, h, untiltHom_zero, zero_pow (by have := hp.out.two_le; omega)] at h1
  exact h1 rfl

theorem cyclotomicWittTheta_xi_eq_zero (hB : cyclotomicWittMapValues p k) (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1)))
    (α : TiltIntegers p) (hα : untiltHom p α ^ (p - 1) = η - 1) : cyclotomicWittTheta k η hη (cyclotomicWittXi k α) = 0 := by
  rw [cyclotomicWittXi, cyclotomicWittRootSubOne, map_sub, map_sub, map_one, hB.theta_teichmuller₂, hB.th_z, map_pow, hα, sub_self]

theorem cyclotomicWittTheta_cofactor_ne_zero (hB : cyclotomicWittMapValues p k) (hK : thetaKernelPrincipal p k) (η : ℂ_[p])
    (hη : IsPrimitiveRoot η (p ^ (k + 1))) (α : TiltIntegers p) (hα : untiltHom p α ^ (p - 1) = η - 1)
    (r : cyclotomicWittRing p k) (hr : cyclotomicWittOf p k (thetaKernelGenerator p) = cyclotomicWittXi k α * r) : cyclotomicWittTheta k η hη r ≠ 0 := by
  set t : wittTiltIntegers p := 1 + teichmuller p (α ^ (p - 1)) with ht
  have hθt : fontaineThetaComplexPadic p t = η := by
    rw [ht, map_add, map_one, wittTheta_teichmuller_eq_untilt hB η hη, map_pow, hα]; ring
  have hΦ : fontaineThetaComplexPadic p ((cyclotomic (p ^ (k + 1)) (wittTiltIntegers p)).eval t) = 0 := by
    rw [ringHom_map_eval_cyclotomic, hθt]; exact (hη.isRoot_cyclotomic (pow_pos hp.out.pos _))
  obtain ⟨s, hs⟩ := ker_thW _ hΦ
  have hot : cyclotomicWittOf p k t = cyclotomicWittRoot p k + cyclotomicWittXi k α := by
    rw [ht, map_add, map_one, cyclotomicWittXi, cyclotomicWittRootSubOne]
    show _ = _ + (cyclotomicWittOf p k (teichmuller p (α ^ (p - 1))) - _)
    ring
  obtain ⟨m, hm⟩ := binomExpansion (cyclotomic (p ^ (k + 1)) (cyclotomicWittRing p k)) (cyclotomicWittRoot p k) (cyclotomicWittXi k α)
  have hA := congrArg (cyclotomicWittOf p k) hs
  rw [ringHom_map_eval_cyclotomic, hot, hm, eval_cyclotomic_cyclotomicWittRoot, map_mul, hr] at hA
  have hc : cyclotomicWittXi k α * ((derivative (cyclotomic (p ^ (k + 1)) (cyclotomicWittRing p k))).eval (cyclotomicWittRoot p k) +
      m * cyclotomicWittXi k α - cyclotomicWittOf p k s * r) = 0 := by
    linear_combination hA
  have hc2 := sub_eq_zero.1 (hK.nzd α _ (ne_zero_of_untilt_pow_eq_primitiveRoot_sub_one hB η hη α hα) hc)
  have hθ := congrArg (cyclotomicWittTheta k η hη) hc2
  rw [map_add, map_mul, cyclotomicWittTheta_xi_eq_zero hB η hη α hα, mul_zero, add_zero, map_mul] at hθ
  have hd : cyclotomicWittTheta k η hη ((derivative (cyclotomic (p ^ (k + 1)) (cyclotomicWittRing p k))).eval (cyclotomicWittRoot p k)) =
      (derivative (cyclotomic (p ^ (k + 1)) ℂ_[p])).eval η := by
    rw [ringHom_map_eval_derivative_cyclotomic, hB.th_z]
  have : NeZero ((p ^ (k + 1) : ℕ) : ℂ_[p]) :=
    ⟨by exact_mod_cast (pow_pos hp.out.pos (k + 1)).ne'⟩
  have hne : (derivative (cyclotomic (p ^ (k + 1)) ℂ_[p])).eval η ≠ 0 := by
    have := (separable_cyclotomic (p ^ (k + 1)) ℂ_[p]).eval₂_derivative_ne_zero (RingHom.id _)
      (x := η) (by rw [eval₂_id]; exact hη.isRoot_cyclotomic (pow_pos hp.out.pos _))
    rwa [eval₂_id] at this
  intro h0
  rw [hd, h0, mul_zero] at hθ
  exact hne hθ

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
