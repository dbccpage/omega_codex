import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.BoundedPoles.HorizontalLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.BoundedPoles.LaurentCorrespondences

set_option autoImplicit false

namespace AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

theorem connection_polynomial_limits_bounded_poles (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.PoleBoundOfParts p := by
  intro hN hB _ hA CC _ _ _ _ _ m h R f L r μ Γ ⟨hh, U, hS⟩ _ hneg ⟨q, Φ, a0, c1, c2, c3⟩ hact
  obtain ⟨-, -, b1, -, b2, -, -, b3, -, b4, -, b5, b6, b7, -⟩ := hB CC m h R f L r hh U hS
  obtain ⟨-, -, n3, n4, n5⟩ := hN CC m h L.β r hS.rg
  have H : leafPolynomialLimitHypotheses L r hh U μ Γ := ⟨hS, hneg, b1, b2, b3, b4, b5, b6, b7, hact, n3, n4⟩
  have F : leafHorizontalCoordinateMap L r Φ a0 := ⟨c1, c2, c3⟩
  refine ⟨a0 + a0 + 1 + 1, fun P hP hD ψ hψ a ha => ?_⟩
  have hM : IsCocycleWithLocalizedMinors L r ψ := ⟨hψ, (b7 ψ).2 ⟨a, ha⟩⟩
  obtain ⟨C, hC0, -, hC⟩ := b5
  have key : ∀ j, ∃ y, MemPowerMulHolomorphic L.β r y (a - a0 - a0 - 1) ∧
      EventuallyForAllEpsilon fun ε N => NLe L.β r (nr L hh (L.pol (P N) ψ) j - y) ε := fun j => by
    refine n5 _ (fun N => nr L hh (L.pol (P N) ψ) j) (fun N => ?_) (cauchy_nr_polynomial H hM hP j) fun i => ?_
    · obtain ⟨K, hK⟩ := (localizedMinors_polynomial H (P N) hM).2
      exact ⟨_, ((hC _ K).1 hK).2 j⟩
    · obtain ⟨φ, hφ⟩ := exists_connectionPolynomialTendsto H F hP hD hM i
      have h1 := Ord_of_convergesModIdeal hA H F hP hD hφ (((c2 ψ hM).2.2.2 a i).1 fun j l => memPowerMulHolomorphicModIdeal_of_memPowerMulHolomorphic (ha j l) i)
      refine ⟨nr L hh φ j, memPowerMulHolomorphicModIdeal_normalRepresentative H (((c2 φ hφ.2.1).2.2.2 _ i).2 h1) j, ?_⟩
      simp only [← normalRepresentative_sub_apply]
      exact Nul_nr H hφ.2.2 j
  choose y hy hl using key
  refine ⟨pj L U y, (b6 y).2.1, ?_, fun ε hε => ?_⟩
  · have := MO_pj_of_HO H hy
    convert this using 1
    push_cast; ring
  · have h0 : 0 < ε / (C * C + 1) := by positivity
    choose N0 hN0 using fun j => hl j _ h0
    refine ⟨Finset.univ.sup N0, fun N hN => ?_⟩
    have h1 := ((hC _ _).2 ((hC (nr L hh (L.pol (P N) ψ) - y) _).2 fun j =>
      hN0 j N ((Finset.le_sup (Finset.mem_univ j)).trans hN)).2).1
    have h2 := Bd_add_W0 L (additiveBoundedGenericRadii_radius_nonneg hS.rg) h1 (sub_proj_sub_proj_normalRepresentative_mem_W0 H (localizedMinors_polynomial H (P N) hM).1 y)
    rw [add_sub_cancel] at h2
    refine classNormLe_mono L (additiveBoundedGenericRadii_radius_nonneg hS.rg 0) h2 ?_
    rw [show C * (C * (ε / (C * C + 1))) = ε - ε / (C * C + 1) by field_simp; ring]
    exact sub_le_self _ h0.le

end
end AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
