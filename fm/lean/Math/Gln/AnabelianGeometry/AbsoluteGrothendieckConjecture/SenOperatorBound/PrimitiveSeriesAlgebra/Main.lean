import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.PrimitiveSeriesAlgebra.SymmetryRelation
namespace AbsoluteGrothendieck.SenOperatorTraceBound.PrimitiveSeriesAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem fallingFactorial_four_apply_expand (T : Module.End ℂ_[p] (W0 R 4 → ℂ_[p])) (y : W0 R 4 → ℂ_[p]) :
    (T * (T - 1) * (T - 2) * (T - 3)) y =
      T (T (T (T y - y))) - (5 : ℂ_[p]) • T (T (T y - y)) + (6 : ℂ_[p]) • T (T y - y) := by
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
    Module.End.ofNat_apply, map_sub, map_nsmul]
  module

theorem fallingFactorial_five_apply_expand (T : Module.End ℂ_[p] (W0 R 4 → ℂ_[p])) (y : W0 R 4 → ℂ_[p]) :
    (T * (T - 1) * (T - 2) * (T - 3) * (T - 4)) y =
      T (T (T (T (T y - y)))) - (9 : ℂ_[p]) • T (T (T (T y - y))) -
        (-26 : ℂ_[p]) • T (T (T y - y)) - (24 : ℂ_[p]) • T (T y - y) := by
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
    Module.End.ofNat_apply, map_sub, map_nsmul]
  module

theorem innerNilpotentAlgebraStep_holds₃ (p : ℕ) [Fact p.Prime] : AlgebraicStep p := by
  intro hGR hQL hDEG R n Θ ξ β hS hP hSym hc hN
  obtain ⟨g0, gL, g1, g2, -, g4⟩ := hGR R Θ hS.1
  obtain ⟨q0, q13, q24, -, qth, qrt⟩ := hQL hGR R Θ hS
  have sh := trilinearTheta_shuffle_eq_zero hP q13 qth
  have sy := trilinearTheta_antisymm_of_eq_zero hSym g0 q13 q24
  have mid : ∀ φ ψ φ', rt p Θ φ = 0 → rt p Θ φ' = 0 → th3 p Θ φ ψ φ' = 0 := fun φ ψ φ' h h' => by
    have := sh φ' φ ψ
    rwa [sy φ' φ ψ h' h, zero_add] at this
  have hr4 : ∀ c, Low p 4 (tt p Θ (ξ c) - ξ c) := fun c => by
    rw [(hc c).2.2]
    exact wordOrder_sub (wordOrder_mul (hc c).1 (hc c).2.1) (wordOrder_mul (hc c).2.1 (hc c).1)
  have hx0 : ∀ c φ, rt p Θ φ = 0 → ev1 p (ξ c) φ = 0 := fun c φ h => by
    have e := g1 (ξ c) φ (hc c).1
    have e' : ev1 p (tt p Θ (ξ c)) φ = ev1 p (ξ c) φ := Finset.sum_congr rfl fun i _ => by
      rw [sub_eq_zero.1 (hr4 c (s1 i) (by simp))]
    rw [← e', e, h]; simp [ev1]
  have hη2 : Low p 2 (∑ c, ξ c) := fun w hw => by
    rcases w with ⟨_ | ⟨i, _ | ⟨j, t⟩⟩, h⟩
    · exact wordOrder_sum (fun c => (hc c).1) _ (by simp)
    · rw [Finset.sum_apply]; exact hN.1 i
    · simp at hw
  have hrs : tt p Θ (∑ c, ξ c) - ∑ c, ξ c = ∑ c, (tt p Θ (ξ c) - ξ c) := by
    rw [map_sum, Finset.sum_sub_distrib]
  have hη4 : Low p 4 (tt p Θ (∑ c, ξ c) - ∑ c, ξ c) := by rw [hrs]; exact wordOrder_sum hr4
  have main : ∀ φ ψ η, rt p Θ φ = 0 → rt p Θ ψ = 0 → rt p Θ η = η → th3 p Θ φ ψ η = 0 := by
    intro φ ψ η hφ hψ hη
    have hw : rt p Θ (th3 p Θ φ ψ η) = th3 p Θ φ ψ η := by
      rw [qrt, hφ, hψ, hη, trilinearTheta_zero_left, th_z2, zero_add, zero_add]
    refine hN.2 _ (fun c => ?_) fun ω _ => ?_
    · rw [← qth _ _ _ _ (hc c).1]
      have a1 := gL 4 _ (hr4 c)
      have a2 := gL 4 _ a1
      have a3 := gL 4 _ a2
      rw [SenFallingFactorialFour, fallingFactorial_four_apply_expand]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      simp only [Pi.add_apply, Pi.sub_apply (tt p Θ _) ((5 : ℂ_[p]) • _), Pi.smul_apply,
        a1 (s3 i j k) (by simp), a2 (s3 i j k) (by simp), a3 (s3 i j k) (by simp)]
      simp
    · have w0 : ∀ ω, rt p Θ ω = 0 → ev2 p (∑ c, ξ c) (th3 p Θ φ ψ η) ω = 0 := fun ω hω => by
        have d := hDEG hGR hQL R Θ hS φ ψ η ω hφ hψ hη hω _ hη2
        rw [mid ψ η ω hψ hω] at d
        have st : ∀ y, Low p 4 y → ev4 p (tt p Θ y) φ ψ η ω = ev4 p y φ ψ η ω := fun y hy => by
          rw [g4 y _ _ _ _ hy, hφ, hψ, hη, hω, ev4_z1, ev4_z2, ev4_z4]; ring
        have a0 : ev4 p (tt p Θ (∑ c, ξ c) - ∑ c, ξ c) φ ψ η ω = 0 := by
          rw [hrs, primitiveSeries_ev4_sum]
          refine Finset.sum_eq_zero fun c _ => ?_
          rw [(hc c).2.2, ev4_sub, ev4_13 (hc c).1 (hc c).2.1, ev4_31 (hc c).2.1 (hc c).1,
            hx0 c φ hφ, hx0 c ω hω]; ring
        have a1 := gL 4 _ hη4
        have a2 := gL 4 _ a1
        have a3 := gL 4 _ a2
        rw [SenFallingFactorialFour, fallingFactorial_five_apply_expand, ev4_sub, ev4_sub, ev4_sub, ev4_smul, ev4_smul, ev4_smul,
          st _ a3, st _ a2, st _ a1, st _ hη4, a0] at d
        have z : ev2 p (∑ c, ξ c) φ 0 = 0 := by simp [ev2]
        rw [z] at d
        linear_combination (1 / 3 : ℂ_[p]) * d
      have w1 : ev2 p (∑ c, ξ c) (th3 p Θ φ ψ η) (rt p Θ ω) = 0 := by
        have e := g2 _ (th3 p Θ φ ψ η) (rt p Θ ω) hη2
        have e' : ev2 p (tt p Θ (∑ c, ξ c)) (th3 p Θ φ ψ η) (rt p Θ ω) =
            ev2 p (∑ c, ξ c) (th3 p Θ φ ψ η) (rt p Θ ω) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [sub_eq_zero.1 (hη4 (s2 i j) (by simp))]
        rw [e', hw, q0] at e
        linear_combination -e
      have w2 := w0 (ω - rt p Θ ω) (by rw [rt_sub₂, q0, sub_self])
      have : ev2 p (∑ c, ξ c) (th3 p Θ φ ψ η) ω = ev2 p (∑ c, ξ c) (th3 p Θ φ ψ η) (ω - rt p Θ ω) +
          ev2 p (∑ c, ξ c) (th3 p Θ φ ψ η) (rt p Θ ω) := by
        simp only [ev2, ← Finset.sum_add_distrib, Pi.sub_apply]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [this, w1, w2, add_zero]
  have big : ∀ (θ : Fin R → ℂ_[p]) (k : ℂ_[p]), k * k - k ≠ 0 → rt p Θ θ = k • θ → θ = 0 := by
    intro θ k hk h
    have e := q0 θ
    rw [h, rt_smul₂, h, smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at e
    exact e.resolve_left hk
  have eig : ∀ φ ψ χ, (rt p Θ φ = 0 ∨ rt p Θ φ = φ) → (rt p Θ ψ = 0 ∨ rt p Θ ψ = ψ) →
      (rt p Θ χ = 0 ∨ rt p Θ χ = χ) → th3 p Θ φ ψ χ = 0 := by
    rintro φ ψ χ (a | a) (b | b) (c | c)
    · exact mid _ _ _ a c
    · exact main _ _ _ a b c
    · exact mid _ _ _ a c
    · exact big _ 2 (by norm_num) (by rw [qrt, a, b, c, trilinearTheta_zero_left, zero_add, two_smul])
    · have := sh φ ψ χ
      rwa [mid ψ φ χ b c, main ψ χ φ b c a, add_zero, add_zero] at this
    · exact big _ 2 (by norm_num) (by rw [qrt, a, b, c, th_z2, add_zero, two_smul])
    · exact big _ 2 (by norm_num) (by rw [qrt, a, b, c, th_z3, add_zero, two_smul])
    · exact big _ 3 (by norm_num) (by rw [qrt, a, b, c]; module)
  have all : ∀ φ ψ χ, th3 p Θ φ ψ χ = 0 := by
    have d0 : ∀ φ, rt p Θ (φ - rt p Θ φ) = 0 ∨ rt p Θ (φ - rt p Θ φ) = φ - rt p Θ φ :=
      fun φ => Or.inl (by rw [rt_sub₂, q0, sub_self])
    have d1 : ∀ φ, rt p Θ (rt p Θ φ) = 0 ∨ rt p Θ (rt p Θ φ) = rt p Θ φ := fun φ => Or.inr (q0 φ)
    intro φ ψ χ
    rw [← sub_add_cancel φ (rt p Θ φ), ← sub_add_cancel ψ (rt p Θ ψ), ← sub_add_cancel χ (rt p Θ χ)]
    simp only [th_a1, trilinearTheta_add_middle, th_a3, eig _ _ _ (d0 _) (d0 _) (d0 _), eig _ _ _ (d0 _) (d0 _) (d1 _),
      eig _ _ _ (d0 _) (d1 _) (d0 _), eig _ _ _ (d0 _) (d1 _) (d1 _), eig _ _ _ (d1 _) (d0 _) (d0 _),
      eig _ _ _ (d1 _) (d0 _) (d1 _), eig _ _ _ (d1 _) (d1 _) (d0 _), eig _ _ _ (d1 _) (d1 _) (d1 _),
      add_zero]
  intro y w hw
  rw [QQ_eq_QQ_sub_smul_one0 g0]
  by_cases h3 : w.1.length = 3
  · obtain ⟨a, b, c, e⟩ := List.length_eq_three.1 h3
    have := qth _ (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) (wordOrder_one_sub_constant y)
    rw [all] at this
    rw [show w = s3 a b c from Subtype.ext e]
    simpa [ev3, ev1, Pi.single_apply] using this
  · exact q13 _ (wordOrder_one_sub_constant y) w (by omega)

end
end AbsoluteGrothendieck.SenOperatorTraceBound.PrimitiveSeriesAlgebra
