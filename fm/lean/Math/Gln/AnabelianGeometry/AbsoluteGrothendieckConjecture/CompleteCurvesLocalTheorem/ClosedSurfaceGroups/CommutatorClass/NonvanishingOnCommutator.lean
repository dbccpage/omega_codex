import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.CommutatorClass.LinearTerm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.LevelSubgroups.Lemmas

open scoped MvPowerSeries.WithPiTopology

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.I
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.CoefficientRings MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
  [T2Space V] [TotallyDisconnectedSpace V] {g h : ℕ} {s : Gen g 0 → V}

theorem exists_ne_zero_dotProduct_eq_zero₂ (h3 : 3 ≤ h) (a b : Fin h → ℤ_[p]) : ∃ c : Fin h → ℤ_[p], c ≠ 0 ∧ c ⬝ᵥ a = 0 ∧ c ⬝ᵥ b = 0 := by
  by_contra hn
  push Not at hn
  have hi : Function.Injective (Matrix.of ![a, b]).mulVecLin := (injective_iff_map_eq_zero _).2 fun c hc => by
    by_contra h0
    refine hn c h0 ?_ ?_
    · rw [dotProduct_comm]; exact congrFun hc 0
    · rw [dotProduct_comm]; exact congrFun hc 1
  have := LinearMap.finrank_le_finrank_of_injective hi
  simp at this
  omega

theorem not_forall_cocycle_commutator_eq_zero (hP : ProP p V) (hs : Pres p s) (h3 : 3 ≤ h) (ab : V → Fin h → ℤ_[p]) (habc : Continuous ab)
    (hab : ∀ v w, ab (v * w) = ab v + ab w) (hon : Function.Surjective ab)
    (ψ : V →* (MvPowerSeries (Fin h) ℤ_[p])ˣ) (hψ : ∀ v, (ψ v : MvPowerSeries (Fin h) ℤ_[p]) = characterSeries (ab v))
    (g1 g2 : V) (hl : LinearIndependent ℤ_[p] ![ab g1, ab g2])
    (H : ∀ ξ, IsCoc ψ ξ → (1 - characterSeries (ab g2)) * ξ g1 + (characterSeries (ab g1) - 1) * ξ g2 = 0) : False := by
  classical
  obtain ⟨x, hx⟩ := exists_dual_coordinates_generators hP hs
  have hk := crossedHom_linear_term_symm_key hP hs ab habc ψ hψ hx g1 g2 H ⟨0, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, x i g1 ≠ 0 := by
    by_contra hn
    push Not at hn
    refine hl.ne_zero 0 (funext fun k => ?_)
    have := additive_eq_zero_of_generators_eq_zero₃ hP hs (fun v => ab v k - ∑ t, x t v * ab (s t) k)
      (((continuous_apply k).comp habc).sub (continuous_finsetSum _ fun t _ => (hx t).1.mul continuous_const))
      (fun v w => by
        simp only [hab, Pi.add_apply, (hx _).2.1, add_mul, Finset.sum_add_distrib]
        ring)
      (fun t => by simp [(hx _).2.2]) g1
    simpa [hn] using this
  obtain ⟨a, b, hab'⟩ := AbsoluteGrothendieck.W80.I.exists_minor_ne_zero_of_linearIndependent₃ hl
  have a1 : (Pi.single b (ab g1 a) - Pi.single a (ab g1 b)) ⬝ᵥ ab g1 = 0 := by
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]; ring
  have a2 : (Pi.single b (ab g1 a) - Pi.single a (ab g1 b)) ⬝ᵥ ab g2 ≠ 0 := by
    rwa [sub_dotProduct, single_dotProduct, single_dotProduct]
  set c0 : Fin h → ℤ_[p] := Pi.single b (ab g1 a) - Pi.single a (ab g1 b)
  obtain ⟨c, c1, c2, c3⟩ := exists_ne_zero_dotProduct_eq_zero₂ h3 (ab g1) (∑ t, CupProductMatrix (1 : Gen g 0 → ℤ_[p]ˣ) i t • ab (s t))
  have c4 : (CupProductMatrix (1 : Gen g 0 → ℤ_[p]ˣ) *ᵥ fun t => c ⬝ᵥ ab (s t)) i = 0 := by
    rw [dotProduct_sum] at c3
    simp only [dotProduct_smul, smul_eq_mul] at c3
    exact c3
  have c5 : (CupProductMatrix (1 : Gen g 0 → ℤ_[p]ˣ) *ᵥ fun t => c ⬝ᵥ ab (s t)) = 0 := funext fun j => by
    refine (mul_eq_zero.1 ?_).resolve_left hi
    by_cases hc : c ⬝ᵥ ab g2 = 0
    · have e1 := hk c0 a1 a2 i j
      have e2 := hk (c0 + c) (by rw [add_dotProduct, a1, c2, add_zero]) (by rwa [add_dotProduct, hc, add_zero]) i j
      have e3 : (fun t => (c0 + c) ⬝ᵥ ab (s t)) = (fun t => c0 ⬝ᵥ ab (s t)) + fun t => c ⬝ᵥ ab (s t) :=
        funext fun t => add_dotProduct _ _ _
      rw [e3, mulVec_add, Pi.add_apply, Pi.add_apply, c4] at e2
      linear_combination e2 - e1
    · rw [hk c c2 hc i j, c4, mul_zero]
  have c6 : (fun t => c ⬝ᵥ ab (s t)) = 0 :=
    (compactSupportCohomologyCone_holds _ g 0 _ (surfaceRelator_units_eq_one _)).1.1 (c5.trans (mulVec_zero _).symm)
  have c7 := additive_eq_zero_of_generators_eq_zero₃ hP hs (fun v => c ⬝ᵥ ab v) (continuous_const.dotProduct habc)
    (fun v w => by rw [hab, dotProduct_add]) (congrFun c6)
  refine c1 (funext fun k => ?_)
  obtain ⟨v, hv⟩ := hon (Pi.single k 1)
  have := c7 v
  rwa [hv, dotProduct_single, mul_one] at this

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.I
