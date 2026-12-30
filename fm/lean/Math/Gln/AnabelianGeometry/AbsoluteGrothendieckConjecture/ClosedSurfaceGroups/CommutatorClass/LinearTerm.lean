import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CommutatorClass.CrossedHomomorphisms

open scoped MvPowerSeries.WithPiTopology

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.I
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.CoefficientRings MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
  [T2Space V] [TotallyDisconnectedSpace V] {g h : ℕ} {s : Gen g 0 → V}

theorem linear_term_rho_eq_neg_Gm_mulVec (u : Gen g 0 → (MvPowerSeries (Fin h) ℤ_[p])ˣ) (b : Gen g 0 → Fin h → ℤ_[p])
    (hu : ∀ t, (u t : MvPowerSeries (Fin h) ℤ_[p]) = powerSeriesCharacter (b t))
    (A : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (i0 : Fin h) (t : Gen g 0) :
    constantCoeff (linearMapSubstHom p h A (rho u t)) = 0 ∧ coeff (Finsupp.single i0 1) (linearMapSubstHom p h A (rho u t)) =
      -(CupProductMatrix (1 : Gen g 0 → ℤ_[p]ˣ) *ᵥ fun t' => A (b t') i0) t := by
  classical
  have hθ : ∀ a, linearMapSubstHom p h A (powerSeriesCharacter a) = powerSeriesCharacter (A a) := theta_kap p h A
  have hi : ∀ t, ((u⁻¹ t : (MvPowerSeries (Fin h) ℤ_[p])ˣ) : MvPowerSeries (Fin h) ℤ_[p]) = powerSeriesCharacter (-b t) :=
    fun t => Units.inv_eq_of_mul_eq_one_right (by rw [hu, ← powerSeriesCharacter_add, add_neg_cancel, powerSeriesCharacter_zero])
  have hcb : ∀ t, cb u t = powerSeriesCharacter (-b t) - 1 := by
    rintro (i | i | c)
    · exact congrArg (· - 1) (hi _)
    · exact congrArg (· - 1) (hi _)
    · exact c.elim0
  have hG := (leafBaseOverGaussField_holds.1 _ _ ((constantCoeff (σ := Fin h) (R := ℤ_[p])).comp (linearMapSubstHom p h A).toRingHom) g 0 u 1
    (relG_units_eq_one u) fun t => by
      show constantCoeff (linearMapSubstHom p h A (u t)) = 1
      rw [hu, hθ, constantCoeff_powerSeriesCharacter]).2.1
  have hG' : ∀ t t', CupProductMatrix (1 : Gen g 0 → ℤ_[p]ˣ) t t' = constantCoeff (linearMapSubstHom p h A (CupProductMatrix u t t')) :=
    fun t t' => congrFun (congrFun hG t) t'
  rw [← (compactSupportCohomologyCone_holds _ g 0 u (relG_units_eq_one u)).2.1]
  simp only [mulVec, dotProduct, map_sum, map_mul, hcb, map_sub, hθ, map_one, constantCoeff_powerSeriesCharacter, sub_self, mul_zero,
    Finset.sum_const_zero, coeff_single_one_mul₄, coeff_single_powerSeriesCharacter, add_zero, hG', true_and, coeff_one, map_neg, Pi.neg_apply]
  simp

theorem key_linear_term_symmetric (hP : ProP p V) (hs : Pres p s) (ab : V → Fin h → ℤ_[p]) (habc : Continuous ab)
    (ψ : V →* (MvPowerSeries (Fin h) ℤ_[p])ˣ) (hψ : ∀ v, (ψ v : MvPowerSeries (Fin h) ℤ_[p]) = powerSeriesCharacter (ab v))
    {x : Gen g 0 → V → ℤ_[p]} (hx : ∀ t, Continuous (x t) ∧
      (∀ v w, x t (v * w) = x t v + x t w) ∧ ∀ t', x t (s t') = if t' = t then 1 else 0) (g1 g2 : V)
    (H : ∀ ξ, IsCoc ψ ξ → (1 - powerSeriesCharacter (ab g2)) * ξ g1 + (powerSeriesCharacter (ab g1) - 1) * ξ g2 = 0) (i0 : Fin h)
    (c : Fin h → ℤ_[p]) (h1 : c ⬝ᵥ ab g1 = 0) (h2 : c ⬝ᵥ ab g2 ≠ 0) (i j : Gen g 0) :
    x i g1 * (CupProductMatrix (1 : Gen g 0 → ℤ_[p]ˣ) *ᵥ fun t => c ⬝ᵥ ab (s t)) j =
      x j g1 * (CupProductMatrix (1 : Gen g 0 → ℤ_[p]ˣ) *ᵥ fun t => c ⬝ᵥ ab (s t)) i := by
  classical
  let A : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p]) := (Matrix.of fun _ k => c k).mulVecLin
  have hA : ∀ a k, A a k = c ⬝ᵥ a := fun a k => rfl
  have hθ : ∀ a, linearMapSubstHom p h A (powerSeriesCharacter a) = powerSeriesCharacter (A a) := theta_kap p h A
  have hr := linear_term_rho_eq_neg_Gm_mulVec (ψ ∘ s) (fun t => ab (s t)) (fun t => hψ _) A i0
  simp only [hA] at hr
  set r := CupProductMatrix (1 : Gen g 0 → ℤ_[p]ˣ) *ᵥ fun t => c ⬝ᵥ ab (s t)
  obtain ⟨ξ, ⟨hξ, hξs⟩, -⟩ := (cuspGroupConditionsImply_holds p V g 0 s hP hs _ (isCoef_mvPowerSeries p h) ψ
    (by simp only [hψ]; exact continuous_powerSeriesCharacter.comp habc)).2
    (Pi.single i (rho (ψ ∘ s) j) - Pi.single j (rho (ψ ∘ s) i)) (by
      rw [(openSubgroupFormulation_holds₃ _ g 0 _ (relG_units_eq_one _)).1, sub_dotProduct, single_dotProduct, single_dotProduct]; ring)
  have hv : ∀ t, ξ (s t) = (if t = i then rho (ψ ∘ s) j else 0) - if t = j then rho (ψ ∘ s) i else 0 :=
    fun t => by simpa [Pi.single_apply] using congrFun hξs t
  have hc : Continuous fun v => linearMapSubstHom p h A (ξ v) := (continuous_linearMapSubstHom p h A).comp hξ.1
  have hm : ∀ v w, linearMapSubstHom p h A (ξ (v * w)) = linearMapSubstHom p h A (ξ v) + powerSeriesCharacter (A (ab v)) * linearMapSubstHom p h A (ξ w) :=
    fun v w => by rw [hξ.2, map_add, map_mul, hψ, hθ]
  have h0 := additive_eq_zero_of_generators_eq_zero₂ hP hs (fun v => constantCoeff (linearMapSubstHom p h A (ξ v)))
    ((WithPiTopology.continuous_constantCoeff ℤ_[p]).comp hc)
    (fun v w => by rw [hm, map_add, map_mul, constantCoeff_powerSeriesCharacter, one_mul])
    (fun t => by rw [hv]; split_ifs <;> simp [(hr _).1])
  have h3 := additive_eq_zero_of_generators_eq_zero₂ hP hs
    (fun v => coeff (Finsupp.single i0 1) (linearMapSubstHom p h A (ξ v)) + (x i v * r j - x j v * r i))
    (((WithPiTopology.continuous_coeff ℤ_[p] _).comp hc).add
      (((hx i).1.mul continuous_const).sub ((hx j).1.mul continuous_const)))
    (fun v w => by rw [hm, map_add, coeff_single_one_mul₄, constantCoeff_powerSeriesCharacter, h0, (hx i).2.1, (hx j).2.1]; ring)
    (fun t => by rw [hv, (hx i).2.2, (hx j).2.2]; split_ifs <;> simp [(hr _).2]) g1
  have e := congrArg (linearMapSubstHom p h A) (H ξ hξ)
  have e1 : A (ab g1) = 0 := funext fun k => h1
  have e2 : A (ab g2) ≠ 0 := fun e => h2 (congrFun e i0)
  rw [map_add, map_mul, map_mul, map_sub, map_sub, hθ, hθ, map_one, e1, powerSeriesCharacter_zero, sub_self, zero_mul, add_zero,
    map_zero] at e
  rw [(mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 (powerSeriesCharacter_ne_one e2).symm), map_zero, zero_add] at h3
  exact sub_eq_zero.1 h3

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.I
