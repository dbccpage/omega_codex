import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DegeneratePlaneSplitting.FamiliesToSplitting
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.Defs

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.ConstantClassPlane.Rho AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt Matrix
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg SrcAtEveryPrime)
open AbsoluteGrothendieck.L0 (Eqv)
open AbsoluteGrothendieck.ConstantClassPlane (ThP dP kC PlaneEulerOperator IteratedPowerSeries exM AA)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Up.L0.CtxAtEveryPrime p} {M : Up.L0.ModAtEveryPrime X} {z : Up.L0.PtAtEveryPrime M} (s : SrcAtEveryPrime z)

theorem iteratedSeries_oL_eq_onP_atEveryPrime (f : padicComplexPowerSeries p M.h) : twoVariableSeriesEquivPlane (restrictToPlaneAtEveryPrime s f) = s.onP f := by
  rw [twoVariableSeriesEquivPlane_spec.1, SrcAtEveryPrime.onP, restrictToPlaneAtEveryPrime, onL]
  congr 2
  funext l
  congr 1
  funext I
  simp [T0.ex, exM, Fin.prod_univ_two, btAtEveryPrime, div_mul_div_comm]

theorem plane_forms_linear_atEveryPrime {H : Subgroup s.Γ} (b : s.IsPlaneBase H) : DiscClassDeformation.Lin s.G.io (btAtEveryPrime s) := Fin.forall_fin_two.2 ⟨b.β_lin, b.γ_lin⟩

theorem first_plane_form_ne_zero_atEveryPrime {H : Subgroup s.Γ} (b : s.IsPlaneBase H) : btAtEveryPrime s 0 ≠ 0 := fun e => by
  obtain ⟨c, hc, hb⟩ := b.β_low
  have h1 := hb (Pi.single (Fin.castAdd M.e 0) 1)
  have h2 : s.β (Pi.single (Fin.castAdd M.e 0) 1) = 0 := congrFun e _
  rw [h2, Pi.norm_single, norm_one, norm_zero] at h1
  linarith

open Classical in
def splittingWithClassBoundAtEveryPrime (H : Subgroup s.Γ) (b : s.IsPlaneBase H) (cu : Fin M.R → IteratedPowerSeries s.G.CC) (x : s.G.CC) : Prop :=
    ∃ (CE : ℝ) (n0 : ℕ) (XX : Finset s.G.CC), (∀ y ∈ XX, ∀ y' ∈ XX, Eqv s.β y y' → y = y') ∧
    (∀ y ∈ XX, Eqv s.β x y → y = x) ∧ ∀ n : ℕ, n0 ≤ n →
    ∃ (N : ℕ) (w : Fin N → Fin M.R → IteratedPowerSeries s.G.CC) (xs : Fin N → s.G.CC),
      (∀ j : Fin N, xs j ∈ XX ∧ (∀ r : Fin M.R, (s.pb H b).A n ⊤ (w j r)) ∧ dP s.β s.γ s.δ (w j) = 0 ∧
        wg cu (ThP s.CorrectedPlaneSenMatrix (w j) - (1 + kC (xs j) * PowerSeries.X : IteratedPowerSeries s.G.CC) • w j) = 0) ∧
      ∀ (r0 l0 : Fin M.R) (η : Fin M.R → IteratedPowerSeries s.G.CC), η = (fun r : Fin M.R => s.iwasawaToPlane (kos p s.δ r0 l0 r)) →
        ∃ f : Fin N → IteratedPowerSeries s.G.CC, (∀ j : Fin N, (s.pb H b).A n ⊤ (f j)) ∧
        wg cu ((PowerSeries.X : IteratedPowerSeries s.G.CC) • η - ∑ j : Fin N, f j • w j) = 0 ∧
        ∀ q : Fin (M.R * M.R), (s.pb H b).sp n
          (wg cu (∑ j ∈ Finset.univ.filter (fun j : Fin N => xs j = x), f j • w j) q) ≤ CE * (p : ℝ) ^ n

theorem splittingWithClassBound_of_families_atEveryPrime (hBd : Bd_Cut p) {H : Subgroup s.Γ} (b : s.IsPlaneBase H) {y : Fin 1 → M.V} {cu : Fin M.R → IteratedPowerSeries s.G.CC}
    (hcu : cu = fun r : Fin M.R => s.iwasawaToPlane (M.D (y 0) r)) (hTh : ThP s.T cu = cu)
    (hm : ∀ r, GenericAtAllScales (btAtEveryPrime s) r → Dom p (btAtEveryPrime s) r → MidAtEveryPrime s (M.D (y 0)) r) (x : s.G.CC) : splittingWithClassBoundAtEveryPrime s H b cu x := by
  have hl := plane_forms_linear_atEveryPrime s b
  have hβ := beta_add_of_lin s.G.io hl
  obtain ⟨r, hG, hD, r0, r1⟩ := exists_generic_dominated_radii s.G.io_norm hl (first_plane_form_ne_zero_atEveryPrime s b) (norm_nonneg s.S.vr) b.dom
  have hmid := hm r hG hD
  obtain ⟨XX, hX1, hX2, hF⟩ := hmid x
  set ρ : Fin M.R → PS 1 s.G.CC := fun i => restrictToPlaneAtEveryPrime s (zA p (M.D (y 0) i)) with hρ
  have ecu : cu = fun i => twoVariableSeriesEquivPlane (ρ i) := hcu.trans (funext fun i => (iteratedSeries_oL_eq_onP_atEveryPrime s _).symm)
  have eT : (M.T.map (restrictToPlaneAtEveryPrime s)).map twoVariableSeriesEquivPlane = s.T := Matrix.ext fun i j => iteratedSeries_oL_eq_onP_atEveryPrime s _
  have eTc : (M.T.map (restrictToPlaneAtEveryPrime s) + Matrix.diagonal fun _ => restrictToPlaneAtEveryPrime s (OpenSubgroupModule.lg p M.lam)).map twoVariableSeriesEquivPlane = s.CorrectedPlaneSenMatrix := by
    ext1 i j
    simp only [SrcAtEveryPrime.CorrectedPlaneSenMatrix, SrcAtEveryPrime.T, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply, map_add, iteratedSeries_oL_eq_onP_atEveryPrime]
    split_ifs
    · rw [iteratedSeries_oL_eq_onP_atEveryPrime]
    · rw [map_zero]
  obtain ⟨CE, n0, hb⟩ := class_part_bound_modulo_cusp hBd s.G.io_norm hl (first_plane_form_ne_zero_atEveryPrime s b) hG b.β_low XX hX1 M.T M.lam
    (fun i j r hr => s.sen.2.2.1 r hr i j) s.sen.2.2.2.1 (M.D (y 0)) ρ rfl fun i => twoVariableSeriesEquivPlane.injective (by
      have := iteratedSeries_euler_add_mulVec (M.T.map (restrictToPlaneAtEveryPrime s)) ρ i
      rw [eT, ← ecu, hTh] at this
      exact this.trans (congrFun ecu i))
  refine ⟨CE, n0, XX, hX1, hX2, fun n hn => ?_⟩
  obtain ⟨ν, hν, hb⟩ := hb n hn
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have a0 : 0 < (p : ℝ) ^ n * ‖s.S.vr‖ := mul_pos (pow_pos hp n) (norm_pos_iff.2 s.S.baseElementNeZero)
  have a1 : 0 < (p : ℝ) ^ n := pow_pos hp n
  have b0 : (p : ℝ) ^ n * ‖s.S.vr‖ ≤ pr p n r 0 := by
    simp only [pr, zpow_natCast]
    exact mul_le_mul_of_nonneg_left r0 (pow_pos hp n).le
  have b1 : (p : ℝ) ^ n ≤ pr p n r 1 := by
    simp only [pr, zpow_natCast]
    exact le_mul_of_one_le_right (pow_pos hp n).le r1
  obtain ⟨N, w, xs, c1, c2⟩ := transfer_eigenvector_family_to_plane a0 a1 b0 b1 hβ hν x _ (hF n)
    (fun k l N w xs f => hb N w xs f (kos p s.δ k l) x) ecu eTc
  exact ⟨N, w, xs, c1, fun k l η hη => c2 k l η (hη.trans (funext fun i => (iteratedSeries_oL_eq_onP_atEveryPrime s _).symm))⟩

theorem plane_splitting_of_families_exist_atEveryPrime (hBd : Bd_Cut p) (h0 : DegeneratePlaneFamiliesExistAtEveryPrime p) (h1 : NondegeneratePlaneFamiliesExistAtEveryPrime p) : Up.ConstantClassPlane.PlaneSplittingModCuspVectorAtEveryPrime p := by
  intro X M z s H b hO g α β y cu hM hC hcu hTh hor x
  refine splittingWithClassBound_of_families_atEveryPrime s hBd b hcu hTh (fun r hG hD => ?_) x
  by_cases hγ : s.γ = 0
  · exact h0 X M z s H b hO g α β y cu hM hC hcu hTh hor hγ r hG hD
  · exact h1 X M z s H b hO g α β y cu hM hC hcu hTh hor hγ r hG hD

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
