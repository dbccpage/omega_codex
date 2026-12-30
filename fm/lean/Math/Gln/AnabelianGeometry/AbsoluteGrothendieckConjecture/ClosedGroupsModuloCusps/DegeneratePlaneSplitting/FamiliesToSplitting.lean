import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DegeneratePlaneSplitting.ClassBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DegeneratePlaneSplitting.IteratedSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.Defs

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.ConstantClassPlane.Rho AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt Matrix
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg Src)
open AbsoluteGrothendieck.L0 (Eqv)
open AbsoluteGrothendieck.ConstantClassPlane (ThP dP kC PlaneEulerOperator IteratedPowerSeries exM AA)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Up.L0.Ctx p} {M : Up.L0.Mod X} {z : Up.L0.Pt M} (s : Src z)

theorem iteratedSeries_oL_eq_onP (f : padicComplexPowerSeries p M.h) : twoVariableSeriesEquivPlane (restrictToPlane s f) = s.onP f := by
  rw [twoVariableSeriesEquivPlane_spec.1, Src.onP, restrictToPlane, onL]
  congr 2
  funext l
  congr 1
  funext I
  simp [T0.ex, exM, Fin.prod_univ_two, bt, div_mul_div_comm]

theorem iteratedSeries_euler_add_mulVec {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {R : ℕ} (T : Matrix (Fin R) (Fin R) (PS 1 K)) (v : Fin R → PS 1 K) (i : Fin R) :
    twoVariableSeriesEquivPlane (WeightedEulerOperator ![1, 0] (v i) + (T *ᵥ v) i) = ThP (T.map twoVariableSeriesEquivPlane) (fun l => twoVariableSeriesEquivPlane (v l)) i := by
  simp [ThP, iteratedSeries_Eu, mulVec, dotProduct, map_sum]

theorem plane_forms_linear {H : Subgroup s.Γ} (b : s.IsPlaneBase H) : DiscClassDeformation.Lin s.G.io (bt s) := Fin.forall_fin_two.2 ⟨b.β_lin, b.γ_lin⟩

theorem first_plane_form_ne_zero {H : Subgroup s.Γ} (b : s.IsPlaneBase H) : bt s 0 ≠ 0 := fun e => by
  obtain ⟨c, hc, hb⟩ := b.β_low
  have h1 := hb (Pi.single (Fin.castAdd M.e 0) 1)
  have h2 : s.β (Pi.single (Fin.castAdd M.e 0) 1) = 0 := congrFun e _
  rw [h2, Pi.norm_single, norm_one, norm_zero] at h1
  linarith

open Classical in
theorem transfer_eigenvector_family_to_plane {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] {h R : ℕ} {β : Fin 2 → (Fin h → ℤ_[p]) → K} {r : Fin 2 → ℝ} {a b : ℝ} (a0 : 0 < a) (a1 : 0 < b)
    (b0 : a ≤ r 0) (b1 : b ≤ r 1) (hβ : ∀ i x y, β i (x + y) = β i x + β i y) {ν : PS 1 K → ℝ} (hν : IsMultiplicativeSpectralNorm β r ν)
    {T : Matrix (Fin R) (Fin R) (PS 1 K)} {δ : Fin R → Fin h → ℤ_[p]} {ρ : Fin R → PS 1 K}
    {η : Fin R → Fin R → Fin R → PS 1 K} {XX : Finset K} (x : K) (B : ℝ)
    (hF : Fam p β r T (fun i => br β (δ i) - 1) ρ η XX)
    (hb : ∀ (k l : Fin R) (N : ℕ) (w : Fin N → Fin R → PS 1 K) (xs : Fin N → K) (f : Fin N → PS 1 K),
      (∀ j, xs j ∈ XX ∧ (∀ i, w j i ∈ CharacterSumFunctions β Set.univ r) ∧ f j ∈ CharacterSumFunctions β Set.univ r ∧
        wg ρ (fun i => WeightedEulerOperator ![1, 0] (w j i) + (T *ᵥ w j) i -
          (1 + MvPowerSeries.C (xs j) * MvPowerSeries.X 0) * w j i) = 0) →
      wg ρ ((MvPowerSeries.X 0 : PS 1 K) • η k l - ∑ j, f j • w j) = 0 → ∀ q,
      wg ρ (∑ j ∈ Finset.univ.filter (fun j => xs j = x), f j • w j) q ∈ CharacterSumFunctions β Set.univ r ∧
      ν (wg ρ (∑ j ∈ Finset.univ.filter (fun j => xs j = x), f j • w j) q) ≤ B)
    {cu : Fin R → IteratedPowerSeries K} (ecu : cu = fun i => twoVariableSeriesEquivPlane (ρ i)) {T' : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)} (eT : T.map twoVariableSeriesEquivPlane = T') :
    ∃ (N : ℕ) (w : Fin N → Fin R → IteratedPowerSeries K) (xs : Fin N → K),
      (∀ j, xs j ∈ XX ∧ (∀ i, AA (β 0) (β 1) a b ⊤ (w j i)) ∧ dP (β 0) (β 1) δ (w j) = 0 ∧
        wg cu (ThP T' (w j) - (1 + kC (xs j) * PowerSeries.X : IteratedPowerSeries K) • w j) = 0) ∧
      ∀ (k l : Fin R) (η' : Fin R → IteratedPowerSeries K), η' = (fun i => twoVariableSeriesEquivPlane (η k l i)) →
        ∃ f : Fin N → IteratedPowerSeries K, (∀ j, AA (β 0) (β 1) a b ⊤ (f j)) ∧
        wg cu ((PowerSeries.X : IteratedPowerSeries K) • η' - ∑ j, f j • w j) = 0 ∧ ∀ q, ConstantClassPlane.sp (β 0) (β 1) a b
          (wg cu (∑ j ∈ Finset.univ.filter (fun j => xs j = x), f j • w j) q) ≤ B := by
  obtain ⟨N, w, xs, hw, hf⟩ := hF
  have hwg : ∀ (v : Fin R → PS 1 K) (v' : Fin R → IteratedPowerSeries K), (∀ i, v' i = twoVariableSeriesEquivPlane (v i)) → ∀ q,
      wg cu v' q = twoVariableSeriesEquivPlane (wg ρ v q) := fun v v' hv q => by
    simp only [ecu, wg, hv, map_sub, map_mul]
  refine ⟨N, fun j i => twoVariableSeriesEquivPlane (w j i), xs, fun j => ⟨(hw j).1, fun i => AA_iteratedSeries_of_mem_HD a0 a1 b0 b1 ((hw j).2.1 i), ?_, ?_⟩,
    fun k l η hη => ?_⟩
  · have := congrArg twoVariableSeriesEquivPlane (hw j).2.2.1
    simp only [map_sum, map_mul, map_sub, map_one, map_zero, br, iteratedSeries_exp] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · funext q
    refine (hwg _ _ (fun i => ?_) q).trans ((congrArg twoVariableSeriesEquivPlane (congrFun (hw j).2.2.2 q)).trans (map_zero _))
    rw [map_sub, iteratedSeries_euler_add_mulVec, eT, map_mul, map_add, map_mul, map_one, twoVariableSeriesEquivPlane_spec.2.1, twoVariableSeriesEquivPlane_spec.2.2.1]
    rfl
  · obtain ⟨f, f1, f2⟩ := hf k l
    refine ⟨fun j => twoVariableSeriesEquivPlane (f j), fun j => AA_iteratedSeries_of_mem_HD a0 a1 b0 b1 (f1 j), ?_, fun q => ?_⟩
    · funext q
      refine (hwg _ _ (fun i => ?_) q).trans ((congrArg twoVariableSeriesEquivPlane (congrFun f2 q)).trans (map_zero _))
      simp only [hη, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_sub, map_mul, map_sum,
        twoVariableSeriesEquivPlane_spec.2.2.1]
    · obtain ⟨c1, c2⟩ := hb k l N w xs f (fun j => ⟨(hw j).1, (hw j).2.1, f1 j, (hw j).2.2.2⟩) f2 q
      rw [hwg (∑ j ∈ Finset.univ.filter (fun j => xs j = x), f j • w j) _ fun i => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]]
      exact (sp_iteratedSeries_le a0 a1 b0 b1 hβ hν c1).trans c2

open Classical in
def splittingWithClassBound (H : Subgroup s.Γ) (b : s.IsPlaneBase H) (cu : Fin M.R → IteratedPowerSeries s.G.CC) (x : s.G.CC) : Prop :=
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

theorem splittingWithClassBound_of_families (hBd : Bd_Cut p) {H : Subgroup s.Γ} (b : s.IsPlaneBase H) {y : Fin 1 → M.V} {cu : Fin M.R → IteratedPowerSeries s.G.CC}
    (hcu : cu = fun r : Fin M.R => s.iwasawaToPlane (M.D (y 0) r)) (hTh : ThP s.T cu = cu)
    (hm : ∀ r, GenericAtAllScales (bt s) r → Dom p (bt s) r → Mid s (M.D (y 0)) r) (x : s.G.CC) : splittingWithClassBound s H b cu x := by
  have hl := plane_forms_linear s b
  have hβ := beta_add_of_lin s.G.io hl
  obtain ⟨r, hG, hD, r0, r1⟩ := exists_generic_dominated_radii s.G.io_norm hl (first_plane_form_ne_zero s b) (norm_nonneg s.S.vr) b.dom
  have hmid := hm r hG hD
  obtain ⟨XX, hX1, hX2, hF⟩ := hmid x
  set ρ : Fin M.R → PS 1 s.G.CC := fun i => restrictToPlane s (zA p (M.D (y 0) i)) with hρ
  have ecu : cu = fun i => twoVariableSeriesEquivPlane (ρ i) := hcu.trans (funext fun i => (iteratedSeries_oL_eq_onP s _).symm)
  have eT : (M.T.map (restrictToPlane s)).map twoVariableSeriesEquivPlane = s.T := Matrix.ext fun i j => iteratedSeries_oL_eq_onP s _
  have eTc : (M.T.map (restrictToPlane s) + Matrix.diagonal fun _ => restrictToPlane s (OpenSubgroupModule.lg p M.lam)).map twoVariableSeriesEquivPlane = s.CorrectedPlaneSenMatrix := by
    ext1 i j
    simp only [Src.CorrectedPlaneSenMatrix, Src.T, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply, map_add, iteratedSeries_oL_eq_onP]
    split_ifs
    · rw [iteratedSeries_oL_eq_onP]
    · rw [map_zero]
  obtain ⟨CE, n0, hb⟩ := class_part_bound_modulo_cusp hBd s.G.io_norm hl (first_plane_form_ne_zero s b) hG b.β_low XX hX1 M.T M.lam
    (fun i j r hr => s.sen.2.2.1 r hr i j) s.sen.2.2.2.1 (M.D (y 0)) ρ rfl fun i => twoVariableSeriesEquivPlane.injective (by
      have := iteratedSeries_euler_add_mulVec (M.T.map (restrictToPlane s)) ρ i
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
  exact ⟨N, w, xs, c1, fun k l η hη => c2 k l η (hη.trans (funext fun i => (iteratedSeries_oL_eq_onP s _).symm))⟩

theorem plane_splitting_of_families_exist (hBd : Bd_Cut p) (h0 : DegeneratePlaneFamiliesExist p) (h1 : NondegeneratePlaneFamiliesExist p) : Up.ConstantClassPlane.PlaneSplittingModCuspVector p := by
  intro X M z s H b hO g α β y cu hM hC hcu hTh hor x
  refine splittingWithClassBound_of_families s hBd b hcu hTh (fun r hG hD => ?_) x
  by_cases hγ : s.γ = 0
  · exact h0 X M z s H b hO g α β y cu hM hC hcu hTh hor hγ r hG hD
  · exact h1 X M z s H b hO g α β y cu hM hC hcu hTh hor hγ r hG hD

theorem families_to_splitting_holds (p : ℕ) [Fact p.Prime] : Fin_Cut p := fun _ => plane_splitting_of_families_exist

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
