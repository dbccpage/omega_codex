import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.EigenvalueRepresentatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.WedgeRecursion

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (GaussField₂ form Eqv)
open AbsoluteGrothendieck.T0 (PS LeafSeriesFractionField Gen WeightedEulerOperator EulerDerivationFractionField ik sK onL zA HolomorphicFunctions HLe PLe WtF Dat ex HasGaussNormLe)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br GenericAtAllScales pr)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg Src)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {h R : ℕ} {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r r1 : Fin 2 → ℝ}

theorem eigenvector_family_at_one_level (hio : ∀ a, ‖io a‖ = ‖a‖) (lin : DiscClassDeformation.Lin io β) (hr : ∀ i, 0 ≤ r i) (hrr : ∀ i, r i ≤ r1 i)
    {T : Matrix (Fin R) (Fin R) (PS 1 CC)} {la : PS 1 CC} {d ρ : Fin R → PS 1 CC}
    {η : Fin R → Fin R → Fin R → PS 1 CC} {XX : Finset CC} (hX : Fin R → ∃ y, y ∈ XX)
    (hρ : ∀ i, WeightedEulerOperator ![1, 0] (ρ i) + ∑ l, T i l * ρ l = ρ i)
    (hN : ∀ (y : CC) (ε : Fin R → Fin R → PS 1 CC), ε ≠ 0 → (∀ i j, ε i j ∈ CharacterSumFunctions β Set.univ r1) → lgK d ρ ε →
      (∀ i j, WeightedEulerOperator ![1, 0] (ε i j) + lgA T (la - 2) ε i j = MvPowerSeries.C y * MvPowerSeries.X 0 * ε i j) →
      ∃ y0 ∈ XX, ∃ a, r 0 * ‖y - y0 - β 0 a‖ < expConvergenceRadius p)
    (hS : ∀ ε : Fin R → Fin R → PS 1 CC, (∀ i j, ε i j ∈ CharacterSumFunctions β Set.univ r1) → lgK d ρ ε →
      ∃ w : Fin R → PS 1 CC, (∀ i, w i ∈ CharacterSumFunctions β Set.univ r1) ∧ ∑ i, d i * w i = 0 ∧
        ∀ i j, ε i j = w i * ρ j - w j * ρ i)
    (hR : ∀ r0 l0 : Fin R, ∃ (q : ℕ) (w : Fin q → Fin R → Fin R → PS 1 CC) (x : Fin q → CC) (a : Fin q → PS 1 CC),
      (∀ n, a n ∈ CharacterSumFunctions β Set.univ r1 ∧ (∀ i j, w n i j ∈ CharacterSumFunctions β Set.univ r1) ∧ lgK d ρ (w n) ∧
        ∀ i j, WeightedEulerOperator ![1, 0] (w n i j) + lgA T (la - 2) (w n) i j =
          MvPowerSeries.C (x n) * MvPowerSeries.X 0 * w n i j) ∧
      ∀ i j, MvPowerSeries.X 0 * η r0 l0 i * ρ j - MvPowerSeries.X 0 * η r0 l0 j * ρ i = ∑ n, a n * w n i j) :
    Fam p β r (T + Matrix.diagonal fun _ => la) d ρ η XX := by
  classical
  have hβ := beta_add_of_lin io lin
  choose q e x a h1 h2 using hR
  have key : ∀ (r0 l0 : Fin R) (n : Fin (q r0 l0)), ∃ (w : Fin R → PS 1 CC) (y : CC),
      ((∃ y0 ∈ XX, ∃ a, r 0 * ‖y - y0 - β 0 a‖ < expConvergenceRadius p) ∧ (∀ i, w i ∈ CharacterSumFunctions β Set.univ r) ∧
      ∑ i, d i * w i = 0 ∧ wg ρ (fun i => WeightedEulerOperator ![1, 0] (w i) + ((T + Matrix.diagonal fun _ => la) *ᵥ w) i -
        (1 + MvPowerSeries.C y * MvPowerSeries.X 0) * w i) = 0) ∧
      ∀ i j, e r0 l0 n i j = w i * ρ j - w j * ρ i := fun r0 l0 n => by
    obtain ⟨-, a2, a3, a4⟩ := h1 r0 l0 n
    obtain ⟨w, w1, w2, w3⟩ := hS _ a2 a3
    by_cases h0 : e r0 l0 n = 0
    · obtain ⟨y, hy⟩ := hX r0
      refine ⟨w, y, ⟨⟨y, hy, 0, ?_⟩, fun i => holomorphic_plane_mono_radius hr hrr (w1 i), w2, wedge_eigenvalue_equation T la _ ρ w _ hρ w3 ?_⟩, w3⟩
      · simpa [additiveForm_apply_zero hβ] using (show 0 < expConvergenceRadius p from AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.padicExpRadius_pos (p := p))
      · intro i j
        simp [h0, lgA, seriesEuler_zero]
    · exact ⟨w, _, ⟨hN _ _ h0 a2 a3 a4, fun i => holomorphic_plane_mono_radius hr hrr (w1 i), w2, wedge_eigenvalue_equation T la _ ρ w _ hρ w3 a4⟩, w3⟩
  choose w y k1 k2 using key
  refine eigenvector_family_with_representatives hio lin hr (ι := Σ b : Fin R × Fin R, Fin (q b.1 b.2)) (fun j => w j.1.1 j.1.2 j.2)
    (fun j => y j.1.1 j.1.2 j.2) (fun j => k1 _ _ _) fun r0 l0 => ?_
  refine ⟨fun j => if j.1 = (r0, l0) then a j.1.1 j.1.2 j.2 else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact holomorphic_plane_mono_radius hr hrr (h1 _ _ _).1
    · simpa using C_mem_characterSumFunctions (r := r) hβ (Set.mem_univ _) 0
  · rw [Fintype.sum_sigma, Finset.sum_eq_single (r0, l0) (fun b _ hb => by simp [hb]) (by simp)]
    funext t
    have := h2 r0 l0 t.divNat t.modNat
    simp only [k2, mul_sub, Finset.sum_sub_distrib] at this
    simp only [wg, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply, sub_mul,
      Finset.sum_mul, mul_assoc]
    linear_combination this

omit [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC] in
theorem sum_forms_of_same_weight {g : ℕ} (N : Matrix (Fin h) (Fin h) ℂ_[p]) (w : ℤ) (t : Fin g → CC) (c : Fin g → Fin h → ℂ_[p])
    (hc : ∀ k, N *ᵥ c k = (w : ℂ_[p]) • c k) (b : (Fin h → ℤ_[p]) → CC)
    (hb : ∀ a, b a = ∑ k, t k * io (form (c k) a)) :
    (∀ a, b a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * b (Pi.single l 1)) ∧
      ∀ l, ∑ j, io (N l j) * b (Pi.single j 1) = (w : CC) * b (Pi.single l 1) := by
  have h1 : ∀ l, b (Pi.single l 1) = ∑ k, t k * io (c k l) := fun l => by
    rw [hb]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [form, Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (by simp)]
    simp
  refine ⟨fun a => ?_, fun l => ?_⟩
  · simp only [h1, Finset.mul_sum]
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [form, map_sum, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := congrArg io (congrFun (hc k) l)
    simp only [mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul, map_intCast] at this
    rw [mul_left_comm, ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
