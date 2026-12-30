import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DegeneratePlaneSplitting.RadiiNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DegeneratePlaneSplitting.WedgeConnection

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent
  AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries Matrix
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h R : ℕ} {io : ℂ_[p] →+* CC} {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ}

theorem wedgeConnection_entry_mem_HD_and_le (hio : ∀ a, ‖io a‖ = ‖a‖) (hl : DiscClassDeformation.Lin io β) (h0 : β 0 ≠ 0) (hG : GenericAtAllScales β r)
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (lam : Fin h → ℂ_[p]) (hT : ∀ i j, T i j ∈ openDiscConvergentSubring p h) {n1 : ℕ} {c' : ℝ}
    (hT' : ∀ k, n1 ≤ k → ∀ i j, polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p k) (T i j) ≤ (p : ℝ) ^ ((k : ℝ) + c')) :
    ∃ la : ℝ, ∀ n : ℕ, n1 ≤ n → ∀ ν, IsMultiplicativeSpectralNorm β (pr p n r) ν → ∀ q q',
      lzA (T.map (onL io β)) (onL io β (OpenSubgroupModule.lg p lam) - 2) q q' ∈ CharacterSumFunctions β Set.univ (pr p n r) ∧
      ν (lzA (T.map (onL io β)) (onL io β (OpenSubgroupModule.lg p lam) - 2) q q') ≤ la * (p : ℝ) ^ n := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hβ := beta_add_of_lin io hl
  have hz := additiveForm_apply_zero hβ
  have r0 : ∀ i, 0 ≤ r i := fun i => by simpa [pr] using (hG 0 i).1.le
  obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt (∑ i, ∑ l, r i * ‖β i (Pi.single l 1)‖) hp
  have hk : ∀ i l, r i * ‖β i (Pi.single l 1)‖ ≤ (p : ℝ) ^ k0 := fun i l =>
    ((Finset.single_le_sum (f := fun l => r i * ‖β i (Pi.single l 1)‖)
      (fun _ _ => mul_nonneg (r0 i) (norm_nonneg _)) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun i => ∑ l, r i * ‖β i (Pi.single l 1)‖)
        (fun i _ => Finset.sum_nonneg fun _ _ => mul_nonneg (r0 i) (norm_nonneg _)) (Finset.mem_univ i))).trans hk0.le
  set c : Fin 2 → CC := fun i => ∑ j, io (lam j) * β i (Pi.single j 1) with hc
  set la := (p : ℝ) ^ ((k0 : ℝ) + 1 + c') + ‖(-2 : CC)‖ + ‖c 0‖ * r 0 + ‖c 1‖ * r 1 with hla
  have a1 : 0 < (p : ℝ) ^ ((k0 : ℝ) + 1 + c') := by positivity
  have a2 := norm_nonneg (-2 : CC)
  have a3 := mul_nonneg (norm_nonneg (c 0)) (r0 0)
  have a4 := mul_nonneg (norm_nonneg (c 1)) (r0 1)
  refine ⟨la, fun n hn ν hν => ?_⟩
  have hr : ∀ i, 0 ≤ pr p n r i := fun i => (hG n i).1.le
  have hn1 : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ hp.le
  have hB : 0 ≤ la * (p : ℝ) ^ n := by positivity
  let P : PS 1 CC → Prop := fun f => f ∈ CharacterSumFunctions β Set.univ (pr p n r) ∧ ν f ≤ la * (p : ℝ) ^ n
  have Pa : ∀ f g, P f → P g → P (f + g) := fun f g hf hg =>
    ⟨(characterSumSubring₂ hr hβ ⊤).add_mem hf.1 hg.1, ((hν.1 f hf.1).2 g hg.1).2.trans (max_le hf.2 hg.2)⟩
  have Pl : ∀ f K, HasGaussNormLe (pr p n r) f K → K ≤ la * (p : ℝ) ^ n → P f := fun f K hf hK =>
    have := DLe_of_Le_of_zero_mem hz (Set.mem_univ _) (gaussLe_mono hf hK)
    ⟨⟨_, this⟩, hν.2.1 _ _ hB this⟩
  have P0 : P 0 := Pl 0 0 (gaussLe_zero _ le_rfl) hB
  have Pi' : ∀ (d : Prop) [Decidable d] f, P f → P (if d then f else 0) := fun d _ f hf => by
    split_ifs
    exacts [hf, P0]
  have PT : ∀ i j, P (onL io β (T i j)) := fun i j => by
    refine ⟨leafRestriction_mem_characterSumFunctions hio hl (fun i => (hG n i).1) (hT i j), (nu_onL hio hl h0 hG hν (hT i j) (n + k0)
      fun i l => ?_).trans ((hT' _ (by omega) i j).trans ?_)⟩
    · simp only [pr, zpow_natCast, pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hk i l) (by positivity)
    · have : (p : ℝ) ^ (((n + k0 + 1 : ℕ) : ℝ) + c') = (p : ℝ) ^ ((k0 : ℝ) + 1 + c') * (p : ℝ) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]; congr 1; push_cast; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have PX : ∀ i, ‖c i‖ * r i ≤ la → P (C (c i) * X i) := fun i hi =>
    Pl _ _ (gaussLe_mul hr (gaussLe_C _) (gaussLe_X hr i)) (by
      simp only [pr, zpow_natCast]
      rw [mul_comm ((p : ℝ) ^ n), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hi (by positivity))
  have Pm : P (onL io β (OpenSubgroupModule.lg p lam) - 2) := by
    have e : onL io β (OpenSubgroupModule.lg p lam) - 2 = C (c 0) * X 0 + C (c 1) * X 1 + C (-2) := by
      rw [OpenSubgroupModule.lg, leafRestriction_sum_log, Fin.sum_univ_two, map_neg, map_ofNat, sub_eq_add_neg]
    rw [e]
    exact Pa _ _ (Pa _ _ (PX 0 (by linarith)) (PX 1 (by linarith))) (Pl _ _ (gaussLe_C _) (by nlinarith))
  exact fun q q' => Pa _ _ (Pa _ _ (Pi' _ _ (PT _ _)) (Pi' _ _ (PT _ _))) (Pi' _ _ (Pi' _ _ Pm))

open Classical in
theorem class_part_bound_modulo_cusp (hBd : Bd_Cut p) (hio : ∀ a, ‖io a‖ = ‖a‖) (hl : DiscClassDeformation.Lin io β) (h0 : β 0 ≠ 0) (hG : GenericAtAllScales β r)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖β 0 a‖) (XX : Finset CC)
    (hX : ∀ y ∈ XX, ∀ y' ∈ XX, Eqv (β 0) y y' → y = y')
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (lam : Fin h → ℂ_[p]) (hT : ∀ i j, T i j ∈ openDiscConvergentSubring p h) {n1 : ℕ} {c' : ℝ}
    (hT' : ∀ k, n1 ≤ k → ∀ i j, polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p k) (T i j) ≤ (p : ℝ) ^ ((k : ℝ) + c'))
    (c : Fin R → padicIntMvPowerSeries p h) (ρ : Fin R → PS 1 CC) (hρ : ρ = fun i => onL io β (zA p (c i)))
    (hc : ∀ i, WeightedEulerOperator ![1, 0] (ρ i) + (T.map (onL io β) *ᵥ ρ) i = ρ i) :
    ∃ (CE : ℝ) (n0 : ℕ), ∀ n : ℕ, n0 ≤ n → ∃ ν, IsMultiplicativeSpectralNorm β (pr p n r) ν ∧
      ∀ (N : ℕ) (w : Fin N → Fin R → PS 1 CC) (xs : Fin N → CC) (f : Fin N → PS 1 CC) (η : Fin R → padicIntMvPowerSeries p h)
        (x : CC), (∀ j, xs j ∈ XX ∧ (∀ i, w j i ∈ CharacterSumFunctions β Set.univ (pr p n r)) ∧ f j ∈ CharacterSumFunctions β Set.univ (pr p n r) ∧
          wg ρ (fun i => WeightedEulerOperator ![1, 0] (w j i) +
            ((T.map (onL io β) + Matrix.diagonal fun _ => onL io β (OpenSubgroupModule.lg p lam)) *ᵥ w j) i -
            (1 + C (xs j) * X 0) * w j i) = 0) →
        wg ρ ((X 0 : PS 1 CC) • (fun i => onL io β (zA p (η i))) - ∑ j, f j • w j) = 0 → ∀ q,
        wg ρ (∑ j ∈ Finset.univ.filter (fun j => xs j = x), f j • w j) q ∈ CharacterSumFunctions β Set.univ (pr p n r) ∧
        ν (wg ρ (∑ j ∈ Finset.univ.filter (fun j => xs j = x), f j • w j) q) ≤ CE * (p : ℝ) ^ n := by
  obtain ⟨la, hla⟩ := wedgeConnection_entry_mem_HD_and_le hio hl h0 hG T lam hT hT'
  obtain ⟨hex, C0, n0, hC⟩ := hBd CC io h (R * R) β r XX la hio hl h0 hG hlow hX
  refine ⟨C0 * r 0, max n0 n1, fun n hn => (hex n).imp fun ν hν => ⟨hν, fun N w xs f η x hw he q => ?_⟩⟩
  have hβ := beta_add_of_lin io hl
  have hr : ∀ i, 0 ≤ pr p n r i := fun i => (hG n i).1.le
  have hD := DLe_onL_zA_one hio hl (hG n)
  have hS : ∀ v : Fin R → PS 1 CC, (∀ i, v i ∈ characterSumSubring₂ hr hβ ⊤) → ∀ q, wg ρ v q ∈ characterSumSubring₂ hr hβ ⊤ := fun v hv q =>
    sub_mem (mul_mem (hv _) (hρ ▸ ⟨1, hD _⟩)) (mul_mem (hv _) (hρ ▸ ⟨1, hD _⟩))
  rw [wedge_finset_sum_smul]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_apply]
    exact (characterSumSubring₂ hr hβ ⊤).sum_mem fun j _ => (characterSumSubring₂ hr hβ ⊤).mul_mem (hw j).2.2.1 (hS _ (hw j).2.1 q)
  have := hC n (le_of_max_le_left hn) ν hν _ N (fun j => wg ρ (w j)) xs f x (pr p n r 0)
    (hla n (le_of_max_le_right hn) ν hν) (fun j => ⟨(hw j).1, (hw j).2.2.1, hS _ (hw j).2.1, fun q =>
      wedge_connection_eigenvector (WeightedEulerOperator ![1, 0]) (fun a b => by simp only [Bd.euler_one_zero_eq_X_mul_pderiv, Derivation.leibniz, smul_eq_mul]; ring)
        (fun a b => by simp only [Bd.euler_one_zero_eq_X_mul_pderiv, map_sub, mul_sub]) _ _ _ ρ (w j) hc (hw j).2.2.2 q⟩) (fun q => ?_) q
  · refine this.trans (le_of_eq ?_)
    simp only [pr, zpow_natCast]; ring
  · rw [wedge_sub_right, sub_eq_zero, wedge_finset_sum_smul] at he
    rw [← he]
    have e : wg ρ ((X 0 : PS 1 CC) • fun i => onL io β (zA p (η i))) q = X 0 * onL io β (zA p (wg c η q)) := by
      simp only [wg, hρ, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, onL_sub, onL_mul]; ring
    rw [e]
    refine hν.2.1 _ _ (hr 0) ?_
    simpa using DLe_mul_bound hr hβ (fun _ _ _ _ => Set.mem_univ _) (hr 0) zero_le_one
      (DLe_of_Le_of_zero_mem (additiveForm_apply_zero hβ) (Set.mem_univ _) (gaussLe_X hr 0)) (hD (wg c η q))

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
