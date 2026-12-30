import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.InnerKernel.Lemmas

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Module Matrix ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.F ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
theorem node_free_subgroup_eigenvalue (bw : UnipotentSubgroupWeights) {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {D : Subgroup Z.E} (d : IsClosed (D : Set Z.E)) (σ : Z.E) {q : ℤ_[p]ˣ} (mo : IsInfiniteNodeFree (D.map Z.κ)) (ju : LongLogWordsVanish (Y := Y) (D.map Z.κ))
    (sm : ∀ e ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) (hs : HasMultiplier₂ (Z.κ σ) q) (iq : ¬ IsOfFinOrder q) (ns : Z.κ σ ∈ Subgroup.normalizer ((D.map Z.κ : Subgroup _) : Set (MulAut Y.Q))) (fl : PowerKeptOnFlags (D.map Z.κ) (Z.κ σ)) {U : Subgroup Y.Q} (cu : IsOpenCharacteristicSubgroup U)
    {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} {φ : Fin n → Y.Q → ℚ_[p]} (rp : F.IsVirtuallyOuterModule ρ) (li : LinearIndependent ℚ_[p] φ) (ho : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l ↔ ∃ x, lgF φ x = l)
    (ac : ∀ e (x : _ → ℂ_[p]), lgF φ (bc (ρ e⁻¹) *ᵥ x) = lgF φ x ∘ Z.κ e ∧ (HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e⁻¹) → lgF φ (lm p (bc (ρ e⁻¹)) *ᵥ x) = lg (Z.κ e) (lgF φ x)))
    {r : ℕ} (b : longWordSpan ℚ_[p] (logOfSubgroupElement p (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) ρ D) r = ⊥) (W : Submodule ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p])) (w0 : W ≠ ⊥) (wg : W ≤ gmU ρ D) (ws : ∀ A ∈ W, ρ σ * A * ρ σ⁻¹ ∈ W) :
    ∃ (m : ℕ) (c : ℤ), m ≠ 0 ∧ c ≠ 0 ∧ ∃ A ∈ W, A ≠ 0 ∧ ρ (σ ^ m) * A * ρ (σ ^ m)⁻¹ = (((q ^ c : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • A := by
  obtain ⟨A₀, a0, a1⟩ := (Submodule.ne_bot_iff W).1 w0
  obtain ⟨A, m, A0, β, hA⟩ := exists_eigenvector_mem_invariant_submodule (LinearMap.mulRight ℂ_[p] (padicComplexMatrixRep ρ σ⁻¹) ∘ₗ LinearMap.mulLeft ℂ_[p] (padicComplexMatrixRep ρ σ)) (matrixScalarExtension W) (fun X x τ => Set.mem_of_eq_of_mem ((gm_tr ..).trans (congrArg (· * _) (baseChange_mul_map_dual ..))) (ws _ (x τ)))
    ((Submodule.ne_bot_iff _).2 ⟨_, baseChange_mem_matrixScalarExtension a0, fun z => a1 (Matrix.ext fun i j => (map_eq_zero (algebraMap ℚ_[p] ℂ_[p])).1 (congrFun₂ z i j))⟩)
  replace hA : padicComplexMatrixRep ρ σ * A * padicComplexMatrixRep ρ σ⁻¹ = β • A := hA
  obtain ⟨N, u, v⟩ := lieAlgebra_acts_through_logs li ho ac (G := D.map Z.κ) (fun e m => ⟨e, m, rfl⟩) rp.1 b d fun τ => wg (m τ)
  obtain ⟨w, w0, k, k0, e⟩ := (bw p Y _ _ _ q mo mo.1 le_rfl (by
    rintro _ ⟨e, m, rfl⟩ O o
    obtain ⟨n, ρ, φ, rp, li, ho, ac⟩ := k_ho (Z := Z) o
    obtain ⟨r, b⟩ := exists_longWordSpan_eq_bot li ho ac sm (G := D.map Z.κ) (fun e m => ⟨e, m, rfl⟩) (ju O o)
    exact (exists_Lg_pow_prime_pow li ho ac sm rp.1 b rp.2.1 m).elim fun j h => ⟨_, NeZero.ne _, h⟩) hs iq ns fl U cu N u β ((eo_iff_snd_eq_of_mem_operatorMatrixPairs (fun x => eq_zero_of_scalarCombination_eq_zero φ li) ho (mul_mem v (pullback_rep_mem_operatorMatrixPairs ac σ)) ((operatorMatrixPairs _).smul_mem (mul_mem (pullback_rep_mem_operatorMatrixPairs ac σ) v) β)).2 (show A * padicComplexMatrixRep ρ σ⁻¹ = β • (padicComplexMatrixRep ρ σ⁻¹ * A) by
      rw [← mul_smul_comm, ← hA, mul_assoc, ← mul_assoc (padicComplexMatrixRep ρ σ⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul])) fun z => A0 ((eo_iff_snd_eq_of_mem_operatorMatrixPairs (fun x => eq_zero_of_scalarCombination_eq_zero φ li) ho v (zero_mem _)).1 z)).1
  refine ⟨_, k * w.num, mul_ne_zero k0 w.den_ne_zero, mul_ne_zero (Int.natCast_ne_zero.2 k0) (Rat.num_ne_zero.2 w0), exists_rational_eigenvector W _ _ _ m A0 (.trans (?_ : padicComplexMatrixRep ρ _ * A * padicComplexMatrixRep ρ _ = _) (congrArg (· • A) (e.trans ?_)))⟩
  · exact (k * w.den).rec (by simp) fun i j => by rw [pow_succ, _root_.mul_inv_rev, map_mul, map_mul, mul_assoc _ _ A, mul_assoc, ← mul_assoc (_ * A), hA, smul_mul_assoc, mul_smul_comm, ← mul_assoc, j, pow_succ', mul_smul]
  exact (Units.val_zpow_eq_zpow_val (q.map (zC p).toMonoidHom) _).symm.trans (congrArg Units.val (map_zpow (Units.map (zC p).toMonoidHom) q _).symm)
end ProPGrothendieck.SO.A.U
