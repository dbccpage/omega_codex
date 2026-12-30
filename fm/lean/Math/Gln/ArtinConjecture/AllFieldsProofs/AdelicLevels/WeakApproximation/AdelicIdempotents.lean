import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.WeakApproximation.CayleyTransform
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace ThetaMeasures.WeakApproximationDensity
section dense
open IsDedekindDomain WithZero
variable {K : Type} [Field K] [NumberField K]
theorem denseRange_algebraMap_finiteAdele₂ : DenseRange (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) := fun x => by
  choose q h1 h2 using fun p : Finset (Pl K) × ℕ =>
    SymplecticTransfer.IteratedFiniteDifferences.strong_approx (fun v => AutomorphicRepresentationsGL.ev v x) (AutomorphicRepresentationsGL.ev_int x) p.1 (ε := 1 / ((p.2 : ℝ) + 1)) Nat.one_div_pos_of_nat
  have t : Tendsto (fun p => x - algebraMap K _ (q p)) atTop (𝓝 0) :=
    AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun p v => by
      rw [map_sub]
      by_cases h : v ∈ p.1
      · exact (h1 p v h).trans (div_le_one_of_le₀ (by simp) (by positivity))
      · exact h2 p v h) fun y _ hy => AutomorphicRepresentationsGL.ext_ev fun v => by
      have a := hy.continuousAt_comp (AutomorphicRepresentationsGL.ev_cont v).continuousAt
      have b : Tendsto (AutomorphicRepresentationsGL.ev v ∘ fun p => x - algebraMap K _ (q p)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (f := fun p : Finset (Pl K) × ℕ => p.2) (by rw [← prod_atTop_atTop_eq]; exact tendsto_snd))
        filter_upwards [eventually_ge_atTop (({v}, 0) : Finset (Pl K) × ℕ)] with p hp
        rw [Function.comp, map_sub]
        exact h1 p v (hp.1 (Finset.mem_singleton_self v))
      rw [map_zero]
      exact eq_of_nhds_neBot (a.clusterPt.mono b)
  refine mem_closure_of_tendsto (f := fun p => algebraMap K _ (q p)) (b := atTop) ?_ (.of_forall fun p => ⟨_, rfl⟩)
  simpa using t.const_sub x
end dense
section idem
variable {E : Type} [Field E] [NumberField E]
def finsetIdempotentAdele (S : Finset (Pl E)) : AutomorphicRepresentationsGL.FiniteAdeles₄ E :=
  AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun w => if w ∈ S then 1 else 0) (.of_forall fun w => by split_ifs <;> simp)
theorem ev_finsetIdempotentAdele (S : Finset (Pl E)) (w : Pl E) : AutomorphicRepresentationsGL.ev w (finsetIdempotentAdele S) = if w ∈ S then 1 else 0 := AutomorphicRepresentationsGL.ev_mk' _ _ w
theorem finsetIdempotentAdele_mul_self (S : Finset (Pl E)) : finsetIdempotentAdele S * finsetIdempotentAdele S = finsetIdempotentAdele S :=
  AutomorphicRepresentationsGL.ext_ev fun w => by rw [map_mul, ev_finsetIdempotentAdele]; split_ifs <;> simp
theorem idem_cases {F : Type} [Field F] {z : F} (h : z * z = z) : z = 0 ∨ z = 1 := by
  rcases mul_eq_zero.1 (show z * (z - 1) = 0 by rw [mul_sub, h, mul_one, sub_self]) with h | h
  · exact .inl h
  · exact .inr (sub_eq_zero.1 h)
theorem star_finsetIdempotentAdele [IsCMField E] (S : Finset (Pl E)) (hS : ∀ w, UnitaryLift.cP w ∈ S ↔ w ∈ S) : star (finsetIdempotentAdele S) = finsetIdempotentAdele S := by
  apply AutomorphicRepresentationsGL.ext_ev fun u => ?_
  have hv := (UnitaryLift.cA E).val (finsetIdempotentAdele S) (UnitaryLift.cP u)
  rw [show AutomorphyLiftingStatement.conjPlace E (UnitaryLift.cP u) = u from AutomorphyLiftingStatement.cPl_cPl u] at hv
  have hid : AutomorphicRepresentationsGL.ev u (star (finsetIdempotentAdele S)) * AutomorphicRepresentationsGL.ev u (star (finsetIdempotentAdele S)) = AutomorphicRepresentationsGL.ev u (star (finsetIdempotentAdele S)) := by
    rw [← map_mul, ← star_mul', finsetIdempotentAdele_mul_self]
  change Valued.v (AutomorphicRepresentationsGL.ev u (star (finsetIdempotentAdele S))) = Valued.v (AutomorphicRepresentationsGL.ev (UnitaryLift.cP u) (finsetIdempotentAdele S)) at hv
  rw [ev_finsetIdempotentAdele]
  rw [ev_finsetIdempotentAdele] at hv
  have hu := hS u
  rcases idem_cases hid with h | h <;> rw [h] at hv ⊢ <;> split_ifs at hv ⊢ <;> simp_all
theorem finsetIdempotentAdele_mul_one_sub (S : Finset (Pl E)) : finsetIdempotentAdele S * (1 - finsetIdempotentAdele S) = 0 := by rw [mul_sub, mul_one, finsetIdempotentAdele_mul_self, sub_self]
theorem one_sub_mul_finsetIdempotentAdele (S : Finset (Pl E)) : (1 - finsetIdempotentAdele S) * finsetIdempotentAdele S = 0 := by rw [mul_comm, finsetIdempotentAdele_mul_one_sub]
theorem one_sub_finsetIdempotentAdele_mul_self (S : Finset (Pl E)) : (1 - finsetIdempotentAdele S) * (1 - finsetIdempotentAdele S) = 1 - finsetIdempotentAdele S := by
  rw [sub_mul, one_mul, finsetIdempotentAdele_mul_one_sub, sub_zero]
end idem
section cons
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem star_algebraMap_finiteAdele (a : E) : star (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a) = algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star a) := (UnitaryLift.cA E).ext a
def truncateMatrixToPlaces (S : Finset (Pl E)) (Y : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) :=
  finsetIdempotentAdele S • Y + (1 - finsetIdempotentAdele S) • (1 : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
theorem truncateMatrixToPlaces_unitary (S : Finset (Pl E)) (hS : ∀ w, UnitaryLift.cP w ∈ S ↔ w ∈ S) (Y : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    (hM : Y * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * Yᴴ = HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    truncateMatrixToPlaces S Y * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (truncateMatrixToPlaces S Y)ᴴ = HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
  have h1 : star (finsetIdempotentAdele S) = finsetIdempotentAdele S := star_finsetIdempotentAdele S hS
  have h2 : star (1 - finsetIdempotentAdele S) = 1 - finsetIdempotentAdele S := by rw [star_sub, star_one, h1]
  simp only [truncateMatrixToPlaces, conjTranspose_add, conjTranspose_smul, conjTranspose_one, h1, h2, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one, finsetIdempotentAdele_mul_self, finsetIdempotentAdele_mul_one_sub, one_sub_mul_finsetIdempotentAdele, one_sub_finsetIdempotentAdele_mul_self,
    zero_smul, add_zero, zero_add, hM, ← add_smul, add_sub_cancel, one_smul]
theorem mat_ext_ev {M N : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)}
    (h : ∀ w, M.map (AutomorphicRepresentationsGL.ev w) = N.map (AutomorphicRepresentationsGL.ev w)) : M = N :=
  Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun w => congrFun (congrFun (h w) i) j
theorem map_ev_truncateMatrixToPlaces (S : Finset (Pl E)) (Y : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (w : Pl E) :
    (truncateMatrixToPlaces S Y).map (AutomorphicRepresentationsGL.ev w) = if w ∈ S then Y.map (AutomorphicRepresentationsGL.ev w) else 1 := by
  split_ifs with h <;> refine Matrix.ext fun i j => ?_
  · change AutomorphicRepresentationsGL.ev w (truncateMatrixToPlaces S Y i j) = AutomorphicRepresentationsGL.ev w (Y i j)
    simp [truncateMatrixToPlaces, ev_finsetIdempotentAdele, h]
  · change AutomorphicRepresentationsGL.ev w (truncateMatrixToPlaces S Y i j) = (1 : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (Fv E w)) i j
    simp [truncateMatrixToPlaces, ev_finsetIdempotentAdele, h, Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w)]
def oneAddSmulInvOnPlaces (S : Finset (Pl E)) (c : E) (Y : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) :=
  Matrix.of fun i j => AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun w => if w ∈ S then
    ((1 + AutomorphicRepresentationsGL.ev w (algebraMap E _ c) • Y.map (AutomorphicRepresentationsGL.ev w))⁻¹) i j else 0) (by
      filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with w hw
      rw [if_neg (by simpa using hw)]; simp)
theorem map_ev_oneAddSmulInvOnPlaces (S : Finset (Pl E)) (c : E) (Y : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (w : Pl E) :
    (oneAddSmulInvOnPlaces S c Y).map (AutomorphicRepresentationsGL.ev w) =
    if w ∈ S then (1 + AutomorphicRepresentationsGL.ev w (algebraMap E _ c) • Y.map (AutomorphicRepresentationsGL.ev w))⁻¹ else 0 := by
  split_ifs with h <;> refine Matrix.ext fun i j => ?_
  · rw [Matrix.map_apply]; simp only [oneAddSmulInvOnPlaces, Matrix.of_apply]; exact (AutomorphicRepresentationsGL.ev_mk' _ _ w).trans (if_pos h)
  · rw [Matrix.map_apply]; simp only [oneAddSmulInvOnPlaces, Matrix.of_apply]; exact (AutomorphicRepresentationsGL.ev_mk' _ _ w).trans (if_neg h)
end cons
end ThetaMeasures.WeakApproximationDensity
