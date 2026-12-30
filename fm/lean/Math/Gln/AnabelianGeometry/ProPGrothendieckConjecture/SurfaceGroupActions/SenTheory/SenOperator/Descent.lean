import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Uniqueness

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime]
theorem norm_mul_intCast_le_inv_prime₂ (w : ℤ) {x : ℂ_[p]} (h : ‖x‖ ≤ (p : ℝ)⁻¹) : ‖x * w‖ ≤ (p : ℝ)⁻¹ := by
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ w)).trans h
theorem exp_mul_intCast_eq_zpow (ex : PadicExponential) (hp : p ≠ 2) {x : ℂ_[p]} (h : ‖x‖ ≤ (p : ℝ)⁻¹) (w : ℤ) : exp (x * w) = exp x ^ w := by
  have a : ∀ w : ℤ, exp (x * (w + 1 : ℤ)) = exp (x * w) * exp x := fun w => by
    rw [← ((ex p ℂ_[p] hp (by simp)).1 _ _ (norm_mul_intCast_le_inv_prime₂ w h) h).2.2 (Commute.all _ _)]; push_cast; ring_nf
  have z := (exp_unit ex hp (by simp) h).ne_zero
  induction w using Int.induction_on with
  | zero => simp
  | succ n ih => rw [a, ih, zpow_add_one₀ z]
  | pred n ih => rw [zpow_sub_one₀ z, ← ih, eq_mul_inv_iff_mul_eq₀ z, ← a, sub_add_cancel]
variable {X : ClosedCurveField p} {V : X.ValuationRings} {d : ℕ} {ρ : X.Au → Matrix (Fin d) (Fin d) ℤ_[p]}
variable (p) in
def integerDiagonalMatrix (w : Fin d → ℤ) : Mx (Fin d) ℂ_[p] := Matrix.diagonal fun i => (w i : ℂ_[p])
theorem exp_smul_integerDiagonalMatrix (ex : PadicExponential) (hp : p ≠ 2) (w : Fin d → ℤ) {l c : ℤ_[p]} (h : ‖l‖ < 1) (e : exp (l : ℚ_[p]) = c) :
    exp ((l : ℚ_[p]) • integerDiagonalMatrix p w) = Matrix.diagonal fun i => zC p c ^ w i := by
  have n : ‖zC p l‖ ≤ (p : ℝ)⁻¹ := (norm_algebraMap' ℂ_[p] (l : ℚ_[p])).trans_le (norm_coe_le_inv_prime_of_norm_lt_one h)
  have e1 : (l : ℚ_[p]) • integerDiagonalMatrix p w = Matrix.diagonal fun i => zC p l * w i := by
    exact (Matrix.diagonal_smul (l : ℚ_[p]) fun i => (w i : ℂ_[p])).symm.trans (congrArg Matrix.diagonal (funext fun i => Algebra.smul_def (l : ℚ_[p]) (w i : ℂ_[p])))
  rw [e1]
  refine (Matrix.exp_diagonal _).trans (congrArg _ (funext fun i => ?_))
  rw [← (exp_zC_eq_zC_iff ex hp h).2 e, ← exp_mul_intCast_eq_zpow ex hp n]
  exact exp_nat ex hp ((pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp)) (by simp) (Pi.evalRingHom (fun _ => ℂ_[p]) i) (continuous_apply i)
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => norm_mul_intCast_le_inv_prime₂ _ n) (norm_mul_intCast_le_inv_prime₂ _ n)
theorem Ht_iff_exists_isExponentialBasis (ex : PadicExponential) (hp : p ≠ 2) (w : Fin d → ℤ) : X.IsHodgeTateAtValuation ρ V w ↔ ∃ P, IsExponentialBasis X V ρ P (integerDiagonalMatrix p w) := by
  refine exists_congr fun P => ⟨fun h => EventuallyInStabilizer.mono h fun s k l a b => ?_, fun h => (EventuallyInStabilizer.and h (eventuallyInStabilizer_exists_small_exp_eq_chi ex hp one_pos)).mono fun s ⟨k, l, a, b, _⟩ => ?_⟩
  · rw [exp_smul_integerDiagonalMatrix ex hp w a b]; exact k
  · have := k l a b
    rw [exp_smul_integerDiagonalMatrix ex hp w a b] at this; exact this
theorem exists_conj_integer_diagonal_of_map (ld : IntegralEigenbasisCriterion) {K C : Type} [Field K] [Field C] [CharZero K] [CharZero C] (f : K →+* C) (w : Fin d → ℤ) (A : Matrix (Fin d) (Fin d) K)
    (h : ∃ P : GL (Fin d) C, A.map f * P = P * Matrix.diagonal fun i => (w i : C)) : ∃ P : GL (Fin d) K, A * P = P * Matrix.diagonal fun i => (w i : K) := by
  obtain ⟨h1, h2⟩ := (ld C d w _).1 h
  refine (ld K d w _).2 ⟨Polynomial.map_injective f f.injective ?_, Matrix.map_injective f.injective ?_⟩
  · rw [← Matrix.charpoly_map, h1]; simp [Polynomial.map_prod]
  · have := map_aeval_eq_aeval_map (φ := f) (ψ := f.mapMatrix (m := Fin d)) (RingHom.ext fun a => (Matrix.diagonal_map (map_zero f)).symm) (∏ k ∈ Finset.univ.image w, (Polynomial.X - (k : K[X]))) A
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, Polynomial.map_intCast] at this
    exact (this.trans h2).trans (map_zero f.mapMatrix).symm
end
theorem un_of_ld_ex_dc_ev_tb (ld : IntegralEigenbasisCriterion) : PadicExponential → Decompletion₂ → PlaceValuesAndConjugacy → TateBound₃ → SenOperatorUnique := by
  intro ex dc ev tb p _ X hp d S ρ V r v
  refine ⟨fun Θ Ξ => Sn_unique ex dc ev tb hp r v, fun w => (Ht_iff_exists_isExponentialBasis ex hp w).trans ⟨fun ⟨P, h⟩ => ?_, fun ⟨Θ, h, Q, q⟩ => ?_⟩⟩
  · have q : P.1 * integerDiagonalMatrix p w * P⁻¹.1 * P = P * integerDiagonalMatrix p w := Units.inv_mul_cancel_right _ _
    exact ⟨_, (Sn_iff_exists_isExponentialBasis ex hp).2 ⟨P, _, q, h⟩, P, q⟩
  obtain ⟨P, A, a, h⟩ := (Sn_iff_exists_isExponentialBasis ex hp).1 h
  obtain ⟨T, hT, k⟩ := eventually_res_smul_eq_of_isExponentialBasis ex ev tb hp r v h
  let J := (X.PointwiseFixingSubgroup T ⊓ MulAction.stabilizer X.Au V).map X.res
  let K := FixedPoints.subfield J ℂ_[p]
  let A' : Matrix (Fin d) (Fin d) K := fun i j => ⟨A i j, fun ⟨_, s, hs, e⟩ => by subst e; exact congrFun (congrFun (k s hs.1 hs.2) i) j⟩
  let Q' : (Mx (Fin d) ℂ_[p])ˣ := Q
  let Θ' : Mx (Fin d) ℂ_[p] := Θ
  have q' : Θ' * Q' = Q' * integerDiagonalMatrix p w := q
  have a' : Θ' * P = P * A := a
  have e : A * (P⁻¹ * Q').1 = (P⁻¹ * Q').1 * integerDiagonalMatrix p w := by
    rw [Units.val_mul, mul_assoc, ← q', Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← a', mul_assoc, Units.mul_inv_cancel_left]
  obtain ⟨R, hR⟩ := exists_conj_integer_diagonal_of_map ld K.subtype w A' ⟨P⁻¹ * Q', e⟩
  let f : Matrix (Fin d) (Fin d) K →+* Mx (Fin d) ℂ_[p] := K.subtype.mapMatrix
  let R' : (Mx (Fin d) ℂ_[p])ˣ := Units.map f.toMonoidHom R
  have e2 : A * R' = R' * integerDiagonalMatrix p w := by
    have := congrArg f hR
    rw [map_mul, map_mul] at this
    refine this.trans (congrArg (f R * ·) ((Matrix.diagonal_map (map_zero _)).trans (congrArg _ (funext fun i => map_intCast K.subtype _))))
  refine ⟨P * R', (EventuallyInStabilizer.and h (R := fun s => X.res s • R'.1 = R') ⟨T, hT, fun s s1 s2 => Matrix.ext fun i j => (R.1 i j).2 ⟨_, s, ⟨s1, s2⟩, rfl⟩⟩).mono fun s ⟨b, c⟩ l l1 l2 => ?_⟩
  rw [Units.val_mul, smul_mul', ← mul_assoc, b l l1 l2, c, mul_assoc, mul_assoc, exp_smul_mul_unit_eq_unit_mul_exp_smul R' e2]
end ProPGrothendieck.SenTheoryCharts
