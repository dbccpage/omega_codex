import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.EigenvalueSum
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Uniqueness


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open ProPGrothendieck.SenTheoryCharts

section
variable {p : ℕ} [Fact p.Prime]

private theorem hasSum_fromBlocks_diagonal {ι κ : Type} {f : ℕ → Matrix ι ι ℂ_[p]} {g : ℕ → Matrix κ κ ℂ_[p]} {a : Matrix ι ι ℂ_[p]} {b : Matrix κ κ ℂ_[p]}
    (hf : HasSum f a) (hg : HasSum g b) : HasSum (fun n => fromBlocks (f n) 0 0 (g n)) (fromBlocks a 0 0 b) := by
  refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => ?_
  rcases i with i | i <;> rcases j with j | j
  · exact Pi.hasSum.1 (Pi.hasSum.1 hf i) j
  · exact hasSum_zero
  · exact hasSum_zero
  · exact Pi.hasSum.1 (Pi.hasSum.1 hg i) j

private theorem fromBlocks_diagonal_pow_eq {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (a : Matrix ι ι ℂ_[p]) (b : Matrix κ κ ℂ_[p]) (n : ℕ) :
    fromBlocks a 0 0 b ^ n = fromBlocks (a ^ n) 0 0 (b ^ n) := by
  induction n with
  | zero => simp [fromBlocks_one]
  | succ n ih => rw [pow_succ, ih, fromBlocks_multiply, pow_succ, pow_succ]; simp

private theorem summable_expSeries_of_exp_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] (x : Matrix ι ι ℂ_[p]) (h : exp x ≠ 0) :
    Summable fun n : ℕ => (n.factorial : ℚ_[p])⁻¹ • x ^ n := by
  by_contra hs
  exact h (by rw [exp_eq_tsum ℚ_[p]]; exact tsum_eq_zero_of_not_summable hs)

private theorem exp_fromBlocks_diagonal {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (a : Matrix ι ι ℂ_[p]) (b : Matrix κ κ ℂ_[p])
    (ha : Summable fun n : ℕ => (n.factorial : ℚ_[p])⁻¹ • a ^ n) (hb : Summable fun n : ℕ => (n.factorial : ℚ_[p])⁻¹ • b ^ n) :
    exp (fromBlocks a 0 0 b) = fromBlocks (exp a) 0 0 (exp b) := by
  simp only [exp_eq_tsum ℚ_[p]]
  have e : (fun n : ℕ => (n.factorial : ℚ_[p])⁻¹ • fromBlocks a 0 0 b ^ n) =
      fun n => fromBlocks ((n.factorial : ℚ_[p])⁻¹ • a ^ n) 0 0 ((n.factorial : ℚ_[p])⁻¹ • b ^ n) := by
    funext n; rw [fromBlocks_diagonal_pow_eq, fromBlocks_smul, smul_zero, smul_zero]
  rw [e]; exact (hasSum_fromBlocks_diagonal ha.hasSum hb.hasSum).tsum_eq

private theorem scalar_unit_apply {α : Type} [Semiring α] (x : α) (i j : Unit) : scalar Unit x i j = x := by cases i; cases j; simp

private theorem hasSum_expSeries_scalar_unit (z : ℂ_[p]) (hz : HasSum (fun n : ℕ => (n.factorial : ℚ_[p])⁻¹ • z ^ n) (exp z)) :
    HasSum (fun n : ℕ => (n.factorial : ℚ_[p])⁻¹ • scalar Unit z ^ n) (scalar Unit (exp z)) := by
  refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => ?_
  simpa only [← map_pow, Matrix.smul_apply, scalar_unit_apply] using hz

private theorem exp_scalar_unit (z : ℂ_[p]) (hz : HasSum (fun n : ℕ => (n.factorial : ℚ_[p])⁻¹ • z ^ n) (exp z)) :
    exp (scalar Unit z) = scalar Unit (exp z) := by
  rw [exp_eq_tsum ℚ_[p]]
  exact (hasSum_expSeries_scalar_unit z hz).tsum_eq

private theorem exp_intCast_mul_eq_zpow_atEveryPrime (hp : 2 ≤ p) {x : ℂ_[p]} (hx : ‖x‖ ≤ ((p : ℝ)⁻¹ ^ 2)) (k : ℤ) : exp ((k : ℂ_[p]) * x) = exp x ^ k := by
  have ex := (ex_holds₂_atEveryPrime p ℂ_[p] hp (by simp)).1
  have hn : ∀ n : ℕ, ‖(n : ℂ_[p]) * x‖ ≤ ((p : ℝ)⁻¹ ^ 2) := fun n => (norm_mul_le _ _).trans (by
    have := IsUltrametricDist.norm_natCast_le_one ℂ_[p] n
    nlinarith [norm_nonneg x, norm_nonneg (n : ℂ_[p])])
  have he : ∀ n : ℕ, exp ((n : ℂ_[p]) * x) = exp x ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, (ex _ _ (hn n) hx).2.2 (Commute.all _ _), ih, pow_succ]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using he n
  · have h1 : ‖-((n : ℂ_[p]) * x)‖ ≤ ((p : ℝ)⁻¹ ^ 2) := by rw [norm_neg]; exact hn n
    have := (ex _ _ h1 (hn n)).2.2 (Commute.all _ _)
    rw [neg_add_cancel, exp_zero, he] at this
    rw [_root_.zpow_neg, zpow_natCast, ← eq_inv_of_mul_eq_one_left this.symm]
    push_cast; ring_nf

private theorem exp_conj_generalLinearGroup {n : Type} [Fintype n] [DecidableEq n] (P : GL n ℂ_[p]) (x : Matrix n n ℂ_[p]) :
    exp (P.1 * x * P⁻¹.1) = P.1 * exp x * P⁻¹.1 := by
  show exp (ConjAct.toConjAct P • x) = ConjAct.toConjAct P • exp x
  rw [exp_eq_tsum ℚ_[p]]
  simp only [← tsum_const_smul', smul_comm (ConjAct.toConjAct P), smul_pow']

private theorem algebraMap_units_zpow_eq_zC_zpow (u : ℤ_[p]ˣ) (k : ℤ) : algebraMap ℚ_[p] ℂ_[p] (((u ^ k : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = zC p (u : ℤ_[p]) ^ k := by
  change zC p ((u ^ k : ℤ_[p]ˣ) : ℤ_[p]) = _
  have := Units.coe_map (zC p : ℤ_[p] →* ℂ_[p]) (u ^ k)
  rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map] at this
  simpa using this.symm

theorem senEigenvectors_of_senTheoryOnInertia_atEveryPrime : SenTheoryOnInertiaAtEveryPrime → SenEigenvectorsAtEveryPrime := by
  intro se p _ H ι _ _ ρ Θ k u hp hH hρ hS hu
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · funext i; exact (IsEmpty.false i).elim
  obtain ⟨Θ', -, hΘ'⟩ := se p H hp hH
  set c : H → ℚ_[p] := fun s => (((cH s ^ k : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) with hc
  have c1 : c 1 = 1 := by simp [hc, cH]
  have cm : ∀ s t, c (s * t) = c s * c t := fun s t => by simp [hc, cH, mul_zpow]
  let ρ' : H →* Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℚ_[p] :=
    { toFun := fun s => fromBlocks (ρ s) 0 0 (scalar Unit (c s))
      map_one' := by simp only [map_one, c1, fromBlocks_one]
      map_mul' := fun s t => by rw [fromBlocks_multiply, map_mul, cm, map_mul]; simp }
  have hc0 : Continuous fun s : H => ((cH s : ℤ_[p]ˣ) : ℤ_[p]) := (inertiaCyclotomicChar_cont (p := p)).comp continuous_subtype_val
  have hck : Continuous c := by
    have hci : Continuous fun s : H => ((cH s⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := hc0.comp continuous_inv
    have hco : Continuous (fun x : ℤ_[p] => (x : ℚ_[p])) := by exact continuous_subtype_val
    refine hco.comp ?_
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · refine ((continuous_pow n).comp hc0).congr fun s => ?_
      simp
    · refine (hci.pow n).congr fun s => ?_
      simp [cH, _root_.zpow_neg]
  have hρ' : Continuous ρ' := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    rcases i with i | i <;> rcases j with j | j
    · exact (continuous_apply j).comp ((continuous_apply i).comp hρ)
    · exact continuous_const
    · exact continuous_const
    · show Continuous fun s => scalar Unit (c s) i j
      simpa only [scalar_unit_apply] using hck
  have hbc : ∀ s, bc (ρ' s) = fromBlocks (bc (ρ s)) 0 0 (scalar Unit (zC p (cH s : ℤ_[p]) ^ k)) := fun s => by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · simp [ρ', bc]
    · simp [ρ', bc]
    · show algebraMap ℚ_[p] ℂ_[p] (scalar Unit (c s) i j) = scalar Unit (zC p (cH s : ℤ_[p]) ^ k) i j
      rw [scalar_unit_apply, scalar_unit_apply, hc, algebraMap_units_zpow_eq_zC_zpow]

  obtain ⟨P, hP⟩ := hS
  let P0 : GL (ι ⊕ Unit) ℂ_[p] := ⟨fromBlocks P.1 0 0 1, fromBlocks P⁻¹.1 0 0 1, by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
  let uc : Matrix ι Unit ℂ_[p] := of fun i _ => u i
  let U : GL (ι ⊕ Unit) ℂ_[p] := ⟨fromBlocks 1 uc 0 1, fromBlocks 1 (-uc) 0 1, by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
  let D : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ_[p] := fromBlocks Θ 0 0 (scalar Unit (k : ℂ_[p]))
  have ex := (ex_holds₂_atEveryPrime p ℂ_[p] hp (by simp)).1
  have hE : ∀ s : H, ∀ l : ℤ_[p], ‖l‖ < (p : ℝ)⁻¹ → exp (zC p l) = zC p (cH s : ℤ_[p]) → exp (zC p l • Θ) ≠ 0 →
      exp (zC p l • D) = fromBlocks (exp (zC p l • Θ)) 0 0 (scalar Unit (zC p (cH s : ℤ_[p]) ^ k)) := by
    intro s l hl he h0
    have nl : ‖zC p l‖ ≤ ((p : ℝ)⁻¹ ^ 2) := by rw [norm_zC₂]; exact norm_padicInt_coe_le_inv_prime_sq_atEveryPrime hl
    have nz : ‖zC p l * (k : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹ ^ 2) := (norm_mul_le _ _).trans (by
      have := IsUltrametricDist.norm_intCast_le_one ℂ_[p] k
      nlinarith [norm_nonneg (zC p l), norm_nonneg (k : ℂ_[p])])
    have e1 : zC p l • D = fromBlocks (zC p l • Θ) 0 0 (scalar Unit (zC p l * k)) := by
      have : zC p l • scalar Unit (k : ℂ_[p]) = scalar Unit (zC p l * k) := by
        ext i j; simp only [Matrix.smul_apply, scalar_unit_apply, smul_eq_mul]
      simp only [D, fromBlocks_smul, smul_zero, this]
    rw [e1, exp_fromBlocks_diagonal _ _ (summable_expSeries_of_exp_ne_zero _ h0) (hasSum_expSeries_scalar_unit _ (ex _ _ nz nz).1).summable, exp_scalar_unit _ (ex _ _ nz nz).1, mul_comm, exp_intCast_mul_eq_zpow_atEveryPrime hp nl, he]
  have h0 : ∀ s : H, ∀ l : ℤ_[p], bc (ρ s) * P.1.map (s.1 • ·) = exp (zC p l • Θ) * P → exp (zC p l • Θ) ≠ 0 := by
    intro s l h e
    rw [e, zero_mul] at h
    have i1 : bc (ρ s) * bc (ρ s⁻¹) = 1 := by
      simp only [bc, ← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have i2 : P.1.map (s.1 • ·) * P⁻¹.1.map (s.1 • ·) = 1 := by
      let σ : ℂ_[p] →+* ℂ_[p] := MulSemiringAction.toRingHom _ ℂ_[p] s.1
      change P.1.map σ * P⁻¹.1.map σ = 1
      rw [← Matrix.map_mul, Units.mul_inv]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have : (1 : Matrix ι ι ℂ_[p]) = 0 := by
      calc (1 : Matrix ι ι ℂ_[p]) = bc (ρ s) * (P.1.map (s.1 • ·) * P⁻¹.1.map (s.1 • ·)) * bc (ρ s⁻¹) := by rw [i2, mul_one, i1]
        _ = 0 := by rw [← mul_assoc, h, zero_mul, zero_mul]
    exact one_ne_zero this
  have hD : IsSenOperatorAtEveryPrime ρ' D := ⟨P0, by
    filter_upwards [hP] with s h1 l hl he
    have h1 := h1 l hl he
    have m0 : ∀ {m n : Type}, (0 : Matrix m n ℂ_[p]).map (fun x => s.1 • x) = 0 := fun {m n} => Matrix.map_zero _ (smul_zero _)
    have m1 : (1 : Matrix Unit Unit ℂ_[p]).map (fun x => s.1 • x) = 1 := Matrix.map_one _ (smul_zero _) (smul_one _)
    rw [hbc s, hE s l hl he (h0 s l h1)]
    show _ * (fromBlocks P.1 0 0 1).map (s.1 • ·) = _ * fromBlocks P.1 0 0 1
    rw [fromBlocks_map, fromBlocks_multiply, fromBlocks_multiply]
    simp [h1, m0, m1]⟩
  have hcol : ∀ s : H, (bc (ρ s) *ᵥ fun i => s.1 • u i) = zC p (cH s : ℤ_[p]) ^ k • u →
      bc (ρ s) * uc.map (s.1 • ·) = uc * scalar Unit (zC p (cH s : ℤ_[p]) ^ k) := by
    intro s h
    ext i j
    have := congrFun h i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, bc, Matrix.map_apply] at this
    simp only [bc, Matrix.mul_apply, Matrix.map_apply, uc, of_apply, scalar_unit_apply, Finset.univ_unique, Finset.sum_singleton]
    rw [this, mul_comm]
  have hD' : IsSenOperatorAtEveryPrime ρ' (U.1 * D * U⁻¹.1) := ⟨U * P0, by
    filter_upwards [hP, hu] with s h1 h2 l hl he
    have h1 := h1 l hl he
    have e3 : zC p l • (U.1 * D * U⁻¹.1) = U.1 * (zC p l • D) * U⁻¹.1 := by rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [e3, exp_conj_generalLinearGroup U (zC p l • D), hE s l hl he (h0 s l h1), hbc s, Units.val_mul,
      show ∀ A : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ_[p], U.1 * A * U⁻¹.1 * (U.1 * P0.1) = U.1 * A * P0.1 from fun A => by rw [mul_assoc (U.1 * A), Units.inv_mul_cancel_left]]
    let σ : ℂ_[p] →+* ℂ_[p] := MulSemiringAction.toRingHom _ ℂ_[p] s.1
    change _ * (U.1 * P0.1).map σ = _
    rw [Matrix.map_mul]
    show _ * ((fromBlocks 1 uc 0 1).map σ * (fromBlocks P.1 0 0 1).map σ) = fromBlocks 1 uc 0 1 * _ * fromBlocks P.1 0 0 1
    rw [fromBlocks_map, fromBlocks_map]
    have hc' := hcol s h2
    change bc (ρ s) * uc.map σ = _ at hc'
    change bc (ρ s) * P.1.map σ = _ at h1
    have m0 : ∀ {m n : Type}, (0 : Matrix m n ℂ_[p]).map σ = 0 := fun {m n} => Matrix.map_zero _ (map_zero σ)
    have m1 : ∀ {m : Type} [DecidableEq m], (1 : Matrix m m ℂ_[p]).map σ = 1 := fun {m _} => Matrix.map_one _ (map_zero σ) (map_one σ)
    simp [fromBlocks_multiply, hc', h1, m0, m1]⟩
  have e1 := ((hΘ' _ ρ' hρ').1 D).1 hD
  have e2 := ((hΘ' _ ρ' hρ').1 _).1 hD'
  have e3 : U.1 * D * U⁻¹.1 = D := e2.trans e1.symm
  have e : D * U.1 = U.1 * D := by
    calc D * U.1 = U.1 * D * U⁻¹.1 * U.1 := by rw [e3]
      _ = U.1 * D := by rw [mul_assoc, Units.inv_mul, mul_one]
  have e4 := congrArg toBlocks₁₂ e
  simp only [D, U, fromBlocks_multiply, toBlocks_fromBlocks₁₂, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at e4
  funext i
  have := congrFun (congrFun e4 i) ()
  have hk : (k : Matrix Unit Unit ℂ_[p]) PUnit.unit () = k := scalar_unit_apply (k : ℂ_[p]) () ()
  simp [Matrix.mul_apply, uc, scalar_unit_apply] at this
  rw [hk] at this
  simpa [mul_comm, mulVec, dotProduct] using this

end

end ProPGrothendieck.SurfaceGroupOuterActions.C
