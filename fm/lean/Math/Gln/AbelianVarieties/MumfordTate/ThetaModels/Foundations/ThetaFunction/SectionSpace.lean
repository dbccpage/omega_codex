import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.Section

namespace Abc.ThetaFunction

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : RealVector n → ℂ} {m : ℕ}

section

theorem expPiI_intCast_eq_zpow (k : ℤ) : expPiI k = (-1) ^ k := by
  rw [expPiI, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem expPiI_congr {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : expPiI s = expPiI t := by
  rw [h, expPiI_add, show (2 * k : ℂ) = (2 * k : ℤ) by
    push_cast; rfl, expPiI_intCast_eq_zpow, _root_.zpow_mul]
  simp

theorem isAlgebraic_expPiI_ratCast (r : ℚ) : IsAlgebraic ℚ (expPiI r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [expPiI, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num *
    (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ),
      ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : RealVector n) (l l' : (n → ℤ) × (n → ℤ))

theorem realSymplectic_add_fst :
    realSymplectic (a + b) c = realSymplectic a c + realSymplectic b c := by
      simp [realSymplectic]; ring

theorem realSymplectic_add_snd :
    realSymplectic a (b + c) = realSymplectic a b + realSymplectic a c := by
      simp [realSymplectic]; ring

theorem realSymplectic_smul_fst (t : ℝ) : realSymplectic (t • a) b = t * realSymplectic a b := by
  simp [realSymplectic]; ring

theorem realSymplectic_smul_snd (t : ℝ) : realSymplectic a (t • b) = t * realSymplectic a b := by
  simp [realSymplectic]; ring

theorem realSymplectic_neg_fst : realSymplectic (-a) b = -realSymplectic a b := by
  simp [realSymplectic]; ring

theorem realSymplectic_eq_neg_swap : realSymplectic a b = -realSymplectic b a := by
  simp [realSymplectic, dotProduct_comm]

theorem realSymplectic_self_eq_zero : realSymplectic a a = 0 := by
  simp [realSymplectic, dotProduct_comm]

theorem realSymplectic_latticeVector_eq_intCast :
    realSymplectic (latticeVector l) (latticeVector l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [realSymplectic, latticeVector, dotProduct]

omit [Fintype n] in
theorem latticeVector_add : latticeVector (l + l') = latticeVector l + latticeVector l' := by
  ext <;> simp [latticeVector]

omit [Fintype n] in
theorem latticeVector_zsmul (k : ℤ) : latticeVector (k • l) = (k : ℝ) • latticeVector l := by
  ext <;> simp [latticeVector]

omit [Fintype n] in
theorem latticeVector_zero : latticeVector (0 : (n → ℤ) × (n → ℤ)) = 0 := by
  ext <;> simp [latticeVector]

theorem levelTranslate_one_zero (F : RealVector n → ℂ) : levelTranslate 1 0 F = F := by
  funext a; simp [levelTranslate, realSymplectic, expPiI]

theorem levelTranslate_one_smul (z : ℂ) (F : RealVector n → ℂ) :
    levelTranslate 1 a (z • F) = z • levelTranslate 1 a F := by
  funext a; simp [levelTranslate]; ring

theorem levelTranslate_one_sum {ι : Type} (s : Finset ι) (F : ι → RealVector n → ℂ) :
    levelTranslate 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, levelTranslate 1 a (F i) := by
  funext a; simp [levelTranslate, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : RealVector n}

theorem isRationalVector_latticeVector (l : (n → ℤ) × (n → ℤ)) :
    IsRationalVector (latticeVector l) := ⟨1, l, one_ne_zero, by simp⟩

theorem isRationalVector_add (ha : IsRationalVector a) (hb : IsRationalVector b) :
    IsRationalVector (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [latticeVector_add, latticeVector_zsmul, latticeVector_zsmul, ← h₂, ← h₄]
  push_cast
  module

theorem isRationalVector_intCast_smul (ha : IsRationalVector a) (k : ℤ) :
    IsRationalVector ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [latticeVector_zsmul, ← h₂, smul_comm]⟩

theorem realCharacteristic_eq_smul_latticeVector (b : LevelIndex n m) :
    realCharacteristic b = (m : ℝ)⁻¹ • latticeVector (integralLift b) := by
  ext <;> simp [realCharacteristic, latticeVector, integralLift, div_eq_inv_mul]

theorem exists_smul_realCharacteristic_eq (b : LevelIndex n m) :
    ∃ l, (m : ℝ) • realCharacteristic b = latticeVector l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, latticeVector_zero]⟩
  · exact ⟨integralLift b, by
      rw [realCharacteristic_eq_smul_latticeVector, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem isRationalVector_realCharacteristic (b : LevelIndex n m) :
    IsRationalVector (realCharacteristic b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by
      rw [realCharacteristic_eq_smul_latticeVector]; simp [h, latticeVector_zero]⟩
  · exact (exists_smul_realCharacteristic_eq b).elim fun l hl => ⟨m, l, h, hl⟩

theorem exists_characteristic_integralLift_add [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : LevelIndex n m, ∀ c, ∃ l', integralLift c + l = integralLift (c + r) + (m : ℤ) • l' := by
  have k : ∀ z : ℤ, ∃ r : Fin m, ∀ c : Fin m, ∃ y : ℤ,
      (c : ℕ) + z = ((c + r : Fin m) : ℕ) + m * y := fun z => by
    have h : (0 : ℤ) < m := Int.natCast_pos.2 (NeZero.pos m)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z h.ne')
    refine ⟨⟨r, by have := Int.emod_lt_of_pos z h; omega⟩, fun c => ⟨z / m + (c + r) / m, ?_⟩⟩
    rw [Fin.val_add]
    push_cast
    linear_combination -Int.emod_add_mul_ediv z m - Int.emod_add_mul_ediv (c + r) m + hr
  choose r y h using k
  exact ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), fun c =>
    ⟨(fun i => y (l.1 i) (c.1 i), fun i => y (l.2 i) (c.2 i)),
      Prod.ext (funext fun i => h _ _) (funext fun i => h _ _)⟩⟩

end

theorem sum_integralLift_add [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : LevelIndex n m, φ (integralLift c + l) = ∑ c : LevelIndex n m, φ (integralLift c) := by
  obtain ⟨r, hr⟩ := exists_characteristic_integralLift_add (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : LevelIndex n m => φ (integralLift c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem isAlgebraic_expPiI_realSymplectic {a b : RealVector n} (ha : IsRationalVector a)
    (hb : IsRationalVector b) (k : ℤ) :
    IsAlgebraic ℚ (expPiI (k * realSymplectic a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := realSymplectic_latticeVector_eq_intCast l l'
  rw [← h₂, ← h₄, realSymplectic_smul_fst, realSymplectic_smul_snd] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * realSymplectic a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have j0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert isAlgebraic_expPiI_ratCast (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem sum_expPiI_realSymplectic_eq_zero [NeZero m] {c : LevelIndex n m} (hc : c ≠ 0) :
    ∑ b : LevelIndex n m,
      expPiI (-2 * realSymplectic (realCharacteristic b) (latticeVector (integralLift c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      realSymplectic (latticeVector l) (latticeVector (integralLift c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by
        rw [realSymplectic_latticeVector_eq_intCast]; simp [integralLift]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by
        rw [realSymplectic_latticeVector_eq_intCast]; simp [integralLift]⟩
  have k := sum_integralLift_add (m := m) (fun l =>
    expPiI (-2 * realSymplectic ((m : ℝ)⁻¹ • latticeVector l) (latticeVector (integralLift c))))
    (fun l l' => expPiI_congr (-(l'.1 ⬝ᵥ (integralLift c).2 - l'.2 ⬝ᵥ (integralLift c).1)) (by
      rw [latticeVector_add, latticeVector_zsmul, smul_add, Int.cast_natCast, inv_smul_smul₀ m0,
        realSymplectic_add_fst, realSymplectic_latticeVector_eq_intCast]
      push_cast
      ring)) l
  simp only [latticeVector_add, smul_add, realSymplectic_add_fst, ofReal_add, mul_add, expPiI_add,
    ← Finset.sum_mul,
    ← realCharacteristic_eq_smul_latticeVector] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [realSymplectic_smul_fst, x₁, expPiI, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def latticeAction (l : (n → ℤ) × (n → ℤ)) (F : RealVector n → ℂ) : RealVector n → ℂ :=
  expPiI (l.1 ⬝ᵥ l.2 : ℤ) • levelTranslate 1 (latticeVector l) F

theorem levelTranslate_latticeAction (l l' : (n → ℤ) × (n → ℤ)) (F : RealVector n → ℂ) :
    levelTranslate 1 (latticeVector l) (latticeAction l' F) = expPiI
      (l.1 ⬝ᵥ l.2 : ℤ) • latticeAction (l' + l) F := by
  rw [latticeAction, latticeAction, levelTranslate_one_smul, levelTranslate_levelTranslate,
    smul_smul, smul_smul, ← expPiI_add, ← expPiI_add, latticeVector_add, add_comm (latticeVector l),
    realSymplectic_latticeVector_eq_intCast]
  congr 1
  refine expPiI_congr (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem latticeAction_add_smul (hm : Even m) (hl : ∀ l,
    levelTranslate 1 ((m : ℝ) • latticeVector l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : latticeAction (l + (m : ℤ) • l') F = latticeAction l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [latticeAction, ← hl l', levelTranslate_levelTranslate, smul_smul, ← expPiI_add]
  rw [latticeAction, latticeVector_add, latticeVector_zsmul, Int.cast_natCast,
    realSymplectic_smul_fst, realSymplectic_latticeVector_eq_intCast]
  congr 1
  refine expPiI_congr (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def eigenPart (b : LevelIndex n m) (F : RealVector n → ℂ) : RealVector n → ℂ :=
  ∑ c : LevelIndex n m,
    expPiI (-2 * realSymplectic (realCharacteristic b)
    (latticeVector (integralLift c))) • latticeAction (integralLift c) F

theorem sum_eigenPart [NeZero m] :
    ∑ b : LevelIndex n m, eigenPart b F = (Fintype.card (LevelIndex n m) : ℂ) • F := by
  simp only [eigenPart]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, sum_expPiI_realSymplectic_eq_zero hc, zero_smul]) (by simp)]
  have : integralLift (0 : LevelIndex n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, latticeAction, latticeVector_zero, levelTranslate_one_zero, realSymplectic,
    expPiI_zero]

theorem exists_eigenPart_eq_smul [NeZero m] (h : IsPeriodMatrix Ω) (hm : Even m)
    (hF : IsHolomorphicSection Ω 1 F)
    (hl : ∀ l, levelTranslate 1 ((m : ℝ) • latticeVector l) F = F) (b : LevelIndex n m) :
    ∃ c : ℂ, eigenPart b F = c • levelTranslate 1 (realCharacteristic b) (realTheta Ω) := by
  have h₁ : IsHolomorphicSection Ω 1 (eigenPart b F) :=
    Finset.sum_induction _ _ (fun _ _ => IsHolomorphicSection.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.levelTranslate h _).smul _).smul _
  obtain ⟨u, hu⟩ := exists_smul_realCharacteristic_eq b
  have h₂ : ∀ l, levelTranslate 1 (latticeVector l) (eigenPart b F) = expPiI
    (l.1 ⬝ᵥ l.2 : ℤ) • expPiI (2 * realSymplectic (realCharacteristic b)
    (latticeVector l)) • eigenPart b F := by
    intro l
    rw [eigenPart, levelTranslate_one_sum, ← sum_integralLift_add (fun c =>
      expPiI (-2 * realSymplectic (realCharacteristic b) (latticeVector c)) • latticeAction c F)
        (fun c c' => by
      rw [latticeAction_add_smul hm hl]
      congr 1
      refine expPiI_congr (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [latticeVector_add, latticeVector_zsmul, realSymplectic_add_snd, realSymplectic_smul_snd,
        ← realSymplectic_smul_fst, Int.cast_natCast, hu,
        realSymplectic_latticeVector_eq_intCast]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [levelTranslate_one_smul, levelTranslate_latticeAction, smul_comm,
      smul_smul (expPiI (2 * _)), ← expPiI_add, latticeVector_add, realSymplectic_add_snd]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ :=
    h.exists_eq_smul_realTheta (h₁.levelTranslate h (-realCharacteristic b)) fun l => by
    have e := congrArg (levelTranslate 1 (-realCharacteristic b)) (h₂ l)
    rw [levelTranslate_levelTranslate, levelTranslate_one_smul, levelTranslate_one_smul,
      expPiI_intCast_eq_zpow, smul_comm, ← inv_smul_eq_iff₀ (expPiI_ne_zero _)] at e
    rw [← e, levelTranslate_levelTranslate, add_comm, smul_smul,
      realSymplectic_eq_neg_swap (latticeVector l), realSymplectic_neg_fst]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (expPiI_ne_zero _), ← expPiI_add]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← levelTranslate_one_smul, ← hc, levelTranslate_levelTranslate, realSymplectic_neg_fst,
    realSymplectic_self_eq_zero, add_neg_cancel, levelTranslate_one_zero]
  simp [expPiI_zero]

end

theorem IsPeriodMatrix.exists_eq_sum_levelTranslate (h : IsPeriodMatrix Ω) (hm : Even m)
    (h0 : m ≠ 0) (hF : IsHolomorphicSection Ω 1 F)
    (hl : ∀ l, levelTranslate 1 ((m : ℝ) • latticeVector l) F = F) :
    ∃ c : LevelIndex n m → ℂ, F = ∑ b, c b • levelTranslate 1 (realCharacteristic b)
      (realTheta Ω) := by
  have := NeZero.mk h0
  choose c hc using exists_eigenPart_eq_smul h hm hF hl
  have k : (Fintype.card (LevelIndex n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (LevelIndex n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, sum_eigenPart, inv_smul_smul₀ k]

theorem IsPeriodMatrix.thetaCoordinate_zero_eq_smul_iff (h : IsPeriodMatrix Ω)
    (h' : IsPeriodMatrix Ω') (h0 : m ≠ 0) (c : ℂ) :
    thetaCoordinate m Ω 0 = c • thetaCoordinate m Ω' 0 ↔
    ∀ l, realTheta Ω ((m : ℝ)⁻¹ • latticeVector l) = c * realTheta Ω'
      ((m : ℝ)⁻¹ • latticeVector l) := by
  have := NeZero.mk h0
  have e : ∀ W b, thetaCoordinate m W 0 b = realTheta W (realCharacteristic (n := n) b) :=
    fun W b => by simp [thetaCoordinate, levelTranslate, realSymplectic, expPiI_zero]
  refine ⟨fun k l => ?_, fun k => funext fun b => by
    rw [Pi.smul_apply, e, e, realCharacteristic_eq_smul_latticeVector, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := exists_characteristic_integralLift_add (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show integralLift (0 : LevelIndex n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.levelTranslate_latticeVector_realTheta l') (realCharacteristic r)
  have k₃ := congrFun (h'.levelTranslate_latticeVector_realTheta l') (realCharacteristic r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, latticeVector_add, latticeVector_zsmul, smul_add, Int.cast_natCast,
    inv_smul_smul₀ (NeZero.ne _), ← realCharacteristic_eq_smul_latticeVector]
  simp only [levelTranslate, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (expPiI_ne_zero _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end Abc.ThetaFunction

namespace Abc.ThetaFunction

open Complex
section
open Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : RealVector n → ℂ} {m : ℕ}

noncomputable def characterPart (m : ℕ) (β : RealVector n) (F : RealVector n → ℂ) :
    RealVector n → ℂ :=
  ∑ c : LevelIndex n m,
    expPiI (-2 * realSymplectic β (latticeVector (integralLift c))) • latticeAction
    (integralLift c) F

theorem twistedShift_add_smul (hm : Even m) (hl : ∀ l,
    levelTranslate 1 ((m : ℝ) • latticeVector l) F = F) {β : RealVector n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = latticeVector u) (c c' : (n → ℤ) × (n → ℤ)) :
    expPiI (-2 * realSymplectic β (latticeVector (c + (m : ℤ) • c'))) • latticeAction
      (c + (m : ℤ) • c') F =
      expPiI (-2 * realSymplectic β (latticeVector c)) • latticeAction c F := by
  rw [latticeAction_add_smul hm hl]
  congr 1
  refine expPiI_congr (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [latticeVector_add, latticeVector_zsmul, realSymplectic_add_snd, realSymplectic_smul_snd,
    ← realSymplectic_smul_fst, Int.cast_natCast, hu,
    realSymplectic_latticeVector_eq_intCast]
  push_cast
  ring

theorem exists_eigenPart_eq_smul_translate [NeZero m] (h : IsPeriodMatrix Ω) (hm : Even m)
    (hF : IsHolomorphicSection Ω 1 F)
    (hl : ∀ l, levelTranslate 1 ((m : ℝ) • latticeVector l) F = F) {β : RealVector n} {u : (n →
      ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = latticeVector u) :
      ∃ c : ℂ, characterPart m β F = c • levelTranslate 1 β (realTheta Ω) := by
  have h₁ : IsHolomorphicSection Ω 1 (characterPart m β F) :=
    Finset.sum_induction _ _ (fun _ _ => IsHolomorphicSection.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.levelTranslate h _).smul _).smul _
  have h₂ : ∀ l, levelTranslate 1 (latticeVector l) (characterPart m β F) =
      expPiI (l.1 ⬝ᵥ l.2 : ℤ) • expPiI (2 * realSymplectic β (latticeVector l)) • characterPart m β
        F := by
    intro l
    rw [characterPart, levelTranslate_one_sum, ← sum_integralLift_add (fun c =>
      expPiI (-2 * realSymplectic β (latticeVector c)) • latticeAction c F)
        (twistedShift_add_smul hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [levelTranslate_one_smul, levelTranslate_latticeAction, smul_comm,
      smul_smul (expPiI (2 * _)), ← expPiI_add, latticeVector_add, realSymplectic_add_snd]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.exists_eq_smul_realTheta (h₁.levelTranslate h (-β)) fun l => by
    have e := congrArg (levelTranslate 1 (-β)) (h₂ l)
    rw [levelTranslate_levelTranslate, levelTranslate_one_smul, levelTranslate_one_smul,
      expPiI_intCast_eq_zpow, smul_comm, ← inv_smul_eq_iff₀ (expPiI_ne_zero _)] at e
    rw [← e, levelTranslate_levelTranslate, add_comm, smul_smul,
      realSymplectic_eq_neg_swap (latticeVector l), realSymplectic_neg_fst]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (expPiI_ne_zero _), ← expPiI_add]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← levelTranslate_one_smul, ← hc, levelTranslate_levelTranslate, realSymplectic_neg_fst,
    realSymplectic_self_eq_zero, add_neg_cancel, levelTranslate_one_zero]
  simp [expPiI_zero]

omit [Fintype n] [DecidableEq n] in
theorem latticePoint_injective : Function.Injective (latticeVector (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem eq_of_lift_eq_add_smul {c c' : LevelIndex n m} {l : (n → ℤ) × (n →
    ℤ)} (e : integralLift c = integralLift c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end

end Abc.ThetaFunction
