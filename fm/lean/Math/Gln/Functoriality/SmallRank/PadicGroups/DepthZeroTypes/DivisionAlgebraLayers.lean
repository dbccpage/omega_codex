import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.InducedRepresentation
import Gln.Functoriality.SmallRank.PadicGroups.TameDivisionAlgebra.CliffordTheory
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
def NormExponent₂ (Q n : ℕ) : ℕ := ∑ i ∈ Finset.range n, Q ^ i
theorem Sx_mul_add_one_eq_add_pow (Q n : ℕ) : NormExponent₂ Q n * Q + 1 = NormExponent₂ Q n + Q ^ n := by
  induction n with
  | zero => simp [NormExponent₂]
  | succ n ih =>
    have : NormExponent₂ Q (n + 1) = NormExponent₂ Q n + Q ^ n := Finset.sum_range_succ _ _
    rw [this, add_mul, pow_succ]; omega
theorem iter_pow {K : Type} [CommMonoid K] {Q : ℕ} {z : K} (h : z ^ Q = z) (e : ℕ) : z ^ Q ^ e = z := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, pow_mul, ih, h]
theorem norm_fix {K : Type} [Field K] {Q n : ℕ} {a : K} (h : a ^ Q ^ n = a) (h0 : a ≠ 0) :
    (a ^ NormExponent₂ Q n) ^ Q = a ^ NormExponent₂ Q n := by
  have e : a ^ (NormExponent₂ Q n * Q + 1) = a ^ (NormExponent₂ Q n + Q ^ n) := by rw [Sx_mul_add_one_eq_add_pow]
  rw [pow_succ, pow_add, h, pow_mul] at e
  exact mul_right_cancel₀ h0 e

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)

def IsLayerConjugation (j : ℕ) (x : (LocalAlgebraAt B w)ˣ) (c : L.κ) (e : ℕ) : Prop := ∀ o : L.O, ∃ o' : L.O,
  (x : (LocalAlgebraAt B w)) * (((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o) = ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o' * x ∧ L.red o' = c * L.red o ^ (Ideal.absNorm w.asIdeal) ^ e

theorem pow_card (y : L.κ) : y ^ (Ideal.absNorm w.asIdeal) ^ n = y := by
  rw [← L.card]; exact FiniteField.pow_card y

theorem IsLayerConjugation.mul {j : ℕ} {x y : (LocalAlgebraAt B w)ˣ} {c c' : L.κ} {e e' : ℕ} (a : IsLayerConjugation L j x c e) (b : IsLayerConjugation L j y c' e') :
    IsLayerConjugation L j (x * y) (c * c' ^ (Ideal.absNorm w.asIdeal) ^ e) (e + e') := fun o => by
  obtain ⟨o₁, h₁, r₁⟩ := b o
  obtain ⟨o₂, h₂, r₂⟩ := a o₁
  refine ⟨o₂, ?_, ?_⟩
  · rw [Units.val_mul, mul_assoc, h₁, ← mul_assoc _ _ (y : (LocalAlgebraAt B w)), h₂, mul_assoc]
  · rw [r₂, r₁, mul_pow, ← pow_mul, ← pow_add, ← mul_assoc, add_comm e]

include N
theorem vO {x : (LocalAlgebraAt B w)} (h : x ∈ L.O) : Valued.v (reducedNorm₂ n (Ew E w) x) ≤ 1 := (L.mem x).1 h
theorem P_mem (j : ℕ) : ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) ∈ L.O := (L.mem _).2 (by
  rw [valuation_reducedNorm_eq_exp_neg_order N, reducedNormOrder_uniformiser_pow N L, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by omega))
theorem unit_mem {g : (LocalAlgebraAt B w)ˣ} (h : dv n g = 0) : (g : (LocalAlgebraAt B w)) ∈ L.O := (L.mem _).2 (by rw [valuation_reducedNorm_eq_exp_neg_order N, h]; simp)
theorem red_unit {g : (LocalAlgebraAt B w)ˣ} (h : dv n g = 0) : L.red ⟨g, unit_mem N L h⟩ ≠ 0 :=
  (red_ne L).2 (by rw [valuation_reducedNorm_eq_exp_neg_order N, h]; simp)
theorem dv_eq_zero_of_red_ne_zero {g : (LocalAlgebraAt B w)ˣ} {x : L.O} (e : (g : (LocalAlgebraAt B w)) = x) (hx : L.red x ≠ 0) : dv n g = 0 :=
  reducedNormOrder_eq_of_valuation N (by rw [e, (red_ne L).1 hx]; simp)
theorem red_inv {g : (LocalAlgebraAt B w)ˣ} (h : dv n g = 0) (h' : dv n g⁻¹ = 0) :
    L.red ⟨(g⁻¹ : (LocalAlgebraAt B w)ˣ), unit_mem N L h'⟩ = (L.red ⟨g, unit_mem N L h⟩)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul]
  have : (⟨(g⁻¹ : (LocalAlgebraAt B w)ˣ), unit_mem N L h'⟩ * ⟨g, unit_mem N L h⟩ : L.O) = 1 :=
    Subtype.ext (by simp)
  rw [this, map_one]

theorem conj_mem (x : (LocalAlgebraAt B w)ˣ) (o : L.O) : (x : (LocalAlgebraAt B w)) * o * (x⁻¹ : (LocalAlgebraAt B w)ˣ) ∈ L.O := (L.mem _).2 (by
  rw [valuation_reducedNorm_mul N, valuation_reducedNorm_mul N, valuation_reducedNorm_eq_exp_neg_order N, valuation_reducedNorm_eq_exp_neg_order N, reducedNormOrder_inv N, mul_right_comm, ← WithZero.exp_add]
  simpa using vO N L o.2)

theorem Cj_P_one_s (j : ℕ) : IsLayerConjugation L j L.P 1 L.s := fun o => by
  refine ⟨⟨_, conj_mem N L L.P o⟩, ?_, ?_⟩
  · have c : (L.P : (LocalAlgebraAt B w)) * ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) = ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * L.P := by
      rw [← Units.val_mul, ← Units.val_mul, ← pow_succ', ← pow_succ]
    simp only [mul_assoc, Units.inv_mul, mul_one]
    rw [← mul_assoc, c, mul_assoc]
  · rw [one_mul]
    exact L.frob o _ (by simp)

theorem Cj_P_inv_one (hn : 0 < n) (j : ℕ) : IsLayerConjugation L j L.P⁻¹ 1 ((n - 1) * L.s) := fun o => by
  have m := conj_mem N L L.P⁻¹ o
  rw [inv_inv] at m
  refine ⟨⟨_, m⟩, ?_, ?_⟩
  · have c : ((L.P⁻¹ : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) = ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * (L.P⁻¹ : (LocalAlgebraAt B w)ˣ) := by
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      exact ((Commute.refl L.P).pow_right j).inv_left
    simp only [mul_assoc, Units.mul_inv, mul_one]
    rw [← mul_assoc, c, mul_assoc]
  · rw [one_mul]
    have := L.frob ⟨_, m⟩ o (by simp [mul_assoc])
    rw [this, ← pow_mul, ← pow_add]
    have e : L.s + (n - 1) * L.s = n * L.s := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; simp; ring
    rw [e, pow_mul]
    exact (iter_pow (pow_card L _) _).symm
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)

theorem Cj_one_one_zero (j : ℕ) : IsLayerConjugation L j 1 1 0 := fun o => ⟨o, by simp, by simp⟩

theorem IsLayerConjugation.pow {j : ℕ} {x : (LocalAlgebraAt B w)ˣ} {e : ℕ} (a : IsLayerConjugation L j x 1 e) (k : ℕ) : IsLayerConjugation L j (x ^ k) 1 (e * k) := by
  induction k with
  | zero => simpa using Cj_one_one_zero L j
  | succ k ih =>
    have := ih.mul L a
    rw [one_pow, mul_one] at this
    rwa [pow_succ, mul_add, mul_one]

include N
theorem exists_Cj_of_dv_eq_zero (hn : 0 < n) (j : ℕ) {h : (LocalAlgebraAt B w)ˣ} (h0 : dv n h = 0) :
    ∃ c : L.κ, c ≠ 0 ∧ c ^ NormExponent₂ (Ideal.absNorm w.asIdeal) n = 1 ∧ IsLayerConjugation L j h c 0 := by
  have m := unit_mem N L h0
  have hx := red_unit N L h0
  obtain ⟨y, a, b⟩ := conj_red N hn h ⟨h, m⟩ rfl hx j
  have h1 : dv n h⁻¹ = 0 := by rw [reducedNormOrder_inv N, h0, neg_zero]
  set u := L.red ⟨h, m⟩ with hu
  set e := (n - 1) * L.s * j with he
  refine ⟨u ^ (Ideal.absNorm w.asIdeal) ^ e * u⁻¹, mul_ne_zero (pow_ne_zero _ hx) (inv_ne_zero hx), ?_, fun o => ?_⟩
  · have f := norm_fix (pow_card L u) hx
    rw [mul_pow, inv_pow, ← pow_mul, mul_comm ((Ideal.absNorm w.asIdeal) ^ e), pow_mul, iter_pow f]
    exact mul_inv_cancel₀ (pow_ne_zero _ hx)
  · refine ⟨y * o * ⟨_, unit_mem N L h1⟩, ?_, ?_⟩
    · have : (h : (LocalAlgebraAt B w)) * ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) = ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * y := by
        rw [← a, ← Units.val_mul, ← Units.val_mul]; congr 1; group
      simp only [Subring.coe_mul]
      rw [← mul_assoc, this]
      simp [mul_assoc]
    · rw [map_mul, map_mul, b, red_inv N L h0 h1, ← hu]
      simp only [pow_zero, pow_one]
      ring

theorem exists_Cj_dvd_iff_of_prime (hn : n.Prime) (j : ℕ) (x : (LocalAlgebraAt B w)ˣ) : ∃ (c : L.κ) (e : ℕ), c ≠ 0 ∧ c ^ NormExponent₂ (Ideal.absNorm w.asIdeal) n = 1 ∧
    IsLayerConjugation L j x c e ∧ (((n : ℤ) ∣ dv n x) ↔ n ∣ e) := by
  have cop : L.s.Coprime n := L.cop
  have key : ∀ (y : (LocalAlgebraAt B w)ˣ) (e K : ℕ) (h : (LocalAlgebraAt B w)ˣ), IsLayerConjugation L j y 1 e → x = y * h → dv n h = 0 →
      (((n : ℤ) ∣ dv n x) ↔ n ∣ e) → ∃ (c : L.κ) (e : ℕ), c ≠ 0 ∧ c ^ NormExponent₂ (Ideal.absNorm w.asIdeal) n = 1 ∧
        IsLayerConjugation L j x c e ∧ (((n : ℤ) ∣ dv n x) ↔ n ∣ e) := fun y e _ h a ex h0 dvd => by
    obtain ⟨c, c0, c1, hc⟩ := exists_Cj_of_dv_eq_zero N L hn.pos j h0
    have := a.mul L hc
    rw [← ex, one_mul, add_zero] at this
    exact ⟨_, e, pow_ne_zero _ c0, by rw [← pow_mul, mul_comm, pow_mul, c1, one_pow], this, dvd⟩
  obtain ⟨K, hK | hK⟩ := (dv n x).eq_nat_or_neg
  · refine key (L.P ^ K) (L.s * K) K ((L.P ^ K)⁻¹ * x) ((Cj_P_one_s N L j).pow L K) (by group) ?_ ?_
    · rw [reducedNormOrder_mul N, reducedNormOrder_inv N, reducedNormOrder_uniformiser_pow N L, hK]; ring
    · rw [hK, Int.natCast_dvd_natCast, (Nat.Coprime.symm cop).dvd_mul_left]
  · refine key (L.P⁻¹ ^ K) ((n - 1) * L.s * K) K (L.P ^ K * x) ((Cj_P_inv_one N L hn.pos j).pow L K)
      (by group) ?_ ?_
    · rw [reducedNormOrder_mul N, reducedNormOrder_uniformiser_pow N L, hK]; ring
    · have c2 : Nat.Coprime n ((n - 1) * L.s) := Nat.Coprime.mul_right
        (hn.coprime_iff_not_dvd.2 fun h => by
          have := Nat.le_of_dvd (by have := hn.two_le; omega) h
          have := hn.two_le; omega) cop.symm
      rw [hK, Int.dvd_neg, Int.natCast_dvd_natCast, c2.dvd_mul_left]
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
theorem le_pred {a : WithZero (Multiplicative ℤ)} {k : ℤ} (h : a < WithZero.exp k) : a ≤ WithZero.exp (k - 1) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    exact WithZero.exp_le_exp.2 (by have := WithZero.exp_lt_exp.1 h; omega)
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)

include N L
theorem valued_reducedNorm_inv_eq_one (g : (LocalAlgebraAt B w)ˣ) (h : dv n g = 0) : (Valued.v (reducedNorm₂ n (Ew E w) (((g⁻¹ : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) : LocalAlgebraAt B w))) = 1 := by
  rw [valuation_reducedNorm_eq_exp_neg_order N, reducedNormOrder_inv N, h]; simp
theorem valued_reducedNorm_eq_one (g : (LocalAlgebraAt B w)ˣ) (h : dv n g = 0) : (Valued.v (reducedNorm₂ n (Ew E w) ((g : (LocalAlgebraAt B w)) : LocalAlgebraAt B w))) = 1 := by rw [valuation_reducedNorm_eq_exp_neg_order N, h]; simp
theorem I_iff (j : ℕ) (x : (LocalAlgebraAt B w)) : ((Valued.v (reducedNorm₂ n (Ew E w) (x : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))) ↔ ∃ o : L.O, x = ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o := by
  constructor
  · intro h
    refine ⟨⟨((L.P ^ j)⁻¹ : (LocalAlgebraAt B w)ˣ) * x, (L.mem _).2 ?_⟩, by
      show x = ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * (((L.P ^ j)⁻¹ : (LocalAlgebraAt B w)ˣ) * x)
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp⟩
    rw [valuation_reducedNorm_mul N, valuation_reducedNorm_eq_exp_neg_order N, reducedNormOrder_inv N, reducedNormOrder_uniformiser_pow N L]
    calc _ ≤ WithZero.exp (- -(j : ℤ)) * WithZero.exp (-(j : ℤ)) := mul_le_mul_right h _
      _ = 1 := by rw [← WithZero.exp_add]; simp
  · rintro ⟨o, rfl⟩
    rw [valuation_reducedNorm_mul N, valuation_reducedNorm_eq_exp_neg_order N, reducedNormOrder_uniformiser_pow N L]
    exact mul_le_of_le_one_right' ((L.mem _).1 o.2)
theorem I_add {j : ℕ} {x y : (LocalAlgebraAt B w)} (hx : (Valued.v (reducedNorm₂ n (Ew E w) (x : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))) (hy : (Valued.v (reducedNorm₂ n (Ew E w) (y : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))) :
    (Valued.v (reducedNorm₂ n (Ew E w) ((x + y) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ)) := by
  obtain ⟨a, rfl⟩ := (I_iff N L j _).1 hx
  obtain ⟨b, rfl⟩ := (I_iff N L j _).1 hy
  exact (I_iff N L j _).2 ⟨a + b, by simp [mul_add]⟩
theorem I_neg {j : ℕ} {x : (LocalAlgebraAt B w)} (hx : (Valued.v (reducedNorm₂ n (Ew E w) (x : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))) : (Valued.v (reducedNorm₂ n (Ew E w) ((-x) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ)) := by
  obtain ⟨a, rfl⟩ := (I_iff N L j _).1 hx
  exact (I_iff N L j _).2 ⟨-a, by simp⟩
theorem I_sub {j : ℕ} {x y : (LocalAlgebraAt B w)} (hx : (Valued.v (reducedNorm₂ n (Ew E w) (x : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))) (hy : (Valued.v (reducedNorm₂ n (Ew E w) (y : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))) :
    (Valued.v (reducedNorm₂ n (Ew E w) ((x - y) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ)) := by
  rw [sub_eq_add_neg]; exact I_add N L hx (I_neg N L hy)
theorem I_mul {i j : ℕ} {x y : (LocalAlgebraAt B w)} (hx : (Valued.v (reducedNorm₂ n (Ew E w) (x : LocalAlgebraAt B w))) ≤ WithZero.exp (-(i : ℤ))) (hy : (Valued.v (reducedNorm₂ n (Ew E w) (y : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))) :
    (Valued.v (reducedNorm₂ n (Ew E w) ((x * y) : LocalAlgebraAt B w))) ≤ WithZero.exp (-((i + j : ℕ) : ℤ)) := by
  rw [valuation_reducedNorm_mul N]
  calc _ ≤ WithZero.exp (-(i : ℤ)) * WithZero.exp (-(j : ℤ)) := mul_le_mul' hx hy
    _ = _ := by rw [← WithZero.exp_add]; congr 1; push_cast; ring
theorem I_mono {i j : ℕ} (h : i ≤ j) {x : (LocalAlgebraAt B w)} (hx : (Valued.v (reducedNorm₂ n (Ew E w) (x : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))) : (Valued.v (reducedNorm₂ n (Ew E w) (x : LocalAlgebraAt B w))) ≤ WithZero.exp (-(i : ℤ)) :=
  hx.trans (WithZero.exp_le_exp.2 (by omega))
omit L in
theorem reducedNorm_zero (hn : 0 < n) : reducedNorm₂ n (Ew E w) (0 : (LocalAlgebraAt B w)) = 0 := by
  have := N.scal (Ew E w) 0
  rwa [map_zero, zero_pow hn.ne'] at this

theorem valuation_eq_zero_of_near_one {j : ℕ} (hj : 0 < j) {g : (LocalAlgebraAt B w)ˣ} (h : (Valued.v (reducedNorm₂ n (Ew E w) (((g : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))) : dv n g = 0 := by
  have h1 : (Valued.v (reducedNorm₂ n (Ew E w) (((g : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) < 1 := h.trans_lt (by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega))
  let y : L.O := ⟨_, (L.mem _).2 h1.le⟩
  have hy : L.red y = 0 := (L.ker y).2 h1
  refine dv_eq_zero_of_red_ne_zero N L (x := 1 + y) (by simp [y]) ?_
  rw [map_add, map_one, hy, add_zero]; exact one_ne_zero
def HigherUnitGroup₄ (hn : 0 < n) (j : ℕ) (hj : 0 < j) : Subgroup (LocalAlgebraAt B w)ˣ where
  carrier := {g | (Valued.v (reducedNorm₂ n (Ew E w) (((g : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))}
  one_mem' := by simp [reducedNorm_zero N hn]
  mul_mem' {a b} ha hb := by
    have ha' : (Valued.v (reducedNorm₂ n (Ew E w) (((a : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ)) := ha
    have hb' : (Valued.v (reducedNorm₂ n (Ew E w) (((b : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ)) := hb
    show (Valued.v (reducedNorm₂ n (Ew E w) ((((a * b : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))
    have e : ((a * b : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by
      simp only [Units.val_mul]; noncomm_ring
    rw [e]
    exact I_add N L (I_add N L (I_mono N L (by omega) (I_mul N L ha' hb')) ha') hb'
  inv_mem' {a} ha := by
    have ha' : (Valued.v (reducedNorm₂ n (Ew E w) (((a : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ)) := ha
    show (Valued.v (reducedNorm₂ n (Ew E w) ((((a⁻¹ : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))
    have e : ((a⁻¹ : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) - 1 = -(((a : (LocalAlgebraAt B w)) - 1) * (a⁻¹ : (LocalAlgebraAt B w)ˣ)) := by
      rw [sub_mul, Units.mul_inv, one_mul]; noncomm_ring
    rw [e]
    refine I_neg N L ?_
    rw [valuation_reducedNorm_mul N, valued_reducedNorm_inv_eq_one N L _ (valuation_eq_zero_of_near_one N L hj ha'), mul_one]
    exact ha'
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)
include N L
variable (hn : 0 < n)
include hn
theorem dv_eq_zero_of_mem_UU {j : ℕ} (hj : 0 < j) {g : (LocalAlgebraAt B w)ˣ} (h : g ∈ HigherUnitGroup₄ N L hn j hj) : dv n g = 0 := valuation_eq_zero_of_near_one N L hj h
theorem near_mem {j : ℕ} (hj : 0 < j) {a b : (LocalAlgebraAt B w)ˣ} (ha : dv n a = 0) (h : (Valued.v (reducedNorm₂ n (Ew E w) (((b : (LocalAlgebraAt B w)) - a) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))) :
    a⁻¹ * b ∈ HigherUnitGroup₄ N L hn j hj := by
  show (Valued.v (reducedNorm₂ n (Ew E w) ((((a⁻¹ * b : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))
  have e : ((a⁻¹ * b : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) - 1 = ((a⁻¹ : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * ((b : (LocalAlgebraAt B w)) - a) := by
    rw [mul_sub, Units.inv_mul, Units.val_mul]
  rw [e, valuation_reducedNorm_mul N, valued_reducedNorm_inv_eq_one N L _ ha, one_mul]
  exact h
theorem near_mem_r {j : ℕ} (hj : 0 < j) {a b : (LocalAlgebraAt B w)ˣ} (ha : dv n a = 0) (h : (Valued.v (reducedNorm₂ n (Ew E w) (((b : (LocalAlgebraAt B w)) - a) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))) :
    b * a⁻¹ ∈ HigherUnitGroup₄ N L hn j hj := by
  show (Valued.v (reducedNorm₂ n (Ew E w) ((((b * a⁻¹ : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))
  have e : ((b * a⁻¹ : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) - 1 = ((b : (LocalAlgebraAt B w)) - a) * ((a⁻¹ : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) := by
    rw [sub_mul, Units.mul_inv, Units.val_mul]
  rw [e, valuation_reducedNorm_mul N, valued_reducedNorm_inv_eq_one N L _ ha, mul_one]
  exact h
theorem comm_mem {j : ℕ} (hj : 0 < j) {a b : (LocalAlgebraAt B w)ˣ} (ha : a ∈ HigherUnitGroup₄ N L hn j hj) (hb : b ∈ HigherUnitGroup₄ N L hn j hj) :
    a * b * a⁻¹ * b⁻¹ ∈ HigherUnitGroup₄ N L hn (j + 1) (by omega) := by
  have ha' : (Valued.v (reducedNorm₂ n (Ew E w) (((a : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ)) := ha
  have hb' : (Valued.v (reducedNorm₂ n (Ew E w) (((b : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ)) := hb
  have a0 := dv_eq_zero_of_mem_UU N L hn hj ha
  have b0 := dv_eq_zero_of_mem_UU N L hn hj hb
  have := near_mem_r N L hn (j := j + 1) (by omega) (a := b * a) (b := a * b)
    (by rw [reducedNormOrder_mul N, a0, b0]; rfl) (by
      have e : ((a * b : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) - ((b * a : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) =
          ((a : (LocalAlgebraAt B w)) - 1) * ((b : (LocalAlgebraAt B w)) - 1) - ((b : (LocalAlgebraAt B w)) - 1) * ((a : (LocalAlgebraAt B w)) - 1) := by
        simp only [Units.val_mul]; noncomm_ring
      rw [e]
      exact I_mono N L (by omega) (I_sub N L (I_mul N L ha' hb') (I_mul N L hb' ha')))
  rwa [show a * b * (b * a)⁻¹ = a * b * a⁻¹ * b⁻¹ by group] at this
theorem exists_mem_higherUnitGroup_one_add {j : ℕ} (hj : 0 < j) (o : L.O) : ∃ g : (LocalAlgebraAt B w)ˣ, (g : (LocalAlgebraAt B w)) = 1 + ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o ∧ g ∈ HigherUnitGroup₄ N L hn j hj := by
  have m : (Valued.v (reducedNorm₂ n (Ew E w) ((((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ)) := (I_iff N L j _).2 ⟨o, rfl⟩
  have h1 : (Valued.v (reducedNorm₂ n (Ew E w) ((((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o) : LocalAlgebraAt B w))) < 1 := m.trans_lt (by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega))
  let y : L.O := ⟨_, (L.mem _).2 h1.le⟩
  have hy : L.red y = 0 := (L.ker y).2 h1
  obtain ⟨g, hg⟩ := ex_unit N (L := L) (1 + y) (by rw [map_add, map_one, hy, add_zero]; exact one_ne_zero)
  have e : (g : (LocalAlgebraAt B w)) = 1 + ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o := by rw [hg]; simp [y]
  refine ⟨g, e, ?_⟩
  show (Valued.v (reducedNorm₂ n (Ew E w) (((g : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))
  rwa [e, add_sub_cancel_left]
theorem mem_form {j : ℕ} (hj : 0 < j) {g : (LocalAlgebraAt B w)ˣ} (h : g ∈ HigherUnitGroup₄ N L hn j hj) :
    ∃ o : L.O, (g : (LocalAlgebraAt B w)) = 1 + ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o := by
  obtain ⟨o, ho⟩ := (I_iff N L j _).1 h
  exact ⟨o, by rw [← ho]; simp⟩
omit N L hn in
theorem IsLayerConjugation.conj (L : LocDiv n B w) {j : ℕ} {x g g' : (LocalAlgebraAt B w)ˣ} {o o' : L.O} (h : (x : (LocalAlgebraAt B w)) * (((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o) = ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o' * x)
    (e : (g : (LocalAlgebraAt B w)) = 1 + ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o) (e' : (g' : (LocalAlgebraAt B w)) = 1 + ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o') :
    x * g * x⁻¹ = g' := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, e, e', mul_add, h, mul_one, add_mul]
  simp [mul_assoc]
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
open WeilDeligneTheory (Mat Irred)
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
section
variable {G : Type} [Group G] {d : ℕ} (ρ : G →* Mat d ℂ) (hi : Irred ρ)
  {A : Subgroup G} [hA : A.Normal] {v : Fin d → ℂ} {Θ : G → ℂ} (h0 : v ≠ 0)
  (h : ∀ a ∈ A, ρ a *ᵥ v = Θ a • v)
include hi h0 h in
theorem tr_sum : ∃ x : Fin d → G, ∀ a ∈ A, (ρ a).trace = ∑ i, Θ (x i * a * (x i)⁻¹) := by
  let s : Set (Fin d → ℂ) := Set.range fun x : G => ρ x⁻¹ *ᵥ v
  have hs : ⊤ ≤ Submodule.span ℂ s := (BaseChangeAndInduction.T.span_top ρ hi h0 (Submodule.span ℂ s)
    fun x => Submodule.subset_span ⟨x⁻¹, by simp⟩).ge
  let b₀ := Module.Basis.ofSpan hs
  let b := b₀.reindex (b₀.indexEquiv (Pi.basisFun ℂ (Fin d)))
  have hb : ∀ i, ∃ x : G, b i = ρ x⁻¹ *ᵥ v := fun i => by
    obtain ⟨x, hx⟩ := (Module.Basis.ofSpan_subset hs ⟨_, (Module.Basis.reindex_apply _ _ _).symm⟩ : b i ∈ s)
    exact ⟨x, hx.symm⟩
  choose x hx using hb
  refine ⟨x, fun a ha => ?_⟩
  rw [← Matrix.trace_toLin'_eq, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : Matrix.toLin' (ρ a) (b i) = Θ (x i * a * (x i)⁻¹) • b i := by
    rw [Matrix.toLin'_apply, hx, BaseChangeAndInduction.T.eig_tr ρ h _ a ha]
  simp [LinearMap.toMatrix_apply, e]
end
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)
include N L
theorem small (hn : 0 < n) (hD : ∀ x : (LocalAlgebraAt B w), x ≠ 0 → IsUnit x) {T : Set (LocalAlgebraAt B w)} (hT : IsOpen T) (h0 : (0 : (LocalAlgebraAt B w)) ∈ T) :
    ∃ k : ℕ, ∀ x : (LocalAlgebraAt B w), (Valued.v (reducedNorm₂ n (Ew E w) (x : LocalAlgebraAt B w))) ≤ WithZero.exp (-(k : ℤ)) → x ∈ L.O → x ∈ T := by
  let C : ℕ → Set (LocalAlgebraAt B w) := fun k => {x | WithZero.exp (-(k : ℤ)) < (Valued.v (reducedNorm₂ n (Ew E w) (x : LocalAlgebraAt B w)))}
  have co : ∀ k, IsOpen (C k) := fun k => by
    exact (isOpen_Ioi (a := WithZero.exp (-(k : ℤ)))).preimage
      ((Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)).comp (N.cont _))
  have mono : Monotone C := fun a b hab x hx =>
    lt_of_le_of_lt (WithZero.exp_le_exp.2 (by omega)) hx
  obtain ⟨k, hk⟩ := (L.cpt.diff hT).elim_directed_cover C co (fun x hx => by
    have x0 : x ≠ 0 := fun c => hx.2 (c ▸ h0)
    obtain ⟨u, rfl⟩ := hD x x0
    refine Set.mem_iUnion.2 ⟨(dv n u).natAbs + 1, ?_⟩
    show _ < (Valued.v (reducedNorm₂ n (Ew E w) ((u : (LocalAlgebraAt B w)) : LocalAlgebraAt B w)))
    rw [valuation_reducedNorm_eq_exp_neg_order N]
    exact WithZero.exp_lt_exp.2 (by omega)) mono.directed_le
  refine ⟨k, fun x hx hO => ?_⟩
  by_contra c
  exact absurd (hk ⟨hO, c⟩) (not_lt.2 hx)

theorem level (hn : 0 < n) (hD : ∀ x : (LocalAlgebraAt B w), x ≠ 0 → IsUnit x) {A : Set (LocalAlgebraAt B w)ˣ} (hA : IsOpen A) (h1 : (1 : (LocalAlgebraAt B w)ˣ) ∈ A) :
    ∃ (j : ℕ) (hj : 0 < j), ∀ g ∈ HigherUnitGroup₄ N L hn j hj, g ∈ A := by
  have : IsModuleTopology (Ew E w) (LocalAlgebraAt B w) := ⟨rfl⟩
  have : IsTopologicalRing (LocalAlgebraAt B w) := IsModuleTopology.isTopologicalRing (Ew E w) _
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hA
  obtain ⟨u, v, hu, hv, u1, v1, huv⟩ := isOpen_prod_iff.1 ht 1 (MulOpposite.op 1) (by simpa using h1)
  obtain ⟨k, hk⟩ := small N L hn hD (T := (fun y : (LocalAlgebraAt B w) => 1 + y) ⁻¹' u ∩ (fun y : (LocalAlgebraAt B w) => MulOpposite.op (1 + y)) ⁻¹' v)
    ((hu.preimage (by fun_prop)).inter (hv.preimage (by fun_prop))) (by simpa using ⟨u1, v1⟩)
  refine ⟨k + 1, by omega, fun g hg => ?_⟩
  have key : ∀ g ∈ HigherUnitGroup₄ N L hn (k + 1) (by omega), (g : (LocalAlgebraAt B w)) - 1 ∈ (fun y : (LocalAlgebraAt B w) => 1 + y) ⁻¹' u ∩
      (fun y : (LocalAlgebraAt B w) => MulOpposite.op (1 + y)) ⁻¹' v := fun g hg => by
    have h2 : (Valued.v (reducedNorm₂ n (Ew E w) (((g : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := hg
    refine hk _ (I_mono N L (by omega) h2) ((L.mem _).2 (h2.trans ?_))
    rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by omega)
  have a := (key g hg).1
  have b := (key _ ((HigherUnitGroup₄ N L hn (k + 1) (by omega)).inv_mem hg)).2
  simp only [Set.mem_preimage, add_sub_cancel] at a b
  exact huv ⟨a, b⟩
end BaseChangeAndInduction.SelfTwistMultiplicities
end
