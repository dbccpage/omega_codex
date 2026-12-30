import Gln.GaussianModel.QuaternionForms.Cone.Theorems
import Gln.GaussianModel.Foundations.Zeros.Margin.Existence
import Gln.AutomorphicForms.UnramifiedPlaces.Hermite.Defs

noncomputable section
namespace UnramifiedPlaces
open GaussianFoundations GaussianFoundations.Zeros QuaternionForms.Cone MeasureTheory Filter Topology Set
open scoped ContDiff
variable {Z : Flow} {κ : Measure Z} {S : Spectrum Z} {D : Spot → Subgroup Z} {μ : Spot → Measure Z} {U V : Subgroup Z} {A C : Z → ℝ}

def Radial (A : Z → ℝ) : Prop := ∀ z w, Z.pos z = Z.pos w → A z = A w

def square (A : Z → ℝ) : Z → ℝ := conv (transpose A) A

theorem Radial.square (a : Radial A) : Radial (square A) := fun z w e => by
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [transpose]
  rw [a (z * y⁻¹)⁻¹ (w * y⁻¹)⁻¹ (by simp [e]), Flow.exp, Flow.exp, Z.pos_mul, Z.pos_mul, e]

theorem square_mem (a : A ∈ flowTestFunctions Z) : square A ∈ flowTestFunctions Z := flowTestFunctions.conv (flowTestFunctions.transpose a) a

theorem real_mem (o : IsOpen (V : Set Z)) (t) : Z.real t ∈ V :=
  eq_univ_iff_forall.1 ((IsClopen.preimage ⟨V.isClosed_of_isOpen o, o⟩ Z.continuous_real).eq_univ ⟨0, by simp⟩) t

structure Level (V : Subgroup Z) : Prop where
  normal : V.Normal
  isOpen : IsOpen (V : Set Z)
  index : V.index ≠ 0

namespace Level
variable (l : Level V)
include l

theorem inf (k : Level U) : Level (U ⊓ V) :=
  have := l.normal; have := k.normal
  ⟨inferInstance, k.isOpen.inter l.isOpen, Subgroup.index_inf_ne_zero k.index l.index⟩

theorem mem_polys : (V : Set Z).indicator 1 ∈ polys Z := by
  classical
  have := l.normal
  have : Finite (Z ⧸ V) := Nat.finite_of_card_ne_zero l.index
  have := QuotientGroup.discreteTopology (N := V) l.isOpen
  have := Fintype.ofFinite (Z ⧸ V)
  let M (g : Z ⧸ V) : Matrix _ _ ℂ := .of fun a b => if a = g * b then 1 else 0
  have one : M 1 = 1 := by ext; simp [M, Matrix.one_apply]
  let σ : URep Z := ⟨_, MonoidHom.comp ⟨⟨M, one⟩, fun g h => by ext; simp [M, Matrix.mul_apply, mul_assoc]⟩ (QuotientGroup.mk' V),
    (continuous_of_discreteTopology (f := M)).comp QuotientGroup.continuous_mk,
    fun z => by ext a b; simp [M, eq_inv_mul_iff_mul_eq, eq_comm (a := b)],
    fun t => (congrArg M ((QuotientGroup.eq_one_iff _).2 (real_mem l.isOpen t))).trans one⟩
  have e : (V : Set Z).indicator 1 = fun z : Z => M z 1 1 := funext fun z => by
    by_cases m : z ∈ V
    · rw [indicator_of_mem (s := (V : Set Z)) m, (QuotientGroup.eq_one_iff z).2 m, one, Matrix.one_apply_eq, Pi.one_apply]
    · have n : ¬(1 : Z ⧸ V) = ↑z * 1 := fun k => m ((QuotientGroup.eq_one_iff z).1 (k.trans (mul_one _)).symm)
      rw [indicator_of_notMem (s := (V : Set Z)) m]
      exact (if_neg n).symm
  rw [e]
  exact σ.entry_mem 1 1

theorem indicator_mem_tests₂ (a : A ∈ flowTestFunctions Z) : (V : Set Z).indicator A ∈ flowTestFunctions Z := by
  convert flowTestFunctions.poly_mul a l.mem_polys using 1
  ext z
  by_cases m : z ∈ V <;> simp [m]

theorem index_pos : (0 : ℝ) < V.index := Nat.cast_pos.2 (Nat.pos_of_ne_zero l.index)

theorem haar_eq : ∫ g, (V : Set Z).indicator (1 : Z → ℝ) g ∂haar Z = (V.index : ℝ)⁻¹ := by
  have e : (V.subgroupOf Z.ker).comap (toKer Z) = V := Subgroup.ext fun z => V.mul_mem_cancel_left (real_mem l.isOpen (-Z.pos z))
  have i : V.index = (V.subgroupOf Z.ker).index := by
    rw [← (V.subgroupOf Z.ker).index_comap_of_surjective (f := toKer Z) fun g => ⟨g, toKer_coe Z g⟩, e]
  have : (V.subgroupOf Z.ker).FiniteIndex := ⟨i ▸ l.index⟩
  have m : MeasurableSet (V.subgroupOf Z.ker : Set Z.ker) := (l.isOpen.preimage continuous_subtype_val).measurableSet
  have k := congrArg ENNReal.toReal ((V.subgroupOf Z.ker).index_mul_measure m (haar Z))
  rw [ENNReal.toReal_mul, measure_univ, ← i] at k
  refine (integral_indicator_one m).trans (eq_inv_of_mul_eq_one_right ?_)
  simpa [Measure.real] using k

theorem integral_eq (a : Radial A) : ∫ z, (V : Set Z).indicator A z = (V.index : ℝ)⁻¹ * ∫ z, A z := by
  have e (z) : A z = A (Z.real (Z.pos z)) := a _ _ (by simp)
  have k := integral_pos_mul (fun ξ => A (Z.real ξ)) (c := (V : Set Z).indicator (1 : Z → ℝ)) fun t z => by
    by_cases m : z ∈ V <;> simp [m, V.mul_mem_cancel_left (real_mem l.isOpen t)]
  rw [l.haar_eq, ← integral_comp_pos (Z := Z), mul_comm] at k
  simp only [← e] at k
  refine .trans (integral_congr_ae (.of_forall fun z => ?_)) k
  by_cases m : z ∈ V <;> simp [m]

theorem mass_eq (a : Radial A) : mass ((V : Set Z).indicator A) + comass ((V : Set Z).indicator A) = (V.index : ℝ)⁻¹ * (mass A + comass A) := by
  rw [mul_add, mass, mass, comass, comass, l.integral_eq a, ← l.integral_eq (A := fun z => Z.exp z * A z) fun z w e => by
    simp only [Flow.exp, e, a z w e]]
  congr 2; ext z
  by_cases m : z ∈ V <;> simp [m]

theorem square_eq (a : Radial A) : square ((V : Set Z).indicator A) = (V.index : ℝ)⁻¹ • (V : Set Z).indicator (square A) := by
  ext z
  by_cases m : z ∈ V
  · have k := l.integral_eq (A := fun y => transpose A (z * y⁻¹) * A y) fun y w e => by
      simp only [transpose]
      rw [a (z * y⁻¹)⁻¹ (z * w⁻¹)⁻¹ (by simp [e]), a y w e, Flow.exp, Flow.exp, Z.pos_mul, Z.pos_mul, Z.pos_inv, Z.pos_inv, e]
    rw [Pi.smul_apply, indicator_of_mem (s := (V : Set Z)) m]
    refine .trans (integral_congr_ae (.of_forall fun y => ?_)) k
    by_cases n : y ∈ V
    · simp [transpose, n, mul_mem n (inv_mem m)]
    · simp [n]
  rw [Pi.smul_apply, indicator_of_notMem (s := (V : Set Z)) m, smul_zero]
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  by_cases n : y ∈ V
  · simp [transpose, V.mul_mem_cancel_left n, m]
  · simp [n]

theorem traceSq_eq (a : Radial A) (t : A ∈ flowTestFunctions Z) :
    traceSq S.τ ((V : Set Z).indicator A) = (V.index : ℝ)⁻¹ * S.τ ((V : Set Z).indicator (square A)) :=
  (congrArg S.τ (l.square_eq a)).trans (S.isTrace.smul _ (l.indicator_mem_tests₂ (square_mem t)))

theorem nonneg (a : Radial A) (t : A ∈ flowTestFunctions Z) : 0 ≤ S.τ ((V : Set Z).indicator (square A)) :=
  nonneg_of_mul_nonneg_right (l.traceSq_eq a t ▸ S.isTrace.nonneg (l.indicator_mem_tests₂ t)) (inv_pos.2 l.index_pos)

end Level

def spread (t : ℝ) (A : Z → ℝ) : Z → ℝ := A + Real.exp (-t) • shift (Z.real (2 * t)) A

theorem Radial.spread (a : Radial A) (t) : Radial (spread t A) := fun z w e => by
  simp only [UnramifiedPlaces.spread, Pi.add_apply, Pi.smul_apply, shift]
  rw [a z w e, a (z * _) (w * (Z.real (2 * t))⁻¹) (by simp [e])]

theorem spread_mem (a : A ∈ flowTestFunctions Z) (t) : spread t A ∈ flowTestFunctions Z := add_mem a (Submodule.smul_mem _ _ (flowTestFunctions.shift a _))

theorem traceSq_spread (a : A ∈ flowTestFunctions Z) (t) : traceSq S.τ (spread t A) ≤ 4 * traceSq S.τ A := by
  have e : traceSq S.τ (Real.exp (-t) • shift (Z.real (2 * t)) A) = traceSq S.τ A := by
    rw [S.traceSq_eq, S.traceSq_eq, S.terms_congr (g := (normSq · · A)) fun χ m s => ?_]
    rw [normSq_smul, Irr.normSq_shift m s (flowTestFunctions.isBdd a), Z.exp_real, ← mul_assoc, sq, ← Real.exp_add, ← Real.exp_add,
      show -t + -t + 2 * t = 0 by ring, Real.exp_zero, one_mul]
  have := Margins.traceSq_add_le S a (Submodule.smul_mem _ (Real.exp (-t)) (flowTestFunctions.shift a (Z.real (2 * t))))
  rw [e] at this
  exact this.trans_eq (by ring)

theorem Level.spread_le (l : Level V) (a : Radial A) (k : A ∈ flowTestFunctions Z) (t) :
    S.τ ((V : Set Z).indicator (square (spread t A))) ≤ 4 * S.τ ((V : Set Z).indicator (square A)) := by
  have e : (V : Set Z).indicator (spread t A) = spread t ((V : Set Z).indicator A) := by
    ext z
    by_cases m : z ∈ V <;> simp [spread, shift, m, V.mul_mem_cancel_right (inv_mem (real_mem l.isOpen (2 * t)))]
  have := traceSq_spread (S := S) (l.indicator_mem_tests₂ k) t
  rw [← e, l.traceSq_eq (a.spread t) (spread_mem k t), l.traceSq_eq a k, mul_left_comm] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 l.index_pos)

theorem le_mass_spread (k : A ∈ flowTestFunctions Z) (p : 0 ≤ A) (t) :
    t * (mass A * comass A) ≤ mass (square (spread t A)) + comass (square (spread t A)) := by
  have a := flowTestFunctions.isBdd k
  have b := flowTestFunctions.isBdd (spread_mem k t)
  have x := mul_nonneg (mass_nonneg p) (comass_nonneg p)
  have e : Real.exp (-t) * Real.exp (2 * t) = Real.exp t := by rw [← Real.exp_add]; congr 1; ring
  rw [square, mass_conv b.transpose b, comass_conv b.transpose b, mass_transpose, comass_transpose, spread, mass_add a ((a.shift _).smul _),
    comass_add a ((a.shift _).smul _), mass_smul, comass_smul, mass_shift, comass_shift, Z.exp_real, ← mul_assoc (Real.exp (-t)), e]
  have y : t ≤ 2 * ((1 + Real.exp t) * (1 + Real.exp (-t))) := by
    nlinarith [Real.add_one_le_exp t, Real.exp_pos t, Real.exp_pos (-t), mul_pos (Real.exp_pos t) (Real.exp_pos (-t))]
  exact (mul_le_mul_of_nonneg_right y x).trans_eq (by ring)

variable (D) in
def Agree (C : Z → ℝ) (U V : Subgroup Z) : Prop := ∀ v, ∀ z ∈ D v, C z ≠ 0 → (z ∈ U ↔ z ∈ V)

theorem Agree.explicit (g : Agree D C U V) (h : IsCrossing κ S) (s : Splits κ D μ) (k : Level U) (l : Level V) (c : Radial C) (t : C ∈ flowTestFunctions Z) :
    (U.index : ℝ)⁻¹ * (mass C + comass C) - 2 * S.τ ((U : Set Z).indicator C) = (V.index : ℝ)⁻¹ * (mass C + comass C) - 2 * S.τ ((V : Set Z).indicator C) := by
  have a := k.indicator_mem_tests₂ t
  have b := l.indicator_mem_tests₂ t
  have d := sub_mem a b
  have zero {z} (e : C z ≠ 0 → (z ∈ U ↔ z ∈ V)) : ((U : Set Z).indicator C - (V : Set Z).indicator C) z = 0 := by
    by_cases x : z ∈ U <;> by_cases y : z ∈ V <;> simp_all
  have ae : ∀ᵐ z ∂κ, ((U : Set Z).indicator C - (V : Set Z).indicator C) z = 0 := by
    have := s.sigmaFinite
    rw [s.sum, Measure.ae_sum_iff]
    intro v
    rw [conjMean, ae_map_iff (by fun_prop) (isClosed_eq (flowTestFunctions.continuous d) continuous_const).measurableSet]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (s.mem v)] with x m
    refine zero fun n => ?_
    rw [k.normal.mem_comm_iff, l.normal.mem_comm_iff, inv_mul_cancel_left]
    exact g v _ m.1 (by rwa [c x.2 (x.1 * x.2 * (x.1 : Z)⁻¹) (by simp)])
  have e := h.explicit d (notMem_tsupport_iff_eventuallyEq.2 <|
    ((k.isOpen.eventually_mem U.one_mem).and (l.isOpen.eventually_mem V.one_mem)).mono fun z m => zero fun _ => iff_of_true m.1 m.2)
  have add := S.isTrace.add d b
  rw [sub_add_cancel] at add
  rw [integral_eq_zero_of_ae ae, mass_sub (flowTestFunctions.isBdd a) (flowTestFunctions.isBdd b), comass_sub (flowTestFunctions.isBdd a) (flowTestFunctions.isBdd b)] at e
  rw [← k.mass_eq c, ← l.mass_eq c]
  linarith

theorem two_mul_index_le (k : Level U) (l : Level V) (e : U.index = V.index) (ne : U ≠ V) : 2 * V.index ≤ (U ⊓ V).index := by
  have i := Subgroup.relIndex_mul_index (inf_le_right : U ⊓ V ≤ V)
  refine (Nat.mul_le_mul_right _ ((Nat.two_le_iff _).2 ⟨left_ne_zero_of_mul (i.trans_ne (l.inf k).index), fun one => ne ?_⟩)).trans_eq i
  have le : V ≤ U := (Subgroup.relIndex_eq_one.1 one).trans inf_le_left
  exact le.antisymm' (Subgroup.relIndex_eq_one.1 ((mul_eq_right₀ k.index).1 ((Subgroup.relIndex_mul_index le).trans e.symm)))

theorem eventually_pos_eq_zero (s : Splits κ D μ) (t : C ∈ flowTestFunctions Z) : ∀ᶠ p : Nat.Primes in cofinite, ∀ z ∈ D p, C z ≠ 0 → Z.pos z = 0 := by
  obtain ⟨x, le⟩ := IsCompact.exists_bound_of_continuousOn (flowTestFunctions.compact t) Z.continuous_pos.continuousOn
  have big : ∀ᶠ p : ℕ in atTop, x < Real.log p := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop x
  rw [← Nat.cofinite_eq_atTop] at big
  filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually big] with p lt z m n
  obtain ⟨j, e⟩ := (s.periods p).le ⟨z, m, rfl⟩
  replace e : j * Real.log p = Z.pos z := by simpa using e
  have := (le z (subset_tsupport _ n)).trans_lt lt
  rw [← e, Real.norm_eq_abs, abs_mul, abs_of_pos (log_prime_pos p), mul_lt_iff_lt_one_left (log_prime_pos p)] at this
  rw [← e, Int.abs_lt_one_iff.1 (show |j| < 1 by exact_mod_cast this), Int.cast_zero, zero_mul]

theorem finite_unramified (h : IsCrossing κ S) (s : Splits κ D μ) (loc : ∀ v, FinitelyManyOpenNormalSubgroups₂ (D v)) {T : Set Nat.Primes} (fin : T ∈ cofinite) {n : ℕ} (ne : n ≠ 0) :
    {V : Subgroup Z | V.Normal ∧ IsOpen (V : Set Z) ∧ V.index ∣ n ∧ ∀ p ∈ T, ∀ u ∈ D p, Z.pos u = 0 → u ∈ V}.Finite := by
  by_contra inf
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le _ (h := Set.Infinite.cofinite_inf_principal_neBot inf)
  have mem : ∀ᶠ V : Subgroup Z in 𝒰, V.Normal ∧ IsOpen (V : Set Z) ∧ V.index ∣ n ∧ ∀ p ∈ T, ∀ u ∈ D p, Z.pos u = 0 → u ∈ V :=
    le_principal_iff.1 (le.trans inf_le_right)
  have lev : ∀ᶠ V : Subgroup Z in 𝒰, Level V := mem.mono fun V m => ⟨m.1, m.2.1, ne_zero_of_dvd_ne_zero ne m.2.2.1⟩
  obtain ⟨d, -, index⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun d V => V.index = d) (finite_Iic n)).1
    (mem.mono fun V m => ⟨_, Nat.le_of_dvd (Nat.pos_of_ne_zero ne) m.2.2.1, rfl⟩)
  have pick (v) : ∃ K, ∀ᶠ V : Subgroup Z in 𝒰, V.subgroupOf (D v) = K :=
    ((Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun K V => V.subgroupOf (D v) = K) (loc v n ne)).1 (mem.mono fun V m =>
      have := m.1
      ⟨_, ⟨inferInstance, m.2.1.preimage continuous_subtype_val, (V.relIndex_dvd_index_of_normal (D v)).trans m.2.2.1⟩, rfl⟩)).imp fun _ => And.right
  choose K same using pick
  have key {C} (t : C ∈ flowTestFunctions Z) : ∃ W ∈ (𝒰 : Filter _), ∀ U ∈ W, ∀ V ∈ W, Agree D C U V := by
    have few := mem_cofinite.1 (inter_mem fin (eventually_pos_eq_zero s t))
    refine ⟨_, mem.and ((same none).and (few.eventually_all.2 fun p _ => same (some p))), fun U ⟨a, b, c⟩ V ⟨a', b', c'⟩ v z m nz => ?_⟩
    obtain _ | p := v
    · exact SetLike.ext_iff.1 (b.trans b'.symm) ⟨z, m⟩
    by_cases good : p ∈ T ∧ ∀ z ∈ D p, C z ≠ 0 → Z.pos z = 0
    · exact iff_of_true (a.2.2.2 p good.1 z m (good.2 z m nz)) (a'.2.2.2 p good.1 z m (good.2 z m nz))
    · exact SetLike.ext_iff.1 ((c p good).trans (c' p good).symm) ⟨z, m⟩
  obtain ⟨φ, -, k, c, r, one⟩ := exists_contDiff_tsupport_subset (n := ⊤) (x := (0 : ℝ)) univ_mem
  obtain ⟨A, t, a, p, one⟩ : ∃ A ∈ flowTestFunctions Z, Radial A ∧ 0 ≤ A ∧ A 1 ≠ 0 :=
    ⟨_, flowTestFunctions.comp_pos c k, fun _ _ e => congrArg φ e, fun z => (r ⟨_, rfl⟩).1, by simp [one]⟩
  have pos {A} (t : A ∈ flowTestFunctions Z) (p : 0 ≤ A) (one : A 1 ≠ 0) : 0 < mass A :=
    (flowTestFunctions.continuous t).integral_pos_of_hasCompactSupport_nonneg_nonzero (flowTestFunctions.compact t) p one
  have pos : 0 < mass A * comass A :=
    mul_pos (pos t p one) (mass_transpose A ▸ pos (flowTestFunctions.transpose t) (transpose_nonneg p) (by simpa [transpose] using one))
  obtain ⟨W₀, w₀, ag₀⟩ := key (square_mem t)
  obtain ⟨V₀, l₀, i₀, m₀⟩ := (lev.and (index.and w₀)).exists
  obtain ⟨x, big⟩ := ((tendsto_id.atTop_mul_const pos).eventually_gt_atTop (16 * d * S.τ ((V₀ : Set Z).indicator (square A)))).exists
  have t' := spread_mem t x
  obtain ⟨W, w, ag⟩ := key (square_mem t')
  obtain ⟨V, l, i, m, m'⟩ := (lev.and (index.and (Eventually.and w₀ w))).exists
  obtain ⟨U, ne, k, j, u⟩ := (((eventually_cofinite_ne V).filter_mono (le.trans inf_le_left)).and (lev.and (index.and w))).exists
  have e₀ := (ag₀ V m V₀ m₀).explicit h s l l₀ a.square (square_mem t)
  have e := Agree.explicit (U := U ⊓ V) (V := V) (fun v z m n => and_iff_right_of_imp (ag U u V m' v z m n).2) h s (l.inf k) l
    (a.spread x).square (square_mem t')
  have low := (l.inf k).nonneg (S := S) (a.spread x) t'
  have up := l.spread_le (S := S) a t x
  have B := l₀.nonneg (S := S) a t
  have P := big.trans_le (le_mass_spread t p x)
  have dp := l.index_pos
  have two : ((U ⊓ V).index : ℝ)⁻¹ ≤ (2 * V.index : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast two_mul_index_le k l (j.trans i.symm) ne)
  rw [i₀] at e₀
  rw [i] at e₀ e dp two
  generalize mass (square (spread x A)) + comass (square (spread x A)) = M at e P
  have half := mul_le_mul_of_nonneg_right two (P.le.trans' (by positivity))
  have lt := mul_lt_mul_of_pos_left P (inv_pos.2 dp)
  rw [mul_inv, mul_assoc] at half
  rw [mul_assoc, mul_left_comm, inv_mul_cancel_left₀ dp.ne'] at lt
  linarith

end UnramifiedPlaces
