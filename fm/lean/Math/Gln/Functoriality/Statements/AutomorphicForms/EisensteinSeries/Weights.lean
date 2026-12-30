import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace Wt1
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem bdd_below (hH : ∀ g : G K n, 1 ≤ Hgt g) (g : G K n) :
    BddBelow (Set.range fun p : GL (Fin n) K × ℝ => Hgt (aSc p.2 * rationalToAdelicGL₄ K _ p.1 * g : G K n)) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact hH _⟩

theorem invariantHeight_le_height (hH : ∀ g : G K n, 1 ≤ Hgt g) (g : G K n) (τ : ℝ) (γ : GL (Fin n) K) :
    omg g ≤ Hgt (aSc τ * rationalToAdelicGL₄ K (Fin n) γ * g : G K n) :=
  ciInf_le (bdd_below hH g) (γ, τ)

theorem one_le_invariantHeight (hH : ∀ g : G K n, 1 ≤ Hgt g) (g : G K n) : 1 ≤ omg g :=
  le_ciInf (f := fun p : GL (Fin n) K × ℝ => Hgt (aSc p.2 * rationalToAdelicGL₄ K _ p.1 * g : G K n)) fun p => hH _

theorem aSc_add (sc : ∀ τ, (aSc τ : G K n) = splitTorusElement fun _ => τ)
    (tA : ∀ τ τ', (splitTorusElement (τ + τ') : G K n) = splitTorusElement τ * splitTorusElement τ') (a b : ℝ) :
    (aSc (a + b) : G K n) = aSc a * aSc b := by
  rw [sc, sc, sc, ← tA]; rfl

theorem aSc_zero (sc : ∀ τ, (aSc τ : G K n) = splitTorusElement fun _ => τ)
    (tA : ∀ τ τ', (splitTorusElement (τ + τ') : G K n) = splitTorusElement τ * splitTorusElement τ') : (aSc 0 : G K n) = 1 := by
  have h := aSc_add sc tA 0 0
  rw [add_zero] at h
  exact left_eq_mul.mp h

theorem invariantHeight_scalar_mul_rational_mul (sc : ∀ τ, (aSc τ : G K n) = splitTorusElement fun _ => τ)
    (tA : ∀ τ τ', (splitTorusElement (τ + τ') : G K n) = splitTorusElement τ * splitTorusElement τ')
    (cen : ∀ τ (g : G K n), aSc τ * g = g * aSc τ) (τ : ℝ) (γ : GL (Fin n) K) (g : G K n) :
    omg (aSc τ * rationalToAdelicGL₄ K (Fin n) γ * g : G K n) = omg g := by
  let e : GL (Fin n) K × ℝ ≃ GL (Fin n) K × ℝ := (Equiv.mulRight γ).prodCongr (Equiv.addRight τ)
  have key : ∀ p : GL (Fin n) K × ℝ, (aSc p.2 * rationalToAdelicGL₄ K _ p.1 * (aSc τ * rationalToAdelicGL₄ K (Fin n) γ * g) : G K n)
      = aSc (e p).2 * rationalToAdelicGL₄ K _ (e p).1 * g := by
    intro p
    have h1 : (e p).2 = p.2 + τ := rfl
    have h2 : (e p).1 = p.1 * γ := rfl
    rw [h1, h2, aSc_add sc tA, map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (rationalToAdelicGL₄ K (Fin n) p.1) (aSc τ), ← cen τ (rationalToAdelicGL₄ K (Fin n) p.1)]
    simp only [mul_assoc]
  have := e.iInf_comp (g := fun p : GL (Fin n) K × ℝ => Hgt (aSc p.2 * rationalToAdelicGL₄ K _ p.1 * g : G K n))
  show (⨅ p : GL (Fin n) K × ℝ, Hgt (aSc p.2 * rationalToAdelicGL₄ K _ p.1 * (aSc τ * rationalToAdelicGL₄ K (Fin n) γ * g) : G K n)) = _
  simp only [key]
  exact this

theorem invariantHeight_rational_mul (sc : ∀ τ, (aSc τ : G K n) = splitTorusElement fun _ => τ)
    (tA : ∀ τ τ', (splitTorusElement (τ + τ') : G K n) = splitTorusElement τ * splitTorusElement τ')
    (cen : ∀ τ (g : G K n), aSc τ * g = g * aSc τ) (γ : GL (Fin n) K) (g : G K n) :
    omg (rationalToAdelicGL₄ K (Fin n) γ * g : G K n) = omg g := by
  have := invariantHeight_scalar_mul_rational_mul sc tA cen 0 γ g
  rwa [aSc_zero sc tA, one_mul] at this

theorem invariantHeight_scalar_mul (sc : ∀ τ, (aSc τ : G K n) = splitTorusElement fun _ => τ)
    (tA : ∀ τ τ', (splitTorusElement (τ + τ') : G K n) = splitTorusElement τ * splitTorusElement τ')
    (cen : ∀ τ (g : G K n), aSc τ * g = g * aSc τ) (τ : ℝ) (g : G K n) :
    omg (aSc τ * g : G K n) = omg g := by
  have := invariantHeight_scalar_mul_rational_mul sc tA cen τ 1 g
  rwa [map_one, mul_one] at this

theorem le_Hgt (hH : ∀ g : G K n, 1 ≤ Hgt g) (sc : ∀ τ, (aSc τ : G K n) = splitTorusElement fun _ => τ)
    (tA : ∀ τ τ', (splitTorusElement (τ + τ') : G K n) = splitTorusElement τ * splitTorusElement τ') (g : G K n) : omg g ≤ Hgt g := by
  have := invariantHeight_le_height hH g 0 1
  rwa [map_one, mul_one, aSc_zero sc tA, one_mul] at this

theorem measurable_invariantHeight (cH : Continuous (Hgt : G K n → ℝ)) (hH : ∀ g : G K n, 1 ≤ Hgt g) :
    Measurable (omg : G K n → ℝ) := by
  refine measurable_of_Iio fun a => ?_
  have : (omg : G K n → ℝ) ⁻¹' Set.Iio a =
      ⋃ p : GL (Fin n) K × ℝ, (fun g : G K n => Hgt (aSc p.2 * rationalToAdelicGL₄ K _ p.1 * g : G K n)) ⁻¹' Set.Iio a := by
    ext g
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion]
    constructor
    · intro h
      exact exists_lt_of_ciInf_lt (f := fun p : GL (Fin n) K × ℝ => Hgt (aSc p.2 * rationalToAdelicGL₄ K _ p.1 * g : G K n)) h
    · rintro ⟨p, hp⟩
      exact (invariantHeight_le_height hH g p.2 p.1).trans_lt hp
  rw [this]
  exact (isOpen_iUnion fun p => isOpen_Iio.preimage (cH.comp (continuous_const.mul continuous_id))).measurableSet

theorem invariantHeight_mul_le (hH : ∀ g : G K n, 1 ≤ Hgt g) (mH : ∀ a b : G K n, Hgt (a * b) ≤ Hgt a * Hgt b)
    (g y : G K n) : omg (g * y) ≤ omg g * Hgt y := by
  have hy : 0 < Hgt y := lt_of_lt_of_le one_pos (hH y)
  rw [← div_le_iff₀ hy]
  refine le_ciInf (f := fun p : GL (Fin n) K × ℝ => Hgt (aSc p.2 * rationalToAdelicGL₄ K _ p.1 * g : G K n)) fun p => ?_
  rw [div_le_iff₀ hy]
  calc omg (g * y) ≤ Hgt (aSc p.2 * rationalToAdelicGL₄ K _ p.1 * (g * y) : G K n) := invariantHeight_le_height hH _ _ _
    _ = Hgt ((aSc p.2 * rationalToAdelicGL₄ K _ p.1 * g) * y : G K n) := by simp only [mul_assoc]
    _ ≤ _ := mH _ _

theorem weight_pos_of_one_le_height (hH : ∀ g : G K n, 1 ≤ Hgt g) (c : ℝ) (r : ℕ) (g : G K n) : 0 < heightWeight₂ c r g :=
  mul_pos (Real.exp_pos _) (pow_pos (lt_of_lt_of_le one_pos (one_le_invariantHeight hH g)) r)

theorem weight_mul_le_of_isCompact (cL : Continuous (LogAbsDet : G K n → ℝ)) (aL : ∀ a b : G K n, LogAbsDet (a * b) = LogAbsDet a + LogAbsDet b)
    (cH : Continuous (Hgt : G K n → ℝ)) (hH : ∀ g : G K n, 1 ≤ Hgt g)
    (mH : ∀ a b : G K n, Hgt (a * b) ≤ Hgt a * Hgt b) (c : ℝ) (r : ℕ) (Q : Set (G K n)) (hQ : IsCompact Q) :
    ∃ C, ∀ g, ∀ y ∈ Q, heightWeight₂ c r (g * y) ≤ C * heightWeight₂ c r g := by
  have cf : Continuous fun y : G K n => Real.exp (c * LogAbsDet y) * Hgt y ^ r :=
    (Real.continuous_exp.comp (continuous_const.mul cL)).mul (cH.pow r)
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨C, fun g y hy => ?_⟩
  have h1 : Real.exp (c * LogAbsDet y) * Hgt y ^ r ≤ C := (le_abs_self _).trans (hC y hy)
  have o0 : 0 ≤ omg (g * y) := zero_le_one.trans (one_le_invariantHeight hH _)
  have h2 : omg (g * y) ^ r ≤ omg g ^ r * Hgt y ^ r := by
    rw [← mul_pow]; exact pow_le_pow_left₀ o0 (invariantHeight_mul_le hH mH g y) r
  have og : 0 ≤ omg g ^ r := pow_nonneg (zero_le_one.trans (one_le_invariantHeight hH _)) r
  have eg := (Real.exp_pos (c * LogAbsDet g)).le
  have ey := (Real.exp_pos (c * LogAbsDet y)).le
  unfold heightWeight₂
  rw [aL, mul_add, Real.exp_add]
  calc Real.exp (c * LogAbsDet g) * Real.exp (c * LogAbsDet y) * omg (g * y) ^ r
      ≤ Real.exp (c * LogAbsDet g) * Real.exp (c * LogAbsDet y) * (omg g ^ r * Hgt y ^ r) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg eg ey)
    _ = (Real.exp (c * LogAbsDet y) * Hgt y ^ r) * (Real.exp (c * LogAbsDet g) * omg g ^ r) := by ring
    _ ≤ C * (Real.exp (c * LogAbsDet g) * omg g ^ r) := mul_le_mul_of_nonneg_right h1 (mul_nonneg eg og)

theorem weight_le_exp_mul_height_pow (hH : ∀ g : G K n, 1 ≤ Hgt g) (sc : ∀ τ, (aSc τ : G K n) = splitTorusElement fun _ => τ)
    (tA : ∀ τ τ', (splitTorusElement (τ + τ') : G K n) = splitTorusElement τ * splitTorusElement τ') (c : ℝ) (r : ℕ) (g : G K n) :
    heightWeight₂ c r g ≤ Real.exp (c * LogAbsDet g) * Hgt g ^ r :=
  mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (one_le_invariantHeight hH g)) (le_Hgt hH sc tA g) r) (Real.exp_pos _).le

theorem weight_bounded_on_compact (cL : Continuous (LogAbsDet : G K n → ℝ)) (cH : Continuous (Hgt : G K n → ℝ))
    (hH : ∀ g : G K n, 1 ≤ Hgt g) (sc : ∀ τ, (aSc τ : G K n) = splitTorusElement fun _ => τ)
    (tA : ∀ τ τ', (splitTorusElement (τ + τ') : G K n) = splitTorusElement τ * splitTorusElement τ') (c : ℝ) (r : ℕ) (Q : Set (G K n)) (hQ : IsCompact Q) :
    ∃ C, ∀ g ∈ Q, heightWeight₂ c r g ≤ C := by
  have cf : Continuous fun y : G K n => Real.exp (c * LogAbsDet y) * Hgt y ^ r :=
    (Real.continuous_exp.comp (continuous_const.mul cL)).mul (cH.pow r)
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn cf.continuousOn
  exact ⟨C, fun g hg => (weight_le_exp_mul_height_pow hH sc tA c r g).trans ((le_abs_self _).trans (hC g hg))⟩

theorem exp_le_pow (hH : ∀ g : G K n, 1 ≤ Hgt g) {C₀ e : ℝ} (he : 0 ≤ e)
    (hL : ∀ g : G K n, |LogAbsDet g| ≤ C₀ + e * Real.log (Hgt g)) (c : ℝ) (g : G K n) :
    Real.exp (c * LogAbsDet g) ≤ Real.exp (|c| * C₀) * Hgt g ^ ⌈|c| * e⌉₊ := by
  have hg : 0 < Hgt g := lt_of_lt_of_le one_pos (hH g)
  have l0 : 0 ≤ Real.log (Hgt g) := Real.log_nonneg (hH g)
  have h1 : c * LogAbsDet g ≤ |c| * C₀ + (⌈|c| * e⌉₊ : ℝ) * Real.log (Hgt g) := by
    calc c * LogAbsDet g ≤ |c * LogAbsDet g| := le_abs_self _
      _ = |c| * |LogAbsDet g| := abs_mul _ _
      _ ≤ |c| * (C₀ + e * Real.log (Hgt g)) := mul_le_mul_of_nonneg_left (hL g) (abs_nonneg c)
      _ = |c| * C₀ + (|c| * e) * Real.log (Hgt g) := by ring
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right (Nat.le_ceil (|c| * e)) l0
        linarith
  calc Real.exp (c * LogAbsDet g) ≤ Real.exp (|c| * C₀ + (⌈|c| * e⌉₊ : ℝ) * Real.log (Hgt g)) := Real.exp_le_exp.mpr h1
    _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hg]

end Wt1

open Wt1 in
theorem wt1_main : IsobaricSumTheory.Wt1 := by
  intro hB K _ _ n
  obtain ⟨cL, aL, rL, -, tL, sc, tA, -, cen, -, -, -, -, -, cH, hH', mH, ⟨C₀, e, he, hL⟩, -⟩ := hB K n
  have hH : ∀ g : G K n, 1 ≤ Hgt g := fun g => (hH' g).1
  refine ⟨measurable_invariantHeight cH hH, fun g => ⟨one_le_invariantHeight hH g, fun τ γ => ⟨invariantHeight_le_height hH g τ γ, invariantHeight_scalar_mul_rational_mul sc tA cen τ γ g⟩⟩,
    invariantHeight_mul_le hH mH, fun c r => ⟨?_, weight_pos_of_one_le_height hH c r, ?_, ?_, weight_mul_le_of_isCompact cL aL cH hH mH c r, weight_bounded_on_compact cL cH hH sc tA c r, ?_, ?_⟩⟩
  · exact (Real.continuous_exp.comp (continuous_const.mul cL)).measurable.mul ((measurable_invariantHeight cH hH).pow_const r)
  · intro γ g
    unfold heightWeight₂
    rw [invariantHeight_rational_mul sc tA cen, aL, rL, zero_add]
  · intro τ g
    unfold heightWeight₂
    have hd : LogAbsDet (aSc τ : G K n) = dK K * n * τ := by
      rw [sc, tL]; simp [Finset.sum_const, mul_assoc]
    rw [invariantHeight_scalar_mul sc tA cen, aL, hd, mul_add, Real.exp_add, mul_assoc]
  · refine ⟨Real.exp (|c| * C₀), ⌈|c| * e⌉₊ + r, fun g => ?_⟩
    have hg : 0 ≤ Hgt g ^ r := pow_nonneg (zero_le_one.trans (hH g)) r
    calc heightWeight₂ c r g ≤ Real.exp (c * LogAbsDet g) * Hgt g ^ r := weight_le_exp_mul_height_pow hH sc tA c r g
      _ ≤ Real.exp (|c| * C₀) * Hgt g ^ ⌈|c| * e⌉₊ * Hgt g ^ r :=
        mul_le_mul_of_nonneg_right (exp_le_pow hH he hL c g) hg
      _ = _ := by rw [pow_add, mul_assoc]
  · intro r' hr g
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_invariantHeight hH g) hr) (Real.exp_pos _).le

end IsobaricSumTheory
end
