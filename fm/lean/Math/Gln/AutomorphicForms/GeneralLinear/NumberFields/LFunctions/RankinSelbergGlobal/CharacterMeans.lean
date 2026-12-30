import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.RootExchangePatterns

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs.Patterns
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top GeneralLinearForms.Growth.RootExchange₄

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {U V : Subgroup (G k n)} {χ φ φ' φ'' : G k n → ℂ}

variable (k n) in
structure Law where
  Ω : Type
  [m : MeasurableSpace Ω]
  P : Measure Ω
  [p : IsProbabilityMeasure P]
  a : Ω → G k n
  ha : Measurable a
attribute [instance] Law.m Law.p
def Law.app (T : Law k n) (χ φ : G k n → ℂ) (g : G k n) : ℂ := ∫ x, φ (T.a x * g) * conj (χ (T.a x)) ∂T.P
structure IsUnitaryCharacterOn₂ (U : Subgroup (G k n)) (χ : G k n → ℂ) : Prop where
  cont : Continuous χ
  nrm g : ‖χ g‖ = 1
  mul : ∀ u ∈ U, ∀ v ∈ U, χ (u * v) = χ u * χ v
def Eqv (U : Subgroup (G k n)) (χ φ : G k n → ℂ) : Prop := ∀ u ∈ U, ∀ g, φ (u * g) = χ u * φ g
def Mean (U : Subgroup (G k n)) (χ φ φ' : G k n → ℂ) : Prop := ∃ T : Law k n, (∀ x, T.a x ∈ U) ∧ φ' = T.app χ φ

theorem IsUnitaryCharacterOn₂.conj (h : IsUnitaryCharacterOn₂ U χ) (g) : χ g * conj (χ g) = 1 := by rw [mul_conj, normSq_eq_norm_sq, h.nrm]; simp
theorem IsUnitaryCharacterOn₂.ne (h : IsUnitaryCharacterOn₂ U χ) (g) : χ g ≠ 0 := left_ne_zero_of_mul_eq_one (h.conj g)
theorem IsUnitaryCharacterOn₂.one (h : IsUnitaryCharacterOn₂ U χ) : χ 1 = 1 := mul_left_cancel₀ (h.ne 1) (by rw [← h.mul _ U.one_mem _ U.one_mem, mul_one, mul_one])
theorem Mean.mono (h : Mean V χ φ φ') (e : V ≤ U) : Mean U χ φ φ' := let ⟨T, a, b⟩ := h; ⟨T, fun x => e (a x), b⟩
theorem Mean.refl (h : IsUnitaryCharacterOn₂ U χ) : Mean V χ φ φ :=
  ⟨{ Ω := Unit, P := .dirac (), a := fun _ => 1, ha := measurable_const }, fun _ => V.one_mem, funext fun g => by simp [Law.app, h.one]⟩
theorem app_eqv (h : IsUnitaryCharacterOn₂ U χ) (e : Eqv V χ φ) {T : Law k n} (hT : ∀ x, T.a x ∈ V) : T.app χ φ = φ := funext fun g => by
  have : ∀ x, φ (T.a x * g) * conj (χ (T.a x)) = φ g := fun x => by rw [e _ (hT x), mul_right_comm, h.conj, one_mul]
  simp [Law.app, this]
theorem int2 (h : IsUnitaryCharacterOn₂ U χ) (φ : AdelicBoundedContinuous k n) (S T : Law k n) (g) :
    Integrable (Function.uncurry fun x y => φ (S.a y * (T.a x * g)) * conj (χ (S.a y)) * conj (χ (T.a x))) (T.P.prod S.P) := by
  have c := (continuous_conj.comp h.cont).measurable
  refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) ‖φ‖ (.of_forall fun p => ?_)
  · exact ((φ.continuous.measurable.comp ((S.ha.comp measurable_snd).mul ((T.ha.comp measurable_fst).mul_const g))).mul
      (c.comp (S.ha.comp measurable_snd))).mul (c.comp (T.ha.comp measurable_fst))
  · simpa [Function.uncurry, h.nrm] using φ.norm_coe_le_norm _
theorem Mean.trans (h : IsUnitaryCharacterOn₂ U χ) {φ : AdelicBoundedContinuous k n} (a : Mean U χ φ φ') (b : Mean U χ φ' φ'') : Mean U χ φ φ'' := by
  obtain ⟨S, s, rfl⟩ := a
  obtain ⟨T, t, rfl⟩ := b
  refine ⟨{ Ω := T.Ω × S.Ω, P := T.P.prod S.P, a := fun p => S.a p.2 * T.a p.1, ha := (S.ha.comp measurable_snd).mul (T.ha.comp measurable_fst) },
    fun p => U.mul_mem (s _) (t _), funext fun g => ?_⟩
  simp only [Law.app, ← integral_mul_const, h.mul _ (s _) _ (t _), map_mul, mul_assoc (S.a _), ← mul_assoc (φ _)]
  exact integral_integral (int2 h φ S T g)
theorem app_comm (h : IsUnitaryCharacterOn₂ U χ) {φ : AdelicBoundedContinuous k n} {S T : Law k n} (e : ∀ x y g, φ (S.a y * (T.a x * g)) = φ (T.a x * (S.a y * g))) :
    T.app χ (S.app χ φ) = S.app χ (T.app χ φ) := funext fun g => by
  simp only [Law.app, ← integral_mul_const]
  rw [integral_integral_swap (int2 h φ S T g)]
  simp only [e, mul_right_comm]
theorem Eqv.swap (h : IsUnitaryCharacterOn₂ U χ) (e : Eqv V χ φ) {u v} (hu : u ∈ U) (hv : v ∈ U) (c : u * v * u⁻¹ * v⁻¹ ∈ V) (g) : φ (u * (v * g)) = φ (v * (u * g)) := by
  have h1 : χ (u * v * u⁻¹ * v⁻¹) = 1 := mul_right_cancel₀ (h.ne (v * u)) (by
    rw [← h.mul _ (by apply_rules [U.mul_mem, U.inv_mem]) _ (U.mul_mem hv hu), one_mul, h.mul _ hv _ hu, mul_comm (χ v), ← h.mul _ hu _ hv]; congr 1; group)
  rw [← one_mul (φ (v * _)), ← h1, ← e _ c]; congr 1; group

variable {ι : Type} [Fintype ι] {a : (ι → Ad k) → G k n}
def cube (a : (ι → Ad k) → G k n) (c : Continuous a) : Law k n :=
  { Ω := ι → Ad k, P := (muP k ι).restrict (Set.univ.pi fun _ => D0 k), p := (adelicAnalysis_average_holds k ι).prob, a := a, ha := c.measurable }
theorem cube_app (c : Continuous a) (g) : (cube a c).app χ φ g = avg fun x => φ (a x * g) * conj (χ (a x)) := rfl
theorem Eqv.step (h : IsUnitaryCharacterOn₂ U χ) (e : Eqv V χ φ) (cφ : Continuous φ) (c : Continuous a) (le : V ≤ U) (hN : ∀ u ∈ U, ∀ f ∈ V, u * f * u⁻¹ ∈ V) (ha : ∀ x, a x ∈ U)
    (add : ∀ x y, a (x + y) = a x * a y) (gen : ∀ u ∈ U, ∃ x, u * (a x)⁻¹ ∈ V) (per : ∀ ξ, χ (a (ra ξ)) = 1 ∧ ∀ g, φ (a (ra ξ) * g) = φ g) :
    Eqv U χ ((cube a c).app χ φ) := fun u hu g => by
  obtain ⟨y, hy⟩ := gen u hu
  obtain ⟨f, rfl⟩ : ∃ f, u = f * a y := ⟨u * (a y)⁻¹, by group⟩
  rw [mul_inv_cancel_right] at hy
  rw [cube_app, cube_app, ← (adelicAnalysis_average_holds k ι).shift (fun x => φ (a x * g) * conj (χ (a x))) y
    ((cφ.comp (c.mul continuous_const)).mul (continuous_conj.comp (h.cont.comp c))) fun ξ x => by
      simp only [add, h.mul _ (ha _) _ (ha _), per ξ, mul_assoc, one_mul], ← avg_mul]
  refine congrArg avg (funext fun x => ?_)
  rw [mul_assoc f, e.swap h (ha x) (le hy) (V.mul_mem (hN _ (ha x) _ hy) (V.inv_mem hy)), e _ hy, add, h.mul _ (ha _) _ (ha _), h.mul _ (le hy) _ (ha _), map_mul, mul_assoc (a x)]
  linear_combination (-χ f * φ (a x * (a y * g)) * conj (χ (a x))) * h.conj (a y)

end GeneralLinearForms.Pairs.Patterns
