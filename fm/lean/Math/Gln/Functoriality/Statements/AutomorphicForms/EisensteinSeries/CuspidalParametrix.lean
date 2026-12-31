import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace ParametrixCuspidalPart
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]
def UnipotentAverageDifference (o : Oper H) {Z : Type} [MeasurableSpace Z] (ν : Measure Z) (R : Z → H) (φ : H → ℂ) (y : H) : ℂ :=
  o.act φ y - ∫ z, o.act φ (R z * y) ∂ν
theorem measurable_Lfun (o : Oper H) {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [SFinite ν] (R : Z → H)
    (mR : Measurable R) (φ : H → ℂ) (m : Measurable (o.act φ)) : Measurable (UnipotentAverageDifference o ν R φ) := by
  have h1 : Measurable (Function.uncurry fun (y : H) (z : Z) => o.act φ (R z * y)) :=
    m.comp ((mR.comp measurable_snd).mul measurable_fst)
  have h2 := (StronglyMeasurable.integral_prod_right (ν := ν) h1.stronglyMeasurable).measurable
  exact m.sub h2
theorem core (wt : H → ℝ) (hpos : ∀ g, 0 < wt g) (P : Set H) (o : Oper H) {Z : Type} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (R : Z → H) (mR : Measurable R) (C V : Set H) (C' e : ℝ) (he : 0 ≤ e) (hC' : 0 ≤ C')
    (hloc : ∀ φ, MemWeightedSpace wt φ → IsBorelLocallyBounded φ) (hact : ∀ φ, IsBorelLocallyBounded φ → IsBorelLocallyBounded (o.act φ))
    (hadd : ∀ φ ψ, IsBorelLocallyBounded φ → IsBorelLocallyBounded ψ → o.act (φ + ψ) = o.act φ + o.act ψ)
    (hsm : ∀ (c : ℂ) φ, o.act (c • φ) = c • o.act φ)
    (hwt : ∀ g, ∀ x ∈ C, wt (g * x) ≤ C' * wt g)
    (hS : ∀ φ, IsBorelLocallyBounded φ → ∀ y, ∀ y' ∈ V, ∀ b, (∀ x ∈ C, ‖φ (y * x)‖ ≤ b) → ‖o.act φ (y * y') - o.act φ y‖ ≤ e * b)
    (hV : ∀ z, ∀ y ∈ P, y⁻¹ * R z * y ∈ V) : IsWeightedOperator wt P (UnipotentAverageDifference o ν R) (e * C') := by
  have key : ∀ φ b, InE wt φ b → ∀ y ∈ P, ∀ z, ‖o.act φ (R z * y) - o.act φ y‖ ≤ e * (b * C' * wt y) := by
    intro φ b hb y hy z
    have hl : IsBorelLocallyBounded φ := hloc φ ⟨b, hb⟩
    have h := hS φ hl y _ (hV z y hy) (b * C' * wt y) (fun x hx => ?_)
    · have : y * (y⁻¹ * R z * y) = R z * y := by group
      rwa [this] at h
    · have hb0 : 0 ≤ b := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb.2 (y * x))) (hpos _)
      calc ‖φ (y * x)‖ ≤ b * wt (y * x) := hb.2 _
        _ ≤ b * (C' * wt y) := mul_le_mul_of_nonneg_left (hwt y x hx) hb0
        _ = b * C' * wt y := by ring
  have mz : ∀ φ, IsBorelLocallyBounded φ → ∀ y, Measurable fun z => o.act φ (R z * y) := fun φ hl y =>
    (hact φ hl).1.comp (mR.mul_const y)
  have hint : ∀ φ, MemWeightedSpace wt φ → ∀ y ∈ P, Integrable (fun z => o.act φ (R z * y)) ν := by
    rintro φ ⟨b, hb⟩ y hy
    refine Integrable.of_bound (mz φ (hloc φ ⟨b, hb⟩) y).aestronglyMeasurable
      (‖o.act φ y‖ + e * (b * C' * wt y)) (Eventually.of_forall fun z => ?_)
    have := key φ b hb y hy z
    have h2 := norm_sub_norm_le (o.act φ (R z * y)) (o.act φ y)
    linarith
  refine ⟨mul_nonneg he hC', fun φ h => measurable_Lfun o ν R mR φ (hact φ (hloc φ h)).1, ?_, ?_, ?_⟩
  · intro φ b hb y hy
    have hi := hint φ ⟨b, hb⟩ y hy
    have h1 : UnipotentAverageDifference o ν R φ y = ∫ z, (o.act φ y - o.act φ (R z * y)) ∂ν := by
      rw [integral_sub (integrable_const _) hi]
      simp [UnipotentAverageDifference]
    rw [h1]
    have h2 := norm_integral_le_of_norm_le_const (μ := ν) (f := fun z => o.act φ y - o.act φ (R z * y))
      (C := e * (b * C' * wt y)) (Eventually.of_forall fun z => by
        rw [norm_sub_rev]; exact key φ b hb y hy z)
    simp only [probReal_univ, mul_one] at h2
    calc _ ≤ _ := h2
      _ = e * C' * b * wt y := by ring
  · intro φ ψ hφ hψ y hy
    have e1 := hadd φ ψ (hloc φ hφ) (hloc ψ hψ)
    simp only [UnipotentAverageDifference, e1, Pi.add_apply]
    rw [integral_add (hint φ hφ y hy) (hint ψ hψ y hy)]
    ring
  · intro c φ hφ y hy
    simp only [UnipotentAverageDifference, hsm, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    ring
end gen
end ParametrixCuspidalPart
theorem parametrix_cuspidal_part : ParametrixCuspidalPartOfInputs := by
  intro hB hO hW hD K _ _ n j M Ω Ck c₀ c r o hSie hSmo ε hε
  obtain ⟨C, hCc, hC⟩ := hSmo
  have hw := (hW hB K n).2.2.2 c r
  obtain ⟨hwm, hwpos, hwinv, hwsc, hwq, hwb, -, -⟩ := hw
  obtain ⟨C₀, hC₀⟩ := hwq C hCc
  set C' : ℝ := max C₀ 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨V, hV, hVS⟩ := hC (ε / C') (div_pos hε hC'pos)
  obtain ⟨T, q, mq, hq⟩ := hD hB K n Ω Ck M.Q c₀ j hSie M.cpt V hV
  let _i := M.ms
  have _p := M.prob
  have hop := (hO K n).2.2.1
  have mR : Measurable fun z => rationalToAdelicGL₄ K _ (q (adelicUnipotent (M.x z))) * adelicUnipotent (M.x z) :=
    (mq.comp M.mx).mul M.mx
  have hloc : ∀ φ : G K n → ℂ, MemWeightedSpace (heightWeight₂ c r : G K n → ℝ) φ → IsBorelLocallyBounded φ := by
    rintro φ ⟨b, hb⟩
    refine ⟨hb.1, fun Q hQ => ?_⟩
    obtain ⟨B, hB'⟩ := hwb Q hQ
    refine ⟨|b| * B, fun g hg => (hb.2 g).trans ?_⟩
    exact (mul_le_mul_of_nonneg_right (le_abs_self b) (hwpos g).le).trans
      (mul_le_mul_of_nonneg_left (hB' g hg) (abs_nonneg b))
  have hWO := ParametrixCuspidalPart.core (heightWeight₂ c r) hwpos (Deep Ω Ck c₀ j T) o M.ν _ mR C V C' (ε / C') (div_pos hε hC'pos).le hC'pos.le hloc
    (fun φ h => (hop o φ).1 h) (fun φ ψ h h' => (hop o φ).2.2.2.1 ψ h h') (fun c φ => (hop o φ).2.2.1 c)
    (fun g x hx => (hC₀ g x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hwpos g).le)) hVS
    (fun z y hy => by
      have := hq (M.x z) (M.mem z) y hy
      exact this)
  rw [div_mul_cancel₀ _ hC'pos.ne'] at hWO
  refine ⟨T, ParametrixCuspidalPart.UnipotentAverageDifference o M.ν _, hWO, fun φ hl hi y => ?_⟩
  have hinv : IsLeftRationalInvariant (o.act φ) := fun γ g => by
    simp only [Oper.act, mul_assoc, hi _]
  simp only [ParametrixCuspidalPart.UnipotentAverageDifference, ConstantTermMeasure.ct, mul_assoc, hinv _]
end IsobaricSumTheory
end
