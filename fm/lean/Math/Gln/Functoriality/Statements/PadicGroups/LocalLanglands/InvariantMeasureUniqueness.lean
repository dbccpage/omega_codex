import Gln.Functoriality.Statements.Statements.LocalLanglands.Consistency
open MeasureTheory Set Function
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCorrespondence
namespace InvariantMeasureOpenOrbits
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] [TopologicalSpace X]
  [ContinuousSMul G X] [MeasurableSpace X] [BorelSpace X]
  (K : Subgroup G) [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [CompactSpace K]
  (P : Measure K) [IsProbabilityMeasure P] [P.IsMulLeftInvariant]
def orb (y : X) : Set X := range fun k : K => (k : G) • y
def act (k : K) (z : X) : X := ((k⁻¹ : K) : G) • z
theorem act_cont : Continuous fun p : K × X => act K p.1 p.2 := by
  unfold act
  fun_prop
theorem act_mem {y z : X} (k : K) (h : z ∈ orb K y) : act K k z ∈ orb K y := by
  obtain ⟨k0, rfl⟩ := h
  exact ⟨k⁻¹ * k0, by simp [act, mul_smul]⟩
theorem act_mem' {y z : X} (k : K) (h : act K k z ∈ orb K y) : z ∈ orb K y := by
  obtain ⟨k0, e⟩ := h
  refine ⟨k * k0, ?_⟩
  have : z = (k : G) • act K k z := by simp [act]
  rw [this, ← e]
  simp [mul_smul]
theorem act_mul (k k0 : K) (y : X) : act K k ((k0 : G) • y) = act K (k0⁻¹ * k) y := by
  simp [act, mul_smul]
theorem orbit_formula (μ : Measure X) (hinv : ∀ (g : G) (s : Set X), MeasurableSet s → μ ((g • ·) ⁻¹' s) = μ s)
    (y : X) (hO : IsOpen (orb K y)) (hf : μ (orb K y) ≠ ∞) (A : Set X) (hA : MeasurableSet A) :
    μ (A ∩ orb K y) = μ (orb K y) * P {k | act K k y ∈ A} := by
  have hOm := hO.measurableSet
  have hact : Measurable fun p : K × X => act K p.1 p.2 := (act_cont K).measurable
  have hk : ∀ k : K, Measurable (act K k) := fun k => hact.comp (measurable_prodMk_left (x := k))
  have hz : ∀ z : X, Measurable fun k : K => act K k z := fun z => hact.comp (measurable_prodMk_right (y := z))
  let f : K → X → ℝ≥0∞ := fun k z => A.indicator 1 (act K k z)
  have hfm : Measurable (uncurry f) := (measurable_one.indicator hA).comp hact
  have : IsFiniteMeasure (μ.restrict (orb K y)) := ⟨by simpa using hf.lt_top⟩
  have s1 : ∀ k, ∫⁻ z, f k z ∂μ.restrict (orb K y) = μ (A ∩ orb K y) := fun k => by
    have e : (fun z => f k z) = (act K k ⁻¹' A).indicator 1 := by
      funext z; by_cases h : act K k z ∈ A <;> simp [f, h]
    rw [e, lintegral_indicator_one (hk k hA), Measure.restrict_apply (hk k hA)]
    have e2 : act K k ⁻¹' A ∩ orb K y = ((((k⁻¹ : K) : G)) • ·) ⁻¹' (A ∩ orb K y) := by
      ext z
      exact ⟨fun h => ⟨h.1, act_mem K k h.2⟩, fun h => ⟨h.1, act_mem' K k h.2⟩⟩
    rw [e2, hinv _ _ (hA.inter hOm)]
  have s2 : ∀ z ∈ orb K y, ∫⁻ k, f k z ∂P = P {k | act K k y ∈ A} := by
    rintro _ ⟨k0, rfl⟩
    have e : (fun k => f k ((k0 : G) • y)) = fun k => (fun k => A.indicator (1 : X → ℝ≥0∞) (act K k y)) (k0⁻¹ * k) :=
      funext fun k => by simp only [f, act_mul]
    rw [e, lintegral_mul_left_eq_self (fun k => A.indicator (1 : X → ℝ≥0∞) (act K k y)) k0⁻¹]
    have e3 : (fun k => A.indicator (1 : X → ℝ≥0∞) (act K k y)) = {k | act K k y ∈ A}.indicator 1 := by
      funext k; simp [Set.indicator]
    rw [e3]
    exact lintegral_indicator_one ((hz y) hA)
  calc μ (A ∩ orb K y) = ∫⁻ _ : K, μ (A ∩ orb K y) ∂P := by simp
    _ = ∫⁻ k, ∫⁻ z, f k z ∂μ.restrict (orb K y) ∂P := by simp only [s1]
    _ = ∫⁻ z, ∫⁻ k, f k z ∂P ∂μ.restrict (orb K y) := lintegral_lintegral_swap hfm.aemeasurable
    _ = ∫⁻ z in orb K y, P {k | act K k y ∈ A} ∂μ := setLIntegral_congr_fun hOm s2
    _ = _ := by simp [mul_comm]
theorem ratio [P.IsOpenPosMeasure] {y y' : X} (g : G) (hg : g • y = y') (hO : IsOpen (orb K y)) (hO' : IsOpen (orb K y')) :
    ∃ p s : ℝ≥0∞, p ≠ 0 ∧ p ≠ ∞ ∧ s ≠ 0 ∧ s ≠ ∞ ∧ ∀ μ : Measure X,
      (∀ (g : G) (s : Set X), MeasurableSet s → μ ((g • ·) ⁻¹' s) = μ s) → μ (orb K y) ≠ ∞ → μ (orb K y') ≠ ∞ →
      μ (orb K y') * p = μ (orb K y) * s := by
  have hs : Continuous fun z : X => g • z := continuous_const_smul g
  have hi : Continuous fun z : X => g⁻¹ • z := continuous_const_smul g⁻¹
  let U : Set X := orb K y' ∩ (fun z => g⁻¹ • z) ⁻¹' orb K y
  let V : Set X := orb K y ∩ (fun z => g • z) ⁻¹' orb K y'
  have oU : IsOpen U := hO'.inter (hO.preimage hi)
  have oV : IsOpen V := hO.inter (hO'.preimage hs)
  have self : ∀ w : X, w ∈ orb K w := fun w => ⟨1, by simp⟩
  have mU : y' ∈ U := ⟨self _, by simpa [← hg] using self y⟩
  have mV : y ∈ V := ⟨self _, by simpa [hg] using self y'⟩
  have pos : ∀ {W : Set X} {w : X}, IsOpen W → w ∈ W → P {k | act K k w ∈ W} ≠ 0 := fun {W w} oW hw => by
    have c : Continuous fun k : K => act K k w := (act_cont K).comp (continuous_id.prodMk continuous_const)
    exact ((oW.preimage c).measure_pos P ⟨1, by simpa [act] using hw⟩).ne'
  have fin : ∀ S : Set K, P S ≠ ∞ := fun S => measure_ne_top P S
  refine ⟨_, _, pos oU mU, fin _, pos oV mV, fin _, fun μ hinv h1 h2 => ?_⟩
  have eU := orbit_formula K P μ hinv y' hO' h2 U oU.measurableSet
  have eV := orbit_formula K P μ hinv y hO h1 V oV.measurableSet
  have e1 : U ∩ orb K y' = U := Set.inter_eq_left.2 inter_subset_left
  have e2 : V ∩ orb K y = V := Set.inter_eq_left.2 inter_subset_left
  have e3 : (fun z => g • z) ⁻¹' U = V := by
    ext z
    simp only [U, V, mem_preimage, mem_inter_iff, inv_smul_smul]
    exact and_comm
  rw [e1] at eU
  rw [e2] at eV
  rw [← eU, ← eV, ← e3, hinv g U oU.measurableSet]
theorem uniq [P.IsOpenPosMeasure] {ι : Type*} [Countable ι] (y : ι → X) (i0 : ι) (hO : ∀ a, IsOpen (orb K (y a)))
    (hd : Pairwise (Disjoint on fun a => orb K (y a))) (hc : ∀ z, ∃ a, z ∈ orb K (y a))
    (ht : ∀ a, ∃ g : G, g • y i0 = y a) (μ μ' : Measure X) (f1 : IsFiniteMeasureOnCompacts μ)
    (f2 : IsFiniteMeasureOnCompacts μ') (h1 : ∀ (g : G) (s : Set X), MeasurableSet s → μ ((g • ·) ⁻¹' s) = μ s)
    (h2 : ∀ (g : G) (s : Set X), MeasurableSet s → μ' ((g • ·) ⁻¹' s) = μ' s) (n1 : μ ≠ 0) (n2 : μ' ≠ 0) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ' = c • μ := by
  have cpt : ∀ a, IsCompact (orb K (y a)) := fun a => isCompact_range (by fun_prop)
  have t1 : ∀ a, μ (orb K (y a)) ≠ ∞ := fun a => (cpt a).measure_lt_top.ne
  have t2 : ∀ a, μ' (orb K (y a)) ≠ ∞ := fun a => (cpt a).measure_lt_top.ne
  have dec : ∀ (ν : Measure X) (A : Set X), MeasurableSet A → ν A = ∑' a, ν (A ∩ orb K (y a)) := fun ν A hA => by
    have e : A = ⋃ a, A ∩ orb K (y a) := by
      ext z; simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun h => let ⟨a, ha⟩ := hc z; ⟨a, h, ha⟩, fun ⟨_, h, _⟩ => h⟩
    conv_lhs => rw [e]
    exact measure_iUnion (fun a b hab => (hd hab).mono inter_subset_right inter_subset_right)
      fun a => hA.inter (hO a).measurableSet
  choose p s p0 p1 s0 s1 R using fun a => let ⟨g, hg⟩ := ht a; ratio K P g hg (hO i0) (hO a)
  have nz : ∀ ν : Measure X, ν ≠ 0 → (∀ (g : G) (s : Set X), MeasurableSet s → ν ((g • ·) ⁻¹' s) = ν s) →
      (∀ a, ν (orb K (y a)) ≠ ∞) → ν (orb K (y i0)) ≠ 0 := fun ν n hν tν z => by
    refine n (Measure.measure_univ_eq_zero.1 ?_)
    rw [dec ν univ MeasurableSet.univ]
    refine ENNReal.tsum_eq_zero.2 fun a => ?_
    have := R a ν hν (tν i0) (tν a)
    rw [z, zero_mul] at this
    rw [univ_inter]
    exact (mul_eq_zero.1 this).resolve_right (p0 a)
  have m0 := nz μ n1 h1 t1
  have m0' := nz μ' n2 h2 t2
  set c : ℝ≥0∞ := μ' (orb K (y i0)) / μ (orb K (y i0)) with hcdef
  have c0 : c ≠ 0 := ENNReal.div_ne_zero.2 ⟨m0', t1 i0⟩
  have cT : c ≠ ∞ := ENNReal.div_ne_top (t2 i0) m0
  have hm : ∀ a, μ' (orb K (y a)) = c * μ (orb K (y a)) := fun a => by
    have r1 := R a μ h1 (t1 i0) (t1 a)
    have r2 := R a μ' h2 (t2 i0) (t2 a)
    have : μ' (orb K (y a)) * p a = (c * μ (orb K (y a))) * p a := by
      rw [r2, mul_assoc, r1, ← mul_assoc, hcdef, ENNReal.div_mul_cancel m0 (t1 i0)]
    exact (ENNReal.mul_left_inj (p0 a) (p1 a)).1 this
  refine ⟨c.toNNReal, fun z => c0 ((ENNReal.toNNReal_eq_zero_iff c).1 z |>.resolve_right cT), ?_⟩
  ext A hA
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal cT, dec μ' A hA, dec μ A hA,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [orbit_formula K P μ' h2 _ (hO a) (t2 a) A hA, orbit_formula K P μ h1 _ (hO a) (t1 a) A hA, hm a, mul_assoc]
end InvariantMeasureOpenOrbits
end LocalCorrespondence
end
