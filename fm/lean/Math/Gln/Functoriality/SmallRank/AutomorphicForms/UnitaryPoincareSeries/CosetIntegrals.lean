import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.LocalEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.FundamentalDomains
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.AdelicUnitaryBasic
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.BumpPoincareSeries
section
open MeasureTheory Filter Topology Set Function
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.CosetIntegralVanishing
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

theorem enorm_real_nn {r : ℝ} (h : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h]

theorem coset_zero (μ : Measure H) [μ.IsHaarMeasure] {N : Subgroup H} (hN : IsClosed (N : Set H))
    (ν : Measure N) [ν.IsHaarMeasure] {Φ : H → ℂ} (hc : Continuous Φ) (hs : HasCompactSupport Φ)
    (h0 : ∀ x, ∫ a, Φ (a.1 * x) ∂ν = 0) : ∫ x, Φ x ∂μ = 0 := by
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup hN
  obtain ⟨f, f1, -, fc, f01⟩ := exists_continuous_one_zero_of_isCompact hs isClosed_empty (disjoint_empty _)
  have fnn : ∀ x, 0 ≤ f x := fun x => (f01 x).1
  let B : H → ℝ := fun x => ∫ a : N, f (a.1⁻¹ * x) ∂ν
  have bm : Measurable fun p : H × N => f (p.2.1⁻¹ * p.1) :=
    f.continuous.measurable.comp ((measurable_subtype_coe.comp measurable_snd).inv.mul measurable_fst)
  have Bm : Measurable B := bm.stronglyMeasurable.integral_prod_right'.measurable
  have ct : ∀ x, Continuous fun a : N => f (a.1⁻¹ * x) := fun x => by fun_prop
  have cs : ∀ x, HasCompactSupport fun a : N => f (a.1⁻¹ * x) := fun x =>
    fc.comp_isClosedEmbedding (((Homeomorph.inv H).trans (Homeomorph.mulRight x)).isClosedEmbedding.comp
      hN.isClosedEmbedding_subtypeVal)
  have bi : ∀ x, Integrable (fun a : N => f (a.1⁻¹ * x)) ν := fun x => (ct x).integrable_of_hasCompactSupport (cs x)
  have Bnn : ∀ x, 0 ≤ B x := fun x => integral_nonneg fun a => fnn _
  have Bpos : ∀ x, Φ x ≠ 0 → B x ≠ 0 := fun x hx => by
    refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : N)) (ct x) (cs x)
      (fun a => fnn _) ?_).ne'
    have : f x = 1 := f1 (subset_tsupport _ hx)
    simp [this]
  have Binv : ∀ (b : N) x, B (b.1 * x) = B x := fun b x => by
    refine (integral_mul_left_eq_self (fun a : N => f (a.1⁻¹ * (b.1 * x))) b).symm.trans ?_
    simp [B, mul_assoc]
  let P : H → ℂ := fun x => Φ x / (B x : ℂ)
  have Pm : Measurable P := hc.measurable.div (Complex.measurable_ofReal.comp Bm)
  have PB : ∀ x, P x * (B x : ℂ) = Φ x := fun x => by
    by_cases h : Φ x = 0
    · simp [P, h]
    · have : (B x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Bpos x h)
      simp [P, this]
  have hm : Measurable (uncurry fun x (a : N) => P x * (f (a.1⁻¹ * x) : ℂ)) :=
    (Pm.comp measurable_fst).mul (Complex.measurable_ofReal.comp bm)
  have hm2 : Measurable (uncurry fun x (a : N) => P (a.1 * x) * (f x : ℂ)) :=
    (Pm.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)).mul
      (Complex.measurable_ofReal.comp (f.continuous.measurable.comp measurable_fst))
  have i1 : Integrable (uncurry fun x (a : N) => P x * (f (a.1⁻¹ * x) : ℂ)) (μ.prod ν) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.enorm.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) (hc.integrable_of_hasCompactSupport hs (μ := μ)).2
    simp only [uncurry, enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top, ← PB x, enorm_mul, enorm_real_nn (Bnn x),
      ofReal_integral_eq_lintegral_ofReal (bi x) (Eventually.of_forall fun a => fnn _)]
    simp only [enorm_real_nn (fnn _)]
  have i2 : Integrable (uncurry fun x (a : N) => P (a.1 * x) * (f x : ℂ)) (μ.prod ν) := by
    refine ⟨hm2.aestronglyMeasurable, ?_⟩
    have := i1.2
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm.enorm.aemeasurable] at this
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm2.enorm.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun a => ?_) this
    rw [← lintegral_mul_left_eq_self (fun x => ‖uncurry (fun x (a : N) => P x * (f (a.1⁻¹ * x) : ℂ)) (x, a)‖ₑ) a.1]
    simp [uncurry]
  calc ∫ x, Φ x ∂μ = ∫ x, ∫ a : N, P x * (f (a.1⁻¹ * x) : ℂ) ∂ν ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show Φ x = ∫ a : N, P x * (f (a.1⁻¹ * x) : ℂ) ∂ν
        rw [integral_const_mul, integral_complex_ofReal, PB]
    _ = ∫ a : N, ∫ x, P (a.1 * x) * (f x : ℂ) ∂μ ∂ν := by
        rw [integral_integral_swap i1]
        refine integral_congr_ae (Eventually.of_forall fun a => ?_)
        show ∫ x, P x * (f (a.1⁻¹ * x) : ℂ) ∂μ = ∫ x, P (a.1 * x) * (f x : ℂ) ∂μ
        rw [← integral_mul_left_eq_self (fun x => P x * (f (a.1⁻¹ * x) : ℂ)) a.1]
        simp
    _ = 0 := by
        rw [← integral_integral_swap i2]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
        show ∫ a : N, P (a.1 * x) * (f x : ℂ) ∂ν = 0
        have e : ∀ a : N, P (a.1 * x) = Φ (a.1 * x) / (B x : ℂ) := fun a => by simp only [P, Binv]
        simp only [e]
        rw [integral_mul_const, integral_div, h0]
        simp
end UnitaryConverseTheorem.CosetIntegralVanishing
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open Function (mulSupport)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def fp (wv : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ) (τ : ℝ) (g : UnitaryLift.AdelicOddUnitary E n) : ℂ := ∏ᶠ v, wv τ v (pV v g)

def StAvg : Prop := ∀ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [μ.IsMulLeftInvariant] [SFinite μ] {Γ N : Subgroup H} [Countable Γ]
  {ν : Measure N} [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [SFinite ν] [ν.IsInvInvariant] {F : Set N}
  (hF : IsFundamentalDomain (Γ.subgroupOf N) F ν) (hF1 : ν F = 1) {DN : Set H}
  (hDN : IsFundamentalDomain (Γ ⊓ N : Subgroup H) DN μ) (hDNm : MeasurableSet DN) {w φ : H → ℂ} {χ : N → ℂ}
  (hw : Measurable w) (hφ : Measurable φ) {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) (hχ : Measurable χ) (hχ1 : ∀ x, ‖χ x‖ = 1)
  (hwχ : ∀ (x : N) g, w (x.1 * g) = χ x * w g) (hχΓ : ∀ x : N, x.1 ∈ Γ → χ x = 1)
  (hφΓ : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) (hwi : ∫⁻ g in DN, ‖w g‖ₑ ∂μ ≠ ∞),
  ∫ g in DN, w g * φ g ∂μ = ∫ g in DN, w g * ∫ e in F, φ (e.1 * g) * χ e ∂ν ∂μ

def StCuspM : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → Unr E → ∀ (v : V E)
  (m0 : LocalOddUnitary n v → ℂ), IsLocallyConstant m0 → HasCompactSupport m0 →
  (∀ j, 1 ≤ j → j ≤ n → ∀ ν : Measure (UnitaryLift.UQ n j (SemilocalCompletion v)), ν.IsHaarMeasure → ∀ x y, ∫ u, m0 (x * u.1 * y) ∂ν = 0) →
  ∀ A : UnitaryLift.AdelicOddUnitary E n → ℂ, Continuous A → (∀ γ ∈ ΓG E n, ∀ g, A (γ * g) = A g) →
  (∀ g, ∫ x, m0 x * A (g * Pl.localGroupEmbeddingHom v x) ∂haarAny _ = A g) → Cuspidal (ΓG E n) (𝒩G E n) A

def StFp : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ψ : UnramifiedTraceCharacter E)
  (wv : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ), PlaceDecomposition ψ n → IsLocalFunctionFamily ψ wv →
  (∀ g, ∃ C, ∀ τ, ‖fp wv τ g‖ ≤ C) ∧ Continuous (fun p : ℝ × UnitaryLift.AdelicOddUnitary E n => fp wv p.1 p.2) ∧
  (∃ J : Subgroup (FiniteAdelicSubgroup E n), IsOpen (J : Set (FiniteAdelicSubgroup E n)) ∧ ∀ τ g, ∀ j ∈ J, fp wv τ (g * j.1) = fp wv τ g) ∧
  (∀ τ g, ∀ y ∈ ArchimedeanUnitarySubgroup E n, fp wv τ (g * y) = fp wv τ g) ∧
  (∀ τ g, (mulSupport fun v => wv τ v (pV v g)).Finite) ∧ (∀ τ v, Continuous (wv τ v)) ∧
  (∀ K : Set (UnitaryLift.AdelicOddUnitary E n), IsCompact K → ∃ C, ∀ τ, ∀ g ∈ K, ‖fp wv τ g‖ ≤ C) ∧
  (∀ τ, ∀ u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ∀ g, fp wv τ (u * g) = (∏ᶠ v, semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument (pV v u))) * fp wv τ g) ∧
  ∀ u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), (mulSupport fun v => semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument (pV v u))).Finite

def StBdd : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ψ : UnramifiedTraceCharacter E), Base → Unr E → 1 ≤ n →
  PlaceDecomposition ψ n → ∀ (μ : Measure (UnitaryLift.AdelicOddUnitary E n)), μ.IsHaarMeasure → ∀ (A α : UnitaryLift.AdelicOddUnitary E n → ℂ), Aut A → Cuspidal (ΓG E n) (𝒩G E n) A →
  α ∈ UnitaryTestFunctions _ → LocalHarmonicAnalysis.CuspFormDecay.cv μ α A = A → (∀ K2, IsCompact K2 → ∃ B r : ℝ, 0 ≤ B ∧ LocBd μ K2 B r A) → ∃ C, ∀ g, ‖A g‖ ≤ C


def StCount : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ψ : UnramifiedTraceCharacter E), Base → Unr E → 1 ≤ n →
  PlaceDecomposition ψ n → ∀ S : Set (UnitaryLift.AdelicOddUnitary E n), IsCompact S → ∃ C r : ℝ, 0 ≤ C ∧ ∀ g y : UnitaryLift.AdelicOddUnitary E n,
    ∑' γ : ΓG E n, {x | g⁻¹ * x ∈ S}.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1⁻¹ * y) ≤ ENNReal.ofReal (C * UnitaryWhittaker.ht g.1 ^ r)

def StTest : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (ι : Type) [Fintype ι] [DecidableEq ι]
  (S : Matrix ι ι (AdeleRingProduct E)), ∀ α ∈ UnitaryTestFunctions S, Continuous α ∧ HasCompactSupport α

def StWφ : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n), Base → Unr E →
  1 ≤ n → PlaceDecomposition ψ n → ∀ φ : UnitaryLift.AdelicOddUnitary E n → ℂ, Continuous φ → (∃ C, ∀ g, ‖φ g‖ ≤ C) → (∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g) →
  Continuous (Wφ ψ m φ) ∧ ∀ u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ∀ g, Wφ ψ m φ (u * g) = (ψ.χ (UnitaryLift.whittakerArgument u))⁻¹ * Wφ ψ m φ g

def StPos : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (β : ArchimedeanUnitarySubgroup E n → NNReal), IsArchimedeanBruhatFunction β →
  ∀ f : UnitaryLift.AdelicOddUnitary E n → ℂ, Continuous f → (∀ u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), u ∈ ArchimedeanUnitarySubgroup E n → ∀ y ∈ ArchimedeanUnitarySubgroup E n, ‖f (u * y)‖ = ‖f y‖) →
  (∃ y ∈ ArchimedeanUnitarySubgroup E n, f y ≠ 0) → ∫⁻ y : ArchimedeanUnitarySubgroup E n, β y * ‖f y.1‖ₑ ∂haarAny _ ≠ 0

def StConv : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ψ : UnramifiedTraceCharacter E), Base → Unr E → 1 ≤ n →
  PlaceDecomposition ψ n → ∀ (μ : Measure (UnitaryLift.AdelicOddUnitary E n)), μ.IsHaarMeasure → ∀ DN : Set (UnitaryLift.AdelicOddUnitary E n), IsSubgroupFundamentalDomain (ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E)) DN μ →
  MeasurableSet DN → ∀ Rp : Set (GG n E), IsUnipotentCosetTransversal Rp → ∀ w α : UnitaryLift.AdelicOddUnitary E n → ℂ, Continuous w →
  (∀ δ ∈ ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E), ∀ g, w (δ * g) = w g) → ∫⁻ g in DN, ‖w g‖ₑ ∂μ ≠ ⊤ → Continuous α →
  HasCompactSupport α → LocalHarmonicAnalysis.CuspFormDecay.cv μ α w = w →
  let A := fun g => ∑' γ : Rp, w (rationalPointsToAdelic₂ γ.1 * g)
  (∀ g, Summable fun γ : Rp => w (rationalPointsToAdelic₂ γ.1 * g)) ∧ Continuous A ∧ (∀ γ ∈ ΓG E n, ∀ g, A (γ * g) = A g) ∧
  LocalHarmonicAnalysis.CuspFormDecay.cv μ α A = A ∧ (∀ K2, IsCompact K2 → ∃ B r : ℝ, 0 ≤ B ∧ LocBd μ K2 B r A) ∧
  ∀ (v : V E) (m0 : LocalOddUnitary n v → ℂ), Continuous m0 → HasCompactSupport m0 →
    (∀ g, ∫ x, m0 x * w (g * Pl.localGroupEmbeddingHom v x) ∂haarAny _ = w g) → ∀ g, ∫ x, m0 x * A (g * Pl.localGroupEmbeddingHom v x) ∂haarAny _ = A g
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker

theorem stAvg : StAvg := by
  intro H _ _ _ _ _ _ μ _ _ Γ N _ ν _ _ _ _ F hF hF1 DN hDN hDNm w φ χ hw hφ C hC hχ hχ1 hwχ hχΓ hφΓ hwi
  exact UnfoldingAverage.avg hF hF1 hDN hDNm hw hφ hC hχ hχ1 hwχ hχΓ hφΓ hwi

theorem stBdd : StBdd := by
  intro E _ _ _ n ψ base hU hn hpl μ hμ A α hA hc hα hcv hloc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e1, e2, -⟩ := hpl
  rw [e1, e2] at hc
  obtain ⟨Ω, c, hΩ, hS⟩ := base.2.1 E _ _ (unitaryDatumG E n) hU
  obtain ⟨K2, hK2, h1⟩ := ((base.2.2.2.2.2 E _ _ (unitaryDatumG E n) hU) μ hμ).1 α hα
  obtain ⟨B, r, hB, hL⟩ := hloc K2 hK2
  obtain ⟨C, hC⟩ := h1 Ω c r 0 hΩ
  refine ⟨C * B, fun g => ?_⟩
  obtain ⟨γ, hγ, t, ht⟩ := hS g
  have h := hC A B hB hA hL hc (γ * g) t ht
  rw [hcv, hA.2 γ hγ g] at h
  simpa using h
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift
section gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {N K L : Subgroup G}
theorem pt_bd (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) (hN : IsClosed (N : Set G))
    (hL : IsOpen (L : Set G)) (g : G) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ f : G → ℂ, (∀ l ∈ L, ∀ x, f (x * l) = f x) →
      (∀ x ∈ N, ∀ y, ‖f (x * y)‖ = ‖f y‖) → ‖f g‖ₑ ≤ c * doubleCosetNormIntegral N K f := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  obtain ⟨x, hx, k0, hk0, e⟩ := exists_eq_mul_doubleCoset_out_mul (N := N) (K := K) g
  generalize DoubleCoset.mk N K g = d at e
  set ρ := normalizedHaar K Set.univ
  set k0' : K := ⟨k0, hk0⟩
  set A : Set K := (fun k => k0'⁻¹ * k) ⁻¹' {k : K | k.1 ∈ L}
  have hLo : IsOpen {k : K | k.1 ∈ L} := hL.preimage continuous_subtype_val
  have hA : ρ A = ρ {k : K | k.1 ∈ L} := measure_preimage_mul ρ k0'⁻¹ _
  have hpos : ρ {k : K | k.1 ∈ L} ≠ 0 := (hLo.measure_pos ρ ⟨1, L.one_mem⟩).ne'
  have hfin : ρ {k : K | k.1 ∈ L} ≠ ⊤ := measure_ne_top _ _
  have hAm : MeasurableSet A := (hLo.preimage (continuous_const_mul _)).measurableSet
  refine ⟨doubleCosetVolume N K d.out * (ρ {k : K | k.1 ∈ L})⁻¹,
    ENNReal.mul_ne_top (doubleCosetVolume_ne_top hN ho hc _) (ENNReal.inv_ne_top.2 hpos), fun f hfL hfN => ?_⟩
  have e1 : ‖f g‖ₑ = ‖f (d.out * k0)‖ₑ := by
    rw [e, mul_assoc, ← enorm_norm, hfN x hx, enorm_norm]
  have e2 : ∫⁻ k in A, ‖f (d.out * k.1)‖ₑ ∂ρ = ‖f (d.out * k0)‖ₑ * ρ {k : K | k.1 ∈ L} := by
    rw [← hA, ← setLIntegral_const]
    refine setLIntegral_congr_fun hAm fun k hk => ?_
    have : k.1 = k0 * (k0'⁻¹ * k).1 := by simp [k0']
    rw [this, ← mul_assoc, hfL _ hk]
  have e3 : (doubleCosetVolume N K d.out)⁻¹ * ∫⁻ k : K, ‖f (d.out * k.1)‖ₑ ∂ρ ≤ doubleCosetNormIntegral N K f :=
    ENNReal.le_tsum (f := fun d : DoubleCoset.Quotient (N : Set G) K =>
      (doubleCosetVolume N K d.out)⁻¹ * ∫⁻ k : K, ‖f (d.out * k.1)‖ₑ ∂normalizedHaar K Set.univ) d
  have e4 : ‖f (d.out * k0)‖ₑ * ρ {k : K | k.1 ∈ L} ≤ doubleCosetVolume N K d.out * doubleCosetNormIntegral N K f := by
    rw [← e2]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    have h0 := doubleCosetVolume_ne_zero hN ho hc d.out
    have h1 := doubleCosetVolume_ne_top hN ho hc d.out
    calc _ = doubleCosetVolume N K d.out * ((doubleCosetVolume N K d.out)⁻¹ * ∫⁻ k : K, ‖f (d.out * k.1)‖ₑ ∂ρ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]
      _ ≤ _ := by gcongr
  rw [e1]
  calc ‖f (d.out * k0)‖ₑ = ‖f (d.out * k0)‖ₑ * ρ {k : K | k.1 ∈ L} * (ρ {k : K | k.1 ∈ L})⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hpos hfin, mul_one]
    _ ≤ doubleCosetVolume N K d.out * doubleCosetNormIntegral N K f * (ρ {k : K | k.1 ∈ L})⁻¹ := by gcongr
    _ = _ := by ring
end gen
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open Function (mulSupport)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {wv : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ}

def CommonLevelSubgroup (wv : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ) (v : V E) : Subgroup (LocalOddUnitary n v) where
  carrier := {k | ∀ τ, rt k (wv τ v) = wv τ v}
  mul_mem' {a b} ha hb τ := funext fun g => by
    show wv τ v (g * (a * b)) = wv τ v g
    rw [← mul_assoc]; exact (congrFun (hb τ) (g * a)).trans (congrFun (ha τ) g)
  one_mem' τ := funext fun g => by show wv τ v (g * 1) = _; rw [mul_one]
  inv_mem' {a} ha τ := funext fun g => by
    show wv τ v (g * a⁻¹) = wv τ v g
    have := congrFun (ha τ) (g * a⁻¹)
    simp only [rt, inv_mul_cancel_right] at this
    exact this.symm
theorem wv_mul_of_mem_Lv {v : V E} {k : LocalOddUnitary n v} (hk : k ∈ CommonLevelSubgroup wv v) (τ : ℝ) (g : LocalOddUnitary n v) : wv τ v (g * k) = wv τ v g :=
  congrFun (hk τ) g
theorem isOpen_Lv (hw : IsLocalFunctionFamily ψ wv) (v : V E) : IsOpen (CommonLevelSubgroup wv v : Set (LocalOddUnitary n v)) := hw.lev v
theorem continuous_wv_of_Fw (hw : IsLocalFunctionFamily ψ wv) (τ : ℝ) (v : V E) : Continuous (wv τ v) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  filter_upwards [((isOpen_Lv hw v).preimage (continuous_const_mul x⁻¹)).mem_nhds
    (show x⁻¹ * x ∈ (CommonLevelSubgroup wv v : Set (LocalOddUnitary n v)) by rw [inv_mul_cancel]; exact (CommonLevelSubgroup wv v).one_mem)] with y hy
  rw [← mul_inv_cancel_left x y]; exact wv_mul_of_mem_Lv hy τ x
theorem sph_one {v : V E} {W : LocalOddUnitary n v → ℂ} (h : IsNormalizedSphericalOddUnitary W) {k : LocalOddUnitary n v} (hk : k ∈ OddUnitaryIntegralPoints n v) : W k = 1 := by
  have := congrFun (h.2 k hk) 1
  simp only [rt, one_mul] at this
  rw [this, h.1]
theorem norm_localAddChar {v : V E} (χ : Psi v) (x : SemilocalCompletion v) : ‖semilocalAddChar₂ χ x‖ = 1 := by
  rw [semilocalAddChar₂, norm_prod]; exact Finset.prod_eq_one fun w _ => Circle.norm_coe _
theorem pV_mem_NG_of_mem_NG {u : UnitaryLift.AdelicOddUnitary E n} (h : u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (v : V E) : pV v u ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) :=
  UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.mem_NG_iff_rad.2 fun a b hab => by
    have := UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.mem_NG_iff_rad.1 h a b hab
    show prA v (UnitaryLift.mat u a b) = _
    rw [this, UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.one_ap]
theorem exists_T0 (hw : IsLocalFunctionFamily ψ wv) : ∃ T0 : Finset (V E), ∀ v ∉ T0, ∀ τ, IsNormalizedSphericalOddUnitary (wv τ v) := by
  obtain h := Filter.eventually_cofinite.1 hw.sph
  exact ⟨h.toFinset, fun v hv => by_contra fun c => hv ((Set.Finite.mem_toFinset _).2 c)⟩
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open Function (mulSupport)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def finiteAdelicPart (g : UnitaryLift.AdelicOddUnitary E n) : FiniteAdelicSubgroup E n := ⟨(Pl.iP g)⁻¹ * g, Pl.fP_mem g⟩
theorem pV_finP_eq (g : UnitaryLift.AdelicOddUnitary E n) (v : V E) : pV v (finiteAdelicPart g).1 = pV v g := by
  simp only [finiteAdelicPart, map_mul, map_inv, Pl.iP, Pl.localProjection_infiniteEmbedding, inv_one, one_mul]

theorem stFp : StFp := by
  intro E _ _ _ n ψ wv hPl hw
  classical
  obtain ⟨R, hR, hK⟩ := hPl.2.2.2.2.2.1
  obtain ⟨T0, hT0⟩ := exists_T0 hw
  have h1 : ∀ τ, ∀ v ∉ T0, ∀ k ∈ R.Kc v 0, wv τ v k = 1 := fun τ v hv k hk =>
    sph_one (hT0 v hv τ) (hK v ▸ hk)
  have ev : ∀ g v, R.ev v (finiteAdelicPart g) = pV v g := fun g v => (hR v _).trans (pV_finP_eq g v)
  set S : UnitaryLift.AdelicOddUnitary E n → Finset (V E) := fun g => T0 ∪ UnitaryWhittaker.UnitaryEulerProduct.bad R (finiteAdelicPart g) with hSd
  have hoff : ∀ g, ∀ v ∉ S g, pV v g ∈ OddUnitaryIntegralPoints n v := fun g v hv => by
    rw [← ev, ← hK v]
    exact UnitaryWhittaker.UnitaryEulerProduct.mem_boxOutside_of_bad_subset R (finiteAdelicPart g) (S g) Finset.subset_union_right v hv
  have hS : ∀ τ g, fp wv τ g = ∏ v ∈ S g, wv τ v (pV v g) := fun τ g => by
    have := UnitaryWhittaker.UnitaryEulerProduct.fp_eq_prod R (fun v => wv τ v) (S := S g)
      (fun v hv k hk => h1 τ v (fun m => hv (Finset.mem_union_left _ m)) k hk)
      (UnitaryWhittaker.UnitaryEulerProduct.mem_boxOutside_of_bad_subset R (finiteAdelicPart g) (S g) Finset.subset_union_right)
    show ∏ᶠ v, wv τ v (pV v g) = _
    simpa only [ev] using this
  have hsupp : ∀ τ g, mulSupport (fun v => wv τ v (pV v g)) ⊆ S g := fun τ g v hv => by
    by_contra c
    exact hv (sph_one (hT0 v (fun m => c (Finset.mem_union_left _ m)) τ) (hoff g v c))
  have hm : ∀ v, ∃ k : ℕ, ∀ x ∈ R.Kc v k, x ∈ CommonLevelSubgroup wv v := fun v =>
    R.CompactOpenSubgroupBasis v _ ((isOpen_Lv hw v).mem_nhds (CommonLevelSubgroup wv v).one_mem)
  choose mk hmk using hm
  set m : V E → ℕ := fun v => if v ∈ T0 then mk v else 0 with hmd
  let J : Subgroup (FiniteAdelicSubgroup E n) :=
    { carrier := {h | ∀ v, R.ev v h ∈ R.Kc v (m v)}
      mul_mem' := fun ha hb v => by rw [map_mul]; exact mul_mem (ha v) (hb v)
      one_mem' := fun v => by rw [map_one]; exact one_mem _
      inv_mem' := fun ha v => by rw [map_inv]; exact inv_mem (ha v) }
  have hJo : IsOpen (J : Set (FiniteAdelicSubgroup E n)) := R.box_open m (Filter.eventually_cofinite.2
    (T0.finite_toSet.subset fun v hv => by by_contra c; exact hv (if_neg c)))
  have hJ : ∀ τ g, ∀ j ∈ J, fp wv τ (g * j.1) = fp wv τ g := fun τ g j hj => finprod_congr fun v => by
    rw [map_mul, ← hR]
    by_cases hv : v ∈ T0
    · have hj' : R.ev v j ∈ R.Kc v (mk v) := by simpa [hmd, hv] using hj v
      exact wv_mul_of_mem_Lv (hmk v _ hj') τ _
    · have hj' : R.ev v j ∈ R.Kc v 0 := by simpa [hmd, hv] using hj v
      exact congrFun ((hT0 v hv τ).2 _ (hK v ▸ hj')) _
  have hGi : ∀ τ g, ∀ y ∈ ArchimedeanUnitarySubgroup E n, fp wv τ (g * y) = fp wv τ g := fun τ g y hy =>
    finprod_congr fun v => by rw [map_mul, Pl.mem_archimedeanSubgroup_iff₂.1 hy v, mul_one]
  set W : Set (UnitaryLift.AdelicOddUnitary E n) := Pl.eProd '' (univ ×ˢ (J : Set (FiniteAdelicSubgroup E n))) with hWd
  have hWo : IsOpen W := Pl.eProd.toHomeomorph.isOpenMap _ (isOpen_univ.prod hJo)
  have hW1 : (1 : UnitaryLift.AdelicOddUnitary E n) ∈ W := ⟨(1, 1), ⟨trivial, J.one_mem⟩, map_one _⟩
  have hWc : ∀ τ g, ∀ z ∈ W, fp wv τ (g * z) = fp wv τ g := by
    rintro τ g _ ⟨⟨y, j⟩, ⟨-, hj⟩, rfl⟩
    rw [Pl.eProd_apply, ← mul_assoc, hJ τ _ j hj, hGi τ g y.1 y.2]
  have hloc : ∀ g, {g' | g⁻¹ * g' ∈ W} ∈ 𝓝 g := fun g =>
    (hWo.preimage (continuous_const_mul _)).mem_nhds (show g⁻¹ * g ∈ W by rw [inv_mul_cancel]; exact hW1)
  have hlc : ∀ τ g g', g⁻¹ * g' ∈ W → fp wv τ g' = fp wv τ g := fun τ g g' h => by
    rw [← mul_inv_cancel_left g g']; exact hWc τ g _ h
  obtain ⟨B, -, -, hB⟩ := hw.bd
  have hpt : ∀ g, ∃ C, ∀ τ, ‖fp wv τ g‖ ≤ C := fun g => by
    have hc : ∀ v, ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ f : LocalOddUnitary n v → ℂ, (∀ l ∈ CommonLevelSubgroup wv v, ∀ x, f (x * l) = f x) →
        (∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ y, ‖f (x * y)‖ = ‖f y‖) → ‖f (pV v g)‖ₑ ≤ c * doubleCosetNormIntegral (OddUnitaryBorelRadical n (SemilocalCompletion v)) (OddUnitaryIntegralPoints n v) f :=
      fun v => pt_bd isCompact_oddIntegralSubgroup isOpen_oddIntegralSubgroup (isClosed_unitaryUnipotentRadical _) (isOpen_Lv hw v) (pV v g)
    choose c hcT hcb using hc
    refine ⟨∏ v ∈ S g, (c v * ENNReal.ofReal (B v)).toReal, fun τ => ?_⟩
    rw [hS, norm_prod]
    refine Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v _ => ?_
    have e := hcb v (wv τ v) (fun l hl x => wv_mul_of_mem_Lv hl τ x) fun x hx y => by
      rw [hw.eqv τ v x hx y, norm_mul, norm_localAddChar, one_mul]
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hcT v) ENNReal.ofReal_ne_top)
      (e.trans (by gcongr; exact hB τ v))
  have hpsi : ∀ u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), mulSupport (fun v => semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument (pV v u))) ⊆ S u :=
    fun u hu v hv => by
      by_contra c
      have hv' : v ∉ T0 := fun m => c (Finset.mem_union_left _ m)
      have := hw.eqv 0 v _ (pV_mem_NG_of_mem_NG hu v) 1
      rw [mul_one, sph_one (hT0 v hv' 0) (hoff u v c), (hT0 v hv' 0).1, mul_one] at this
      exact hv this.symm
  refine ⟨hpt, ?_, ⟨J, hJo, hJ⟩, hGi, fun τ g => (S g).finite_toSet.subset (hsupp τ g),
    fun τ v => continuous_wv_of_Fw hw τ v, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun p0 => ?_
    have e : (fun p : ℝ × UnitaryLift.AdelicOddUnitary E n => fp wv p.1 p.2) =ᶠ[𝓝 p0]
        fun p => ∏ v ∈ S p0.2, wv p.1 v (pV v p0.2) := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hloc p0.2)] with p hp
      rw [hlc p.1 p0.2 p.2 hp, hS]
    refine ContinuousAt.congr ?_ e.symm
    exact (continuous_finsetProd _ fun v _ => (hw.cont v _).comp continuous_fst).continuousAt
  · intro K hK
    choose C hC using hpt
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun g : UnitaryLift.AdelicOddUnitary E n => {g' | g⁻¹ * g' ∈ W})
      (fun g => hWo.preimage (continuous_const_mul _))
      (fun g _ => mem_iUnion.2 ⟨g, show g⁻¹ * g ∈ W by rw [inv_mul_cancel]; exact hW1⟩)
    refine ⟨∑ g ∈ t, max (C g) 0, fun τ g hg => ?_⟩
    obtain ⟨g0, hg0, hmem⟩ := mem_iUnion₂.1 (ht hg)
    rw [hlc τ g0 g hmem]
    exact (hC g0 τ).trans ((le_max_left _ _).trans (Finset.single_le_sum (f := fun g => max (C g) 0)
      (fun i _ => le_max_right _ _) hg0))
  · intro τ u hu g
    rw [fp, fp, ← finprod_mul_distrib ((S u).finite_toSet.subset (hpsi u hu))
      ((S g).finite_toSet.subset (hsupp τ g))]
    exact finprod_congr fun v => by rw [map_mul, hw.eqv τ v _ (pV_mem_NG_of_mem_NG hu v)]
  · exact fun u hu => (S u).finite_toSet.subset (hpsi u hu)
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.CosetIntegralVanishing
open SymplecticTransfer UnitaryLift UnitaryWhittaker UnitaryWhittaker.Pl
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

instance countG : Countable (ΓG E n) := by
  have : Countable (GL (OddUnitaryIndex n) E) := AutomorphicRepresentationsGL.glCount
  have : Countable (GG n E) := inferInstance
  exact (Set.countable_range (rationalPointsToAdelic₂ (E := E) (n := n))).to_subtype

theorem haarAny_isHaar (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] : (haarAny H).IsHaarMeasure :=
  Classical.epsilon_spec (p := fun μ : Measure H => μ.IsHaarMeasure) ⟨Measure.haar, inferInstance⟩

theorem localGroupEmbeddingHom_mem_radical (v : V E) (j : ℕ) {a : LocalOddUnitary n v} (ha : a ∈ UnitaryLift.UQ n j (SemilocalCompletion v)) : localGroupEmbeddingHom v a ∈ UnitaryLift.UQ n j (AdeleRingProduct E) := by
  refine UnitaryWhittaker.mem_unipotentRadical_iff.2 fun p q h => ?_
  have hM : UnitaryLift.mat a p q = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) p q :=
    (Subgroup.mem_subgroupOf.trans mem_unipotentRadicalGL).1 ha p q h
  rw [mat_jVh]
  refine adele_ext_components₂ (fun w => ?_) fun v' => ?_
  · exact (congrFun (congrFun (localMatrixEmbedding_map_complexEval v (UnitaryLift.mat a) w) p) q).trans
      (congrFun (congrFun (map_one' (eC w)).symm p) q)
  · by_cases e : v' = v
    · subst e
      exact (congrFun (congrFun (jMv_self v' (UnitaryLift.mat a)) p) q).trans
        (hM.trans (congrFun (congrFun (map_one' (prA v')).symm p) q))
    · exact (congrFun (congrFun (jMv_ne e (UnitaryLift.mat a)) p) q).trans
        (congrFun (congrFun (map_one' (prA v')).symm p) q)

theorem isClosed_local_radical (v : V E) (j : ℕ) : IsClosed (UnitaryLift.UQ n j (SemilocalCompletion v) : Set (LocalOddUnitary n v)) :=
  (isClosed_unipotentRadicalGL _).preimage continuous_subtype_val

theorem comm_jVh {v : V E} {g : UnitaryLift.AdelicOddUnitary E n} (h : pV v g = 1) (x : LocalOddUnitary n v) : g * localGroupEmbeddingHom v x = localGroupEmbeddingHom v x * g := by
  refine adelicGroup_ext_components (fun w => ?_) fun v' => ?_
  · simp [pC_localGroupEmbeddingHom]
  · by_cases e : v' = v
    · subst e; simp [h]
    · simp [pV_localGroupEmbeddingHom_of_ne e]
end UnitaryConverseTheorem.CosetIntegralVanishing
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker UnitaryWhittaker.Pl UnitaryConverseTheorem.CosetIntegralVanishing
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem stCuspM : StCuspM := by
  intro E _ _ _ n hn hU v m0 hl hs hm0 A hA hΓ hR U hUN ρ Es q g
  obtain ⟨j, j1, j2, rfl⟩ := hUN
  have hμ := haarAny_isHaar (LocalOddUnitary n v)
  have hjc : Continuous (localGroupEmbeddingHom (E := E) (n := n) v) := jVh_cont v
  have hm0c : Continuous m0 := hl.continuous
  have hαi : Integrable m0 (haarAny (LocalOddUnitary n v)) := hm0c.integrable_of_hasCompactSupport hs
  obtain ⟨K, hK, hEK⟩ := q.2.2.2
  have key := WhittakerL2Bounds.fubini_integral_conv_mul_swap (ν := haarAny (LocalOddUnitary n v)) (j := localGroupEmbeddingHom v) (α := m0) (φ := A) hjc.measurable hαi hA
    (E2.lb hjc hs hA) q.2.2.1 hK hEK q.2.1.nullMeasurableSet (c := fun _ => 1) measurable_const (by simp) g
  have hconv : WhittakerL2Bounds.conv (haarAny (LocalOddUnitary n v)) (localGroupEmbeddingHom v) m0 A = A := funext hR
  rw [hconv] at key
  simp only [mul_one] at key
  rw [key]
  obtain ⟨y, g', hg', hgy⟩ : ∃ (y : LocalOddUnitary n v) (g' : UnitaryLift.AdelicOddUnitary E n), pV v g' = 1 ∧ g' * localGroupEmbeddingHom v y = g :=
    ⟨pV v g, g * (localGroupEmbeddingHom v (pV v g))⁻¹, by simp [pV_localGroupEmbeddingHom], by simp⟩
  let c : LocalOddUnitary n v → ℂ := fun z => ∫ u in Es, A (u.1 * (g' * localGroupEmbeddingHom v z)) ∂ρ
  have cc : Continuous c := ConstantTermBlocks.SymplecticTransfer.IsQ.cont q (f := fun x u => A (u.1 * (g' * localGroupEmbeddingHom v x))) (by fun_prop)
  have e1 : ∀ x, ∫ u in Es, A (u.1 * (g * localGroupEmbeddingHom v x)) ∂ρ = c (y * x) := fun x => by
    simp only [c, map_mul, ← mul_assoc g', hgy]
  simp only [e1]
  have e2 : ∫ x, m0 x * c (y * x) ∂haarAny (LocalOddUnitary n v) = ∫ x, m0 (y⁻¹ * x) * c x ∂haarAny (LocalOddUnitary n v) := by
    rw [← integral_mul_left_eq_self (fun x => m0 (y⁻¹ * x) * c x) y]
    simp
  rw [e2]
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup (isClosed_local_radical (n := n) v j)
  refine coset_zero (haarAny (LocalOddUnitary n v)) (isClosed_local_radical v j) (Measure.haar : Measure (UnitaryLift.UQ n j (SemilocalCompletion v)))
    ((hm0c.comp (continuous_const_mul _)).mul cc)
    ((hs.comp_homeomorph (Homeomorph.mulLeft y⁻¹)).mul_right) fun x => ?_
  have ci : ∀ a : UnitaryLift.UQ n j (SemilocalCompletion v), c (a.1 * x) = c x := fun a => by
    have e : ∀ u : UnitaryLift.UQ n j (AdeleRingProduct E), u.1 * (g' * localGroupEmbeddingHom v (a.1 * x)) = u.1 * localGroupEmbeddingHom v a.1 * (g' * localGroupEmbeddingHom v x) := fun u => by
      rw [map_mul, ← mul_assoc g', comm_jVh hg' a.1]
      simp only [mul_assoc]
    simp only [c, e]
    exact q.integral_mul_right (f := fun u => A (u.1 * (g' * localGroupEmbeddingHom v x)))
      (fun γ h u => by simp only [Subgroup.coe_mul, mul_assoc, hΓ _ h]) ⟨localGroupEmbeddingHom v a.1, localGroupEmbeddingHom_mem_radical v j a.2⟩
  simp only [ci, integral_mul_const, ← mul_assoc y⁻¹]
  rw [hm0 j j1 j2 _ inferInstance y⁻¹ x, zero_mul]
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
