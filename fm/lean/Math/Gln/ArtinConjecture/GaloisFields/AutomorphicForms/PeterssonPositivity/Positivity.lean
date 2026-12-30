import Gln.ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.PeterssonPositivity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonPositivity.ArchimedeanWhittakerLinear
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate ENNReal Pointwise
noncomputable section

namespace ArtinGaloisProofs.MeanTestArchimedean
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

def AbsDetRationalProductFormula : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (γ x : RamanujanSelberg.G k N), γ ∈ RationalGeneralLinear k N → ab (γ * x) = ab x

def AbOpen : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ), IsOpen {x : RamanujanSelberg.G k N | 1 < ab x ∧ ab x < 2}

def CenMove : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), IsVectorOfMember τ φ → ∀ x, φ x ≠ 0 →
    ∃ y, φ y ≠ 0 ∧ 1 < ab y ∧ ab y < 2

end ArtinGaloisProofs.MeanTestArchimedean

namespace ArtinGaloisProofs.MeanTestArchimedean
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz
variable {k : Fld} [NumberField k] [IsCMField k]

instance borelG' {r : ℕ} : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩

instance cntQ' {r : ℕ} : Countable (RationalGeneralLinear k r) := by
  have : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
  have : Countable (Matrix (Fin r) (Fin r) k) := inferInstanceAs (Countable (Fin r → Fin r → k))
  have : Countable (GL (Fin r) k) := Units.val_injective.countable
  exact (Set.countable_range _).to_subtype

instance measurableConstSMul_rationalGL {r : ℕ} : MeasurableConstSMul (RationalGeneralLinear k r) (RamanujanSelberg.G k r) := ⟨fun c => measurable_const_mul (c : RamanujanSelberg.G k r)⟩

theorem rational_left_invariant_of_mem_automorphicSpace {N : ℕ} (f : RamanujanSelberg.G k N → ℂ) {ψ : RamanujanSelberg.G k N → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan f) :
    ∀ γ ∈ RationalGeneralLinear k N, ∀ x, ψ (γ * x) = ψ x := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    rintro γ ⟨c, rfl⟩ y
    exact hx.2.1.inv c y
  | zero => intro γ _ x; rfl
  | add x y _ _ h1 h2 => intro γ hγ z; simp only [Pi.add_apply, h1 γ hγ z, h2 γ hγ z]
  | smul a x _ h1 => intro γ hγ z; simp only [Pi.smul_apply, h1 γ hγ z]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem peterssonNormDefiniteOfFinVolume_of (hA : AbsDetRationalProductFormula) (hO : AbOpen) (hC : CenMove) : ArtinGalois.AutomorphicHeckeAnalysis.PeterssonFiniteVolume.PeterssonNormDefiniteOfFinVolume := by
  intro hV _ hH k _ _ k' L K _ _ hS T gc hB g n O hn Tw hN i τ φ hφ hp
  by_contra hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  obtain ⟨y, hy, hy1, hy2⟩ := hC hH k k' L K hS T gc hB g n O hn Tw hN i τ φ hφ x hx
  obtain ⟨f, hf, hφf⟩ := hφ
  obtain ⟨hc, hb⟩ := continuous_and_bounded_of_mem_automorphicSpace f hφf
  have hinv := rational_left_invariant_of_mem_automorphicSpace f hφf
  set Z := g.Z (2 * n + 1) with hZ
  have := Z.h
  have hfin : Z.μ (Z.D ∩ determinantSlab₂) < ⊤ := hV hH k g (2 * n + 1)
  have hzero : Z.μ ({x | φ x ≠ 0} ∩ (Z.D ∩ determinantSlab₂)) = 0 := by
    obtain ⟨C, hC'⟩ := hb
    have hint : Integrable (fun x => Complex.normSq (φ x)) (Z.μ.restrict (Z.D ∩ determinantSlab₂)) := by
      refine Measure.integrableOn_of_bounded (M := C ^ 2) hfin.ne
        ((Complex.continuous_normSq.comp hc).aestronglyMeasurable) ?_
      refine Filter.Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC' z) 2
    have h0 : ∫ x in Z.D ∩ determinantSlab₂, Complex.normSq (φ x) ∂Z.μ = 0 := by
      have e : peterssonProduct g φ φ = ((∫ x in Z.D ∩ determinantSlab₂, Complex.normSq (φ x) ∂Z.μ : ℝ) : ℂ) := by
        unfold peterssonProduct
        rw [← integral_complex_ofReal]
        congr 1
        funext z
        exact Complex.mul_conj (φ z)
      rw [e] at hp
      exact_mod_cast hp
    have hae := (integral_eq_zero_iff_of_nonneg (fun z => Complex.normSq_nonneg (φ z)) hint).1 h0
    have hm : MeasurableSet {x | φ x ≠ 0} := (isOpen_ne_fun hc continuous_const).measurableSet
    rw [← Measure.restrict_apply hm]
    refine measure_mono_null ?_ hae
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    exact fun h => hz (Complex.normSq_eq_zero.1 h)
  set U : Set (RamanujanSelberg.G k (2 * n + 1)) := {x | φ x ≠ 0} ∩ {x | 1 < ab x ∧ ab x < 2} with hU
  have hUo : IsOpen U := (isOpen_ne_fun hc continuous_const).inter (hO k (2 * n + 1))
  have hUp : 0 < Z.μ U := hUo.measure_pos Z.μ ⟨y, hy, hy1, hy2⟩
  have hsi : SMulInvariantMeasure (RationalGeneralLinear k (2 * n + 1)) (RamanujanSelberg.G k (2 * n + 1)) Z.μ :=
    ⟨fun c s hs => measure_preimage_mul Z.μ (c : RamanujanSelberg.G k (2 * n + 1)) s⟩
  have ht := Z.fd.measure_eq_tsum U
  obtain ⟨γ, hγ⟩ : ∃ γ : RationalGeneralLinear k (2 * n + 1), 0 < Z.μ (γ • U ∩ Z.D) := by
    by_contra hcon
    push Not at hcon
    have : Z.μ U = 0 := by
      rw [ht]
      exact ENNReal.tsum_eq_zero.2 fun γ => le_antisymm (hcon γ) (by simp)
    exact absurd this hUp.ne'
  refine absurd (measure_mono_null ?_ hzero) hγ.ne'
  rintro z ⟨⟨u, ⟨hu1, hu2, hu3⟩, rfl⟩, hzD⟩
  have e1 : γ • u = γ.1 * u := Subgroup.smul_def γ u
  change γ • u ∈ Z.D at hzD
  change γ • u ∈ _
  rw [e1] at hzD ⊢
  refine ⟨?_, hzD, ?_⟩
  · simp only [Set.mem_setOf_eq]
    rw [hinv γ.1 γ.2 u]; exact hu1
  · show 1 ≤ ab (γ.1 * u) ∧ ab (γ.1 * u) ≤ 2
    rw [hA k _ γ.1 u γ.2]
    exact ⟨hu2.le, hu3.le⟩

end ArtinGaloisProofs.MeanTestArchimedean
