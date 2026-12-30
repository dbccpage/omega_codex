import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Unfolding.InverseTransposeChange

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InverseTransposeChangeOfVariables
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem integrableOn_slab_inverse_transpose (hr : St_right) (hlm : Measurable (lnd : G k m → ℝ)) (hlt : ∀ g : G k m, lnd (transposeInverse₃ g) = -lnd g)
    (hlq : ∀ γ (g : G k m), lnd (rat γ * g) = lnd g) (F : G k m → ℂ) (hF : Measurable F) (hq : IsInvariantRationalUnipotentFromRow m F)
    (hon : ∀ a b : ℝ, IntegrableOn F {g | lnd g ∈ Set.Icc a b} (qm k m m)) (a b : ℝ) :
    IntegrableOn (fun g => F (transposeInverse₃ g)) {g | lnd g ∈ Set.Icc a b} (qm k m m) := by
  have hs : ∀ a b : ℝ, MeasurableSet {g : G k m | lnd g ∈ Set.Icc a b} := fun a b => hlm measurableSet_Icc
  rw [← integrable_indicator_iff (hs a b)]
  have hpre : transposeInverse₃ ⁻¹' {g : G k m | lnd g ∈ Set.Icc (-b) (-a)} = {g | lnd g ∈ Set.Icc a b} := by
    ext g
    show -b ≤ lnd (transposeInverse₃ g) ∧ lnd (transposeInverse₃ g) ≤ -a ↔ a ≤ lnd g ∧ lnd g ≤ b
    rw [hlt g]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have e : Set.indicator {g | lnd g ∈ Set.Icc a b} (fun g => F (transposeInverse₃ g)) =
      fun g => Set.indicator {g : G k m | lnd g ∈ Set.Icc (-b) (-a)} F (transposeInverse₃ g) := by
    funext g; rw [← hpre]; exact Set.indicator_comp_right transposeInverse₃
  have hHq : IsInvariantRationalUnipotentFromRow m (Set.indicator {g : G k m | lnd g ∈ Set.Icc (-b) (-a)} F) := fun γ g hγ => by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hlq γ g, hq γ g hγ]
  rw [e, (integral_comp_tinv hr _ (hF.indicator (hs _ _)) hHq).1, integrable_indicator_iff (hs _ _)]
  exact hon _ _

theorem pair (hr : St_right) (hzt : GaugeDominatedZetaHalfPlane) (hmel : MellinInversionIdentity) (hlc : Continuous (lnd : G k m → ℝ))
    (hlt : ∀ g : G k m, lnd (transposeInverse₃ g) = -lnd g) (hlq : ∀ γ (g : G k m), lnd (rat γ * g) = lnd g)
    (A B : G k m → ℂ) (hA : IsGaugeDominated A) (hB : IsGaugeDominated B) (hA1 : IsUnipotentEquivariant₃ 1 A) (hB1 : IsUnipotentEquivariant₃ (-1) B)
    (hcB : Continuous (sumOverUnipotentCosets B)) (hqB : IsInvariantRationalUnipotentFromRow m (sumOverUnipotentCosets B))
    (φ : G k m → ℂ) (hφ : IsCuspForm φ) (E : ℂ → ℂ) (σ : ℝ) (hFO : IsEntireFiniteOrderInStrips E)
    (hE : ∀ s : ℂ, σ < s.re → zt (-1) A φ s = E s ∧ zt 1 B (φ ∘ transposeInverse₃) s = E (-s)) (a b : ℝ) :
    ∫ g in {g | lnd g ∈ Set.Icc a b}, UnfoldedSumDifference A B g * φ g ∂qm k m m = 0 := by
  obtain ⟨σA, hσA⟩ := hzt k m 1 A hA hA1
  obtain ⟨σB, hσB⟩ := hzt k m (-1) B hB hB1
  obtain ⟨C, hC⟩ := hφ.bdd
  have hct : Continuous (fun g : G k m => φ (transposeInverse₃ g)) := hφ.cont.comp GeneralLinearForms.Proofs₂.AdelicGLUnimodular.continuous_invTranspose₅
  have hqφ0 : IsInvariantRationalUnipotentFromRow m φ := fun γ g _ => hφ.inv γ g
  let φB : AdelicBoundedContinuous k m := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.cont C hC
  let ψB : AdelicBoundedContinuous k m := BoundedContinuousFunction.ofNormedAddCommGroup (fun g => φ (transposeInverse₃ g)) hct C (fun g => hC _)
  have hqφ : IsInvariantRationalUnipotentFromRow m (φB : G k m → ℂ) := hqφ0
  have hqψ : IsInvariantRationalUnipotentFromRow m (ψB : G k m → ℂ) := fun γ g _ => comp_tinv_rat_mul_of_invQ φ hqφ0 γ g
  have hlm : Measurable (lnd : G k m → ℝ) := hlc.measurable
  simp only [UnfoldedSumDifference, sub_mul]
  refine hmel (G k m) (qm k m m) lnd (fun g => sumOverUnipotentCosets A g * φ g) (fun g => sumOverUnipotentCosets B (transposeInverse₃ g) * φ g) E
    (max σ (max σA σB)) a b hlm hFO fun s hs => ?_
  have hsE : σ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hsA : σA ≤ s.re := ((le_max_left σA σB).trans (le_max_right _ _)).trans hs.le
  have hsB : σB ≤ s.re := ((le_max_right σA σB).trans (le_max_right _ _)).trans hs.le
  obtain ⟨iA, eA⟩ := hσA s hsA
  obtain ⟨iB, eB⟩ := hσB s hsB
  obtain ⟨hE1, hE2⟩ := hE s hsE
  have hbd : ∀ᵐ g ∂qm k m m, ‖φ g‖ ≤ C := ae_of_all _ hC
  have hbd' : ∀ᵐ g ∂qm k m m, ‖φ (transposeInverse₃ g)‖ ≤ C := ae_of_all _ fun g => hC _
  set K : G k m → ℂ := fun h => sumOverUnipotentCosets B h * φ (transposeInverse₃ h) * exp (s * lnd h) with hKd
  have hK : ∀ g, sumOverUnipotentCosets B (transposeInverse₃ g) * φ g * exp (-s * lnd g) = K (transposeInverse₃ g) := by
    intro g; simp only [hKd, GeneralLinearForms.Proofs₂.AdelicGLUnimodular.invTranspose_involutive_apply, hlt g]; push_cast; ring_nf
  have hKc : Continuous K :=
    (hcB.mul hct).mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hlc)))
  have hKq : IsInvariantRationalUnipotentFromRow m K := fun γ g hγ => by
    simp only [hKd, hqB γ g hγ, comp_tinv_rat_mul_of_invQ φ hqφ0 γ g, hlq γ g]
  obtain ⟨hKi, hKe⟩ := integral_comp_tinv hr K hKc.measurable hKq
  have iK : Integrable K (qm k m m) :=
    (iB.mul_bdd hct.aestronglyMeasurable hbd').congr (ae_of_all _ fun g => by simp only [hKd]; ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (iA.mul_bdd hφ.cont.aestronglyMeasurable hbd).congr (ae_of_all _ fun g => by dsimp only; ring)
  · exact (hKi.2 iK).congr (ae_of_all _ fun g => (hK g).symm)
  · rw [← hE1]; exact eA φB hqφ
  · refine (integral_congr_ae (ae_of_all _ hK)).trans ?_
    rw [hKe, ← hE2]
    have := eB ψB hqψ
    rw [neg_neg] at this
    exact this

end GeneralLinearForms.Proofs₂.InverseTransposeChangeOfVariables
