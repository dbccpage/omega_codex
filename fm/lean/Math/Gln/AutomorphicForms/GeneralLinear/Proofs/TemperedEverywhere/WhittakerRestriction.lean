import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedWhittakerRestriction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

theorem hi (kil : GlobalArchimedeanVectors.WeakInfinitesimalCharacterTransfer) {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) {τ} (hP : P.Inf) (hτ : P.InfinitesimalCharacterCompatible τ) (hT : HalfIntegralAtInfinity k)
    (f : Form k) (ν : Measure (GL (Fin f.n) 𝕜)) (hν : IsBiInvariantHaarMeasure ν) (hf : f.IsTemperedAtAlmostAllPlaces) : P.HasHalfIntegerInfinitesimalCharacter f ν := by
  obtain ⟨g, l, h1, h2, h3⟩ := hT f hf τ
  exact ⟨l, h3, fun v hv => (kil k 𝕜 P f ν l hP hν).2.1 g v h1 ((hτ _ _ _).1 h2) hv⟩

theorem exists_whittakerType_apply_one_ne_zero (B : St_base) (c4 : MirabolicExpansion.CoefficientFourierRelation) {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {φ : G k (m + 1) → ℂ} (h : IsCuspForm φ) :
    ∃ W : G k m → ℂ, Continuous W ∧ ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 W ∧ W 1 ≠ 0 := by
  obtain ⟨C, hC⟩ := h.bdd
  let w : AdelicBoundedContinuous k (m + 1) := BoundedContinuousFunction.ofNormedAddCommGroup φ h.cont C hC
  have hcu : IsCuspidalFunction₂ w := (B.cusp k _ φ).1 h
  have hne : w ≠ 0 := fun e => h.ne (congrArg DFunLike.coe e)
  obtain ⟨y, hy⟩ := Function.ne_iff.1 ((c4 k _ 1 w one_ne_zero hcu).2 hne)
  obtain ⟨L, -, hL⟩ := (B.co1 k (m + 1) 1).clm 0
  have M := B.mat (Ad k) (m + 1)
  refine ⟨fun g => co 1 0 w (up m.le_succ g * y), ?_, fun z g hz => ?_, by simpa using hy⟩
  · rw [← hL]
    exact (L w).continuous.comp (((B.cont k (m + 1) m).2.1 _).mul continuous_const)
  · have hz' := (M.up m m.le_succ z).2.2.1 1 (((B.mat (Ad k) m).z0 z).2.2.1.1 hz)
    have := (B.co2 k _ 1 w hcu.1 0).2.1 _ (up m.le_succ g * y) hz'
    rw [(M.up m m.le_succ z).2.2.2.1] at this
    simpa only [map_mul, mul_assoc] using this

theorem main : ConverseTheoremPreliminaries.St_base → MirabolicExpansion.CoefficientFourierRelation → ArchimedeanBounds.HaarMeasureAndTestFunctionsExist → GlobalArchimedeanVectors.WeakInfinitesimalCharacterTransfer → PoincareParseval.St_low0 → ArchimedeanBounds.St_low → ArchimedeanBounds.ConvolutionImprovesBounds → GlobalArchimedeanVectors.St_endI → TemperedEverywhere.TemperedAtInfinitePlaces := by
  intro B c4 hm kil low0 low exp_decay_of_contraction endI k _ _ _ 𝕜 _ P τ ⟨n, hn, φ, hφ⟩ hP hτ hT hF hf
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ν, hν⟩ := (hm 𝕜 (m + 1)).1
  obtain ⟨l, h1, h2⟩ := hi kil P hP hτ hT _ ν hν hf
  obtain ⟨r, hr⟩ := exp_decay_of_contraction 𝕜 m ν l hν h1 fun h => by
    obtain ⟨ν', hν'⟩ := (hm 𝕜 m).1
    obtain ⟨W, w1, w2, w3⟩ := exists_whittakerType_apply_one_ne_zero B c4 hφ
    obtain ⟨lam, q1, q2⟩ := low0 k 𝕜 P m h ν' W hP hν' hF (fun φ' h' e => hi kil P hP hτ hT _ ν' hν' e) w1 w2 w3
    exact ⟨lam, q1, low 𝕜 m ν' lam hν' q1 q2⟩
  exact endI k 𝕜 P m ν φ hφ l r hP hν (hf.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩) h2 hr

end GeneralLinearForms.Proofs₂.TemperedWhittakerRestriction
