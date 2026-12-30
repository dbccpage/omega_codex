import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.TestFunctions.CongruenceSubgroupFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaTestFunctionIndicator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals
open GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall
open GeneralLinearForms.Proofs₂.AsaiPeriod GeneralLinearForms.Proofs₂.ArchimedeanEntryBound GeneralLinearForms.Proofs₂.FinitePlaceFactorisation

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem rtF [AdeleTopologyProperties k] (hq : NumberFieldPlaces.St_q1) (hp : TwistsAndConjugates.UniformiserAndDetCompatibility) (hbas : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) (hln : AdelicAnalysis.AllIdeleLogNormProperties) (hpsi : AdelicAnalysis.St_psi) (hom : ReductionTheory.ReductionTheoryDef3) (hmuv : LocalSphericalIntegrals.LocalHaarMeasureProperties) (htam : TamagawaUnramifiedZeta) (heul : St_eul)
    (κ₀ : ℝ) (harch : ∀ W g : G k n → ℂ, Measurable W → Measurable g → (∀ x y, W (jE x * y) = W y) →
      Integrable (fun y => W y * g (jE (glInfiniteComponent y))) Measure.haar → ∫ y, W y * g (jE (glInfiniteComponent y)) ∂Measure.haar =
      κ₀ * (∫ y in {y | ‖(glInfiniteComponent y).val - 1‖ ≤ 1 / 2}, W y ∂Measure.haar) * ∫ y in IntegralAwayFrom ∅, g (jE (glInfiniteComponent y)) ∂Measure.haar)
    {S T P : Finset (Pl k)} {M N N' a : (Ad k)ˣ} {χ : (Ad k)ˣ →* ℂ} {g : Sys k} {f : G k n → ℂ} {e : Pl k → ℂ} (hD : TwistingDatum T N a χ) (hMc : IsMatrixCoefficient S M g f) (hSP : S ⊆ P)
    (hloc : ∀ v ∉ P, IsUnramifiedWithValueAt χ v (e v) ∧ (g v).card = n ∧ (g v).prod ≠ 0 ∧ ∀ z ∈ g v, ‖z‖ ≤ q v)
    (hNoff : ∀ v ∉ P, ‖pv v N'.val‖ = 1) (haoff : ∀ v ∉ P, ‖pv v a.val‖ = 1) (hS : ∀ v ∈ P, ‖pv v N'.val‖ < 1) (hI : IsIntegralAdele₂ N'.val)
    (hle : ∀ v, ‖pv v N'.val‖ ≤ ‖pv v M.val‖) (hleN : ∀ v, ‖pv v N'.val‖ ≤ ‖pv v N.val‖) (hmeas : MeasurableSet {y : G k n | Near Set.univ (1 / 2) N' y})
    (b : (Fin (n * n) → EE k) → ℝ) (s w L : ℂ) (hbc : Continuous b) (hs : 1 < s.re) (hw : w = s + (n - 1) / 2)
    (hint : Integrable (fun y => F1 N' a χ b f y * exp (w * lnd y)) Measure.haar)
    (hL : HasProd (fun v : {v // v ∉ P} => (eulerFactorPolynomial (tw g e v) (qs v.1 s))⁻¹) L) :
    ∫ y, F1 N' a χ b f y * exp (w * lnd y) ∂Measure.haar =
      L * (κ₀ * ((Measure.haar : Measure (G k n)) {y : G k n | Near Set.univ (1 / 2) N' y}).toReal *
        ∫ y in IntegralAwayFrom ∅, b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * f (jE (glInfiniteComponent y)) * exp (w * lnd (jE (glInfiniteComponent y))) ∂Measure.haar) := by
  have hb := hbas k
  have hc := hcmp k n
  have hl := hln k
  have ho := hom k n
  have hUm := measurableSet_UN_of_measurableSet_Near hc hmeas
  have st1 := heul k n P (fun y => F1 N' a χ b f y * exp (w * lnd y)) (fun v => (eulerFactorPolynomial (tw g e v) (qs v s))⁻¹) L hint
    (fun v hv => by
      obtain ⟨ϖ, ω, hϖ, hZ, hFa⟩ := hMc.loc v (fun h => hv (hSP h))
      obtain ⟨hch, h1, h2, h3⟩ := hloc v hv
      exact ⟨fun x => if Inv x then ω x * (e v * qs v w) ^ od (GeneralLinearGroup.det x).val else 0,
        fun x y hy => loc_fac hq hp hb hc (hcmp k 1) ho hpsi hmuv (hNoff v hv) (haoff v hv) hch hFa hZ.1.1 hZ.2.2 b w x y hy,
        eul_fac hq hmuv htam hD.ch hch hϖ hZ h1 h2 h3 s w hs hw⟩) hL
  rw [st1]
  have hj : ∀ z : GL (Fin n) (EE k), glInfiniteComponent (jE z : G k n) = z := fun z => (hc.jE z).1
  let gg : G k n → ℂ := fun y => b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * f y * exp (w * lnd y)
  have hgg : ∀ y : G k n, gg (jE (glInfiniteComponent y)) = b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * f (jE (glInfiniteComponent y)) * exp (w * lnd (jE (glInfiniteComponent y) : G k n)) := fun y => by
    simp only [gg, hj]
  have hon := integrand_eq_indicator_congruenceUnits hb hc ho hl hpsi hD hS hI hle hleN hMc.lev b w
  have e1 : ∫ y in IntegralAwayFrom P, F1 N' a χ b f y * exp (w * lnd y) ∂Measure.haar =
      ∫ y, (CongruenceUnits₂ N').indicator (1 : G k n → ℂ) y * gg (jE (glInfiniteComponent y)) ∂Measure.haar := by
    rw [← integral_indicator (isClosed_KS hc P).measurableSet]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      show _ = (CongruenceUnits₂ N').indicator (1 : G k n → ℂ) y * gg (jE (glInfiniteComponent y))
      rw [hgg]; exact hon y)
  have hvec : Continuous fun y : G k n => (MatrixZetaIntegrals.vec (glInfiniteComponent y).val : Fin (n * n) → EE k) :=
    continuous_pi fun i => (Units.continuous_val.comp hc.cont.1).matrix_elem _ _
  have mg : Measurable gg := by
    refine Continuous.measurable ?_
    exact ((Complex.continuous_ofReal.comp (hbc.comp hvec)).mul hMc.bc.1).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ho.lnd.1)))
  have mW : Measurable ((CongruenceUnits₂ N').indicator (1 : G k n → ℂ)) := measurable_one.indicator hUm
  have hint2 : Integrable (fun y => (CongruenceUnits₂ N').indicator (1 : G k n → ℂ) y * gg (jE (glInfiniteComponent y))) Measure.haar := by
    have := hint.indicator (isClosed_KS hc P).measurableSet
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    show _ = (CongruenceUnits₂ N').indicator (1 : G k n → ℂ) y * gg (jE (glInfiniteComponent y))
    rw [hgg]; exact hon y
  have st2 := harch _ gg mW mg (fun x y => by
    by_cases hy : y ∈ CongruenceUnits₂ N'
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((jE_mul_mem_UN_iff hc N' x y).2 hy)]; rfl
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem fun h => hy ((jE_mul_mem_UN_iff hc N' x y).1 h)]) hint2
  have e2 : ∫ y in {y : G k n | ‖(glInfiniteComponent y).val - 1‖ ≤ 1 / 2}, (CongruenceUnits₂ N').indicator (1 : G k n → ℂ) y ∂Measure.haar =
      ((((Measure.haar : Measure (G k n)) {y : G k n | Near Set.univ (1 / 2) N' y}).toReal : ℝ) : ℂ) := by
    rw [setIntegral_indicator hUm, ← near_eq]
    simp [Measure.real]
  rw [e1, st2, e2]
  simp only [hgg]

end GeneralLinearForms.Proofs₂.LocalZetaTestFunctionIndicator
