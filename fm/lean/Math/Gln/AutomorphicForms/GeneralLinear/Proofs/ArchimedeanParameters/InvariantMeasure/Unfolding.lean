import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.QuotientUnfolding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantMeasureUnfolding
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ArchimedeanWhittaker

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem res_inv (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (ν : Measure (G k n)) (z : GL (Fin n) (EE k)) (h : ν.map ((jE z : G k n) * ·) = ν) :
    (ν.restrict (LevelNeighbourhood M)).map ((jE z : G k n) * ·) = ν.restrict (LevelNeighbourhood M) := by
  have hp : ((jE z : G k n) * ·) ⁻¹' (LevelNeighbourhood M) = LevelNeighbourhood M := by
    ext y
    rw [Set.mem_preimage]
    exact arch_embedding_mul_mem_iff (M := M) C z y
  have := Measure.restrict_map (μ := ν) (measurable_const_mul (jE z : G k n)) (open_H C M).measurableSet
  rw [hp, h] at this
  exact this.symm

theorem J_eq (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (ν : Measure (G k n)) (hr : ∀ z : G k n, IsUnipotentTrivialColumns₂ 0 z → ν.map (· * z) = ν)
    (θ : GL (Fin n) (EE k) → ℝ≥0∞) (hθ : Measurable θ) (y0 : G k n) (x : GL (Fin n) (EE k)) (σ : G k n) (hy0 : Uni y0) (hσ : Near Set.univ 0 M σ) :
    ∫⁻ y, (LevelNeighbourhood M).indicator (fun g => θ (glInfiniteComponent g)) (y * (y0 * jE x * σ)) ∂ν = ∫⁻ u, θ (u * x) ∂((ν.restrict (LevelNeighbourhood M)).map glInfiniteComponent) := by
  have hg : Measurable (glInfiniteComponent : G k n → GL (Fin n) (EE k)) := C.cont.1.measurable
  have hw : Measurable ((LevelNeighbourhood M).indicator fun g : G k n => θ (glInfiniteComponent g)) := (hθ.comp hg).indicator (open_H C M).measurableSet
  have hm1 : Measurable fun y : G k n => (LevelNeighbourhood M).indicator (fun g => θ (glInfiniteComponent g)) (y * (jE x * σ)) := hw.comp (measurable_mul_const _)
  have e1 := lintegral_map (μ := ν) hm1 (measurable_mul_const y0)
  rw [hr y0 ((Zs_zero_iff_unipotent _).2 hy0)] at e1
  have hm2 : Measurable fun u : GL (Fin n) (EE k) => θ (u * x) := hθ.comp (measurable_mul_const x)
  rw [lintegral_map hm2 hg, ← lintegral_indicator (open_H C M).measurableSet]
  simp only [mul_assoc] at e1 ⊢
  rw [← e1]
  refine lintegral_congr fun y => ?_
  have hu := arch_embedding_mul_mem_of_near C x σ hσ
  by_cases hy : y ∈ LevelNeighbourhood M
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((mem_mul C y _ hu).2 hy), map_mul, map_mul, (C.jE x).1, infinite_part_eq_one_of_near_zero hσ, mul_one]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem fun h => hy ((mem_mul C y _ hu).1 h)]

theorem main : ReductionTheory.ReductionTheoryDef4 → ReductionTheory.St_uni → ArchimedeanModels.HaarMeasureProjectsToInfinity → AdelicAnalysis.St_cmp → St_mU := by
  intro hq hu hbr hc k _ _ _ m M hM
  have C := hc k m
  obtain ⟨lam, hlam, hlamE⟩ := hbr k m M
  obtain ⟨ν, B, hsig, hZ, hinv, hv, -, -, hBm, hB1, -, hB, -⟩ := hu k m 0
  have hg : Measurable (glInfiniteComponent : G k m → GL (Fin m) (EE k)) := C.cont.1.measurable
  have hj : Measurable (jE : GL (Fin m) (EE k) → G k m) := C.cont.2.1.measurable
  have hHm : MeasurableSet (LevelNeighbourhood M : Set (G k m)) := (open_H C M).measurableSet
  refine ⟨lam, (ν.restrict (LevelNeighbourhood M)).map glInfiniteComponent, hlam, inferInstance, ?_, ?_, ?_⟩
  · rw [ae_map_iff hg.aemeasurable uni_closed.measurableSet]
    exact ae_restrict_of_ae (hZ.mono fun y hy => uni_map pinf hy.1)
  · intro z hz
    have hz' : IsUnipotentTrivialColumns₂ 0 (jE z : G k m) := (Zs_zero_iff_unipotent _).2 (unipotent_arch_embedding_of_unipotent hz)
    have hcm : (z * ·) ∘ (glInfiniteComponent : G k m → GL (Fin m) (EE k)) = glInfiniteComponent ∘ ((jE z : G k m) * ·) := funext fun y => by
      show z * glInfiniteComponent y = glInfiniteComponent (jE z * y)
      rw [map_mul, (C.jE z).1]
    rw [Measure.map_map (measurable_const_mul z) hg, hcm, ← Measure.map_map hg (measurable_const_mul _), res_inv C M ν z (hinv _ hz').1]
  · intro F θ c hF hθ hI hsupp hK hc'
    have hw : Measurable ((LevelNeighbourhood M).indicator fun g : G k m => θ (glInfiniteComponent g)) := (hθ.comp hg).indicator hHm
    have U := lintegral_haar_mul_eq_unfold_quotient hq ν B hZ (fun z hz => (hinv z hz).1) hv hBm hB1 hB F _ hF hw hI
    have L : c * ∫⁻ g, F g ∂qm k m 0 = ∫⁻ g, F g * ∫⁻ y, (LevelNeighbourhood M).indicator (fun g => θ (glInfiniteComponent g)) (y * g) ∂ν ∂qm k m 0 := by
      rw [← lintegral_const_mul c hF]
      refine lintegral_congr fun g => ?_
      by_cases h0 : F g = 0
      · rw [h0, mul_zero, zero_mul]
      · obtain ⟨y0, x, σ, hy0, hσ, rfl⟩ := hsupp g h0
        rw [J_eq C M ν (fun z hz => (hinv z hz).2) θ hθ y0 x σ hy0 hσ, hc' x, mul_comm]
    rw [L, ← U, ← hlamE]
    have hm : Measurable fun x : GL (Fin m) (EE k) => F (jE x) * θ x := (hF.comp hj).mul hθ
    rw [lintegral_map hm hg]
    show _ = ∫⁻ g in LevelNeighbourhood M, _ ∂_
    rw [← lintegral_indicator hHm]
    refine lintegral_congr fun g => ?_
    by_cases hy : g ∈ LevelNeighbourhood M
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      have := hK (glInfiniteComponent g) (fn g) hy
      rw [jE_ginf_mul_fn] at this
      rw [this]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]

end GeneralLinearForms.Proofs₂.InvariantMeasureUnfolding
