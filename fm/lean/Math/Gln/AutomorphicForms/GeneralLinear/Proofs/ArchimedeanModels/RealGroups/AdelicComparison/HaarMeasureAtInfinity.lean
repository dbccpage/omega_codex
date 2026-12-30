import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.HaarMeasureAtInfinity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanHaarMeasureImage
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def FinitePartCongruenceSet (M : (Ad k)ˣ) : Set (G k n) := {y | Near Set.univ 0 M ((jE (glInfiniteComponent y))⁻¹ * y)}

theorem gv_jE_ginf_inv_mul (hC : AdelicAnalysis.AdelicGLComponentProperties k n) (y : G k n) (v : Pl k) : gv v ((jE (glInfiniteComponent y))⁻¹ * y) = gv v y := by
  rw [map_mul, map_inv, (hC.jE _).2 v, inv_one, one_mul]

theorem ginf_jE_ginf_inv_mul (hC : AdelicAnalysis.AdelicGLComponentProperties k n) (y : G k n) : glInfiniteComponent ((jE (glInfiniteComponent y))⁻¹ * y) = 1 := by
  rw [map_mul, map_inv, (hC.jE _).1, inv_mul_cancel]

theorem preimage_jE_mul_SS (hC : AdelicAnalysis.AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (x : GL (Fin n) (EE k)) : (fun y : G k n => jE x * y) ⁻¹' FinitePartCongruenceSet M = FinitePartCongruenceSet M := by
  ext y
  show Near _ _ _ _ ↔ Near _ _ _ _
  have : (jE (glInfiniteComponent (jE x * y)))⁻¹ * (jE x * y) = (jE (glInfiniteComponent y))⁻¹ * y := by
    rw [map_mul, (hC.jE x).1, map_mul, _root_.mul_inv_rev]; group
  rw [this]

theorem mem_levelSet_of_near_univ (hC : AdelicAnalysis.AdelicGLComponentProperties k n) (M : (Ad k)ˣ) {y : G k n} (h : Near Set.univ 1 M y) : y ∈ FinitePartCongruenceSet M := by
  refine ⟨by rw [ginf_jE_ginf_inv_mul hC]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
  rw [gv_jE_ginf_inv_mul hC]
  exact h.2.2 v

theorem mem_Om_of_mem_SS (hC : AdelicAnalysis.AdelicGLComponentProperties k n) (M : (Ad k)ˣ) {y o : G k n} {R : ℝ} (hy : y ∈ FinitePartCongruenceSet M) (ho : o ∈ (BoundedEntriesSet₂ R : Set (G k n))) (e : glInfiniteComponent y = glInfiniteComponent o) : y ∈ (BoundedEntriesSet₂ R : Set (G k n)) := by
  intro a b
  have hk : ∀ v, gv v y ∈ KO v n := fun v => by
    have := (hy.2.2 v).1
    rwa [gv_jE_ginf_inv_mul hC] at this
  refine ⟨⟨?_, fun v => ((hC.ko v _).1 (hk v) a b).1⟩, ⟨?_, fun v => ((hC.ko v _).1 (hk v) a b).2⟩⟩
  · have : pinf (y.val a b) = pinf (o.val a b) := congrArg (fun z : GL (Fin n) (EE k) => z.val a b) e
    rw [this]; exact (ho a b).1.1
  · have : pinf (y.inv a b) = pinf (o.inv a b) := congrArg (fun z : GL (Fin n) (EE k) => z.inv a b) e
    rw [this]; exact (ho a b).2.1

theorem main : AdelicAnalysis.St_cmp → ReductionTheory.ReductionTheoryDef3 → HaarMeasureProjectsToInfinity := by
  intro hcmp hom k _ _ _ n M
  have hC := hcmp k n
  have hO := hom k n
  have hg : Measurable (glInfiniteComponent : G k n → GL (Fin n) (EE k)) := hC.cont.1.measurable
  refine ⟨_, ?_, rfl⟩
  change (((Measure.haar : Measure (G k n)).restrict (FinitePartCongruenceSet M)).map glInfiniteComponent).IsHaarMeasure
  have hinv : (((Measure.haar : Measure (G k n)).restrict (FinitePartCongruenceSet M)).map glInfiniteComponent).IsMulLeftInvariant := ⟨fun x => by
    rw [Measure.map_map (measurable_const_mul x) hg]
    have e : (fun z => x * z) ∘ (glInfiniteComponent : G k n → GL (Fin n) (EE k)) = glInfiniteComponent ∘ fun y => jE x * y := by
      funext y; simp [(hC.jE x).1]
    rw [e, ← Measure.map_map hg (measurable_const_mul _)]
    congr 1
    have := (measurableEmbedding_mulLeft (jE x : G k n)).restrict_map Measure.haar (FinitePartCongruenceSet M)
    rw [preimage_jE_mul_SS hC, map_mul_left_eq_self] at this
    exact this.symm⟩
  have hK : IsCompact (glInfiniteComponent '' (BoundedEntriesSet₂ 2 : Set (G k n))) := (hO.cpt 2).image hC.cont.1
  have hK1 : glInfiniteComponent '' (BoundedEntriesSet₂ 2 : Set (G k n)) ∈ 𝓝 (1 : GL (Fin n) (EE k)) := by
    have : (jE : GL (Fin n) (EE k) → G k n) ⁻¹' BoundedEntriesSet₂ 2 ∈ 𝓝 (1 : GL (Fin n) (EE k)) :=
      hC.cont.2.1.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hO.nhd)
    exact mem_of_superset this fun x hx => ⟨jE x, hx, (hC.jE x).1⟩
  have hval : ((Measure.haar : Measure (G k n)).restrict (FinitePartCongruenceSet M)).map glInfiniteComponent (glInfiniteComponent '' (BoundedEntriesSet₂ 2 : Set (G k n))) =
      (Measure.haar : Measure (G k n)) (glInfiniteComponent ⁻¹' (glInfiniteComponent '' (BoundedEntriesSet₂ 2 : Set (G k n))) ∩ FinitePartCongruenceSet M) := by
    rw [Measure.map_apply hg hK.measurableSet, Measure.restrict_apply (hg hK.measurableSet)]
  refine Measure.isHaarMeasure_of_isCompact_nonempty_interior _ _ hK ⟨1, mem_interior_iff_mem_nhds.2 hK1⟩ ?_ ?_
  · rw [hval]
    refine (Measure.measure_pos_of_mem_nhds _ (x := (1 : G k n)) (inter_mem ?_ ?_)).ne'
    · exact hC.cont.1.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hK1)
    · exact mem_of_superset (hC.opn 1 M one_pos) fun y hy => mem_levelSet_of_near_univ hC M hy
  · rw [hval]
    refine (lt_of_le_of_lt (measure_mono ?_) (hO.cpt 2).measure_lt_top).ne
    rintro y ⟨⟨o, ho, e⟩, hy⟩
    exact mem_Om_of_mem_SS hC M hy ho e.symm

end GeneralLinearForms.Proofs₂.ArchimedeanHaarMeasureImage
