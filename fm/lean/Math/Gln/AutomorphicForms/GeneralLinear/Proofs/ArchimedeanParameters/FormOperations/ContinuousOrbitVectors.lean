import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.GammaZeroCount
import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.ZeroCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ContinuousOrbitVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem right_translate_apply (y : G k n) (w : AdelicBoundedContinuous k n) (g : G k n) : RightTranslationOperator₂ y w g = w (g * y) := rfl

theorem norm_right_translate_le (y : G k n) (w : AdelicBoundedContinuous k n) : ‖RightTranslationOperator₂ y w‖ ≤ ‖w‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg w)).2 fun g => w.norm_coe_le_norm _

theorem right_translate_right_translate (y y' : G k n) (w : AdelicBoundedContinuous k n) : RightTranslationOperator₂ y' (RightTranslationOperator₂ y w) = RightTranslationOperator₂ (y' * y) w := by
  ext g
  rw [right_translate_apply, right_translate_apply, right_translate_apply, mul_assoc]

theorem closed_co : IsClosed {v : AdelicBoundedContinuous k n | Continuous fun x : GL (Fin n) (EE k) => RightTranslationOperator₂ (jE x) v} := by
  refine isClosed_of_closure_subset fun v hv => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hv
  have hU : TendstoUniformly (fun (m : ℕ) (x : GL (Fin n) (EE k)) => RightTranslationOperator₂ (jE x) (u m)) (fun x => RightTranslationOperator₂ (jE x) v) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 hlim) ε hε] with m hm x
    rw [dist_eq_norm, ← map_sub]
    refine lt_of_le_of_lt (norm_right_translate_le _ _) ?_
    rwa [← dist_eq_norm, dist_comm]
  exact hU.continuous (Frequently.of_forall hu)

theorem continuous_orbit_of_smooth (φ : AdelicBoundedContinuous k n) (h : IsSmoothVector₃ φ) : Continuous fun x : GL (Fin n) (EE k) => RightTranslationOperator₂ (jE x) φ := by
  have h1 : ContinuousOn (orb φ) {y | IsUnit y} := h.continuousOn
  have h2 : Continuous fun x : GL (Fin n) (EE k) => orb φ x.val :=
    h1.comp_continuous Units.continuous_val fun x => x.isUnit
  refine h2.congr fun x => ?_
  unfold orb
  rw [dif_pos x.isUnit, IsUnit.unit_of_val_units]

theorem main : AdelicAnalysis.St_dif → AdelicAnalysis.TrivialExtensionDatumExists → AdelicAnalysis.St_cusp → AdelicAnalysis.St_cmp → MirabolicExpansion.St_base → RankinSelbergIntegrals.ExistsPreparedData → SmoothVectors₃.LevelEigenspaceClosed → St_cs := by
  intro hdif hdat hcusp hcmp hbase hprep hsp k _ _ _ f S a hf
  obtain ⟨X, hι, hc, -⟩ := hdat k
  obtain ⟨D, hD⟩ := hdif k
  have hc0 : X.c ≠ 0 := by rw [hc]; exact one_ne_zero
  obtain ⟨t, -, ht⟩ := (hbase k f.n X.c D (S : Set (Pl k)) hc0 hD).1
  have hB : MirabolicExpansion.Base X.c D (S : Set (Pl k)) t := ht _ subset_rfl fun v a1 a2 => absurd a1 a2
  obtain ⟨η, M, φ, hP, hW, -⟩ := hprep k k X f S a X.c D t hc0 hD (GeneralLinearForms.Proofs₂.MatrixZetaZeroCoefficients.parUp f S a hf) (by rw [GeneralLinearForms.Proofs₂.MatrixZetaZeroCoefficients.zeroCoefficients_self_aux]; exact hB)
  have hM : X.ιu M = M := Units.ext (by simp [Ext.ιu, hι])
  have hlev := hP.lev
  rw [hM] at hlev
  have hmem := hP.mem
  rw [GeneralLinearForms.Proofs₂.MatrixZetaZeroCoefficients.zeroCoefficients_self_aux] at hmem
  have hφ0 : φ ≠ 0 := by
    intro h
    apply hW
    unfold co
    rw [h, BoundedContinuousFunction.coe_zero, GeneralLinearForms.Proofs₂.MatrixZetaZeroCoefficients.fourierCoefficient_zero]
    rfl
  obtain ⟨⟨V, hVc, hV⟩, hst⟩ := hsp k f.n η (S : Set (Pl k)) Set.univ a M fun v hv => (hf v hv).1
  have hAt : ∀ x : GL (Fin f.n) (EE k), IsTrivialOff (S : Set (Pl k)) (jE x : G k f.n) := fun x v _ => ((hcmp k f.n).jE x).2 v
  let 𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n) :=
    { carrier := {v | v ∈ V ∧ Continuous fun x : GL (Fin f.n) (EE k) => RightTranslationOperator₂ (jE x) v}
      add_mem' := fun {u v} hu hv => ⟨V.add_mem hu.1 hv.1, by simp only [map_add]; exact hu.2.add hv.2⟩
      zero_mem' := ⟨V.zero_mem, by simpa only [map_zero] using continuous_const⟩
      smul_mem' := fun c v hv => ⟨V.smul_mem c hv.1, by simp only [map_smul]; exact hv.2.const_smul c⟩ }
  have hMd : IsModulus₂ Set.univ M := ⟨hP.md.1, hP.md.2.1, fun v hv => absurd (Set.mem_univ v) hv⟩
  refine ⟨M, 𝒰, hP.md, ⟨hVc.inter closed_co, fun v hv => ?_⟩, ?_, fun v hv u hu => ((hV v).1 hv.1).1.2.2 u hu⟩
  · obtain ⟨hIn, hL⟩ := (hV v).1 hv.1
    refine ⟨?_, hL, hv.2, fun x => ⟨(hV _).2 ⟨(hst v).1 _ (hAt x) hIn, (hst v).2 x hL⟩, ?_⟩⟩
    · by_cases h0 : v = 0
      · exact Or.inl h0
      · right
        have hcu : IsCuspForm (v : G k f.n → ℂ) := (hcusp k f.n v).2 v.continuous hIn.1 (fun z => ⟨η z, hIn.2.1 z⟩)
          ⟨‖v‖, fun g => v.norm_coe_le_norm g⟩ fun h => h0 (DFunLike.coe_injective h)
        refine ⟨hcu, ?_, M, hMd, hL⟩
        refine Filter.eventually_cofinite.2 (S.finite_toSet.subset fun u hu => ?_)
        by_contra hn
        exact hu ⟨a u, hf u (by simpa using hn), hIn.2.2 u hn⟩
    · have h1 : Continuous fun x' : GL (Fin f.n) (EE k) => RightTranslationOperator₂ (jE (x' * x)) v := hv.2.comp (continuous_mul_const x)
      refine h1.congr fun x' => ?_
      rw [right_translate_right_translate, map_mul]
  · intro h
    have h1 : φ ∈ 𝒰 := ⟨(hV φ).2 ⟨hmem, hlev⟩, continuous_orbit_of_smooth φ hP.sm⟩
    rw [h] at h1
    exact hφ0 ((Submodule.mem_bot ℂ).1 h1)

end GeneralLinearForms.Proofs₂.ContinuousOrbitVectors
