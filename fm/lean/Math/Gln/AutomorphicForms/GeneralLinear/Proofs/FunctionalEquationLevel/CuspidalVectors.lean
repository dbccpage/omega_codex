import Gln.AutomorphicForms.GeneralLinear.Proofs.FunctionalEquationLevel.DeeperModuli

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelCuspidalVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.ContinuousOrbitVectors

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_dif → AdelicAnalysis.TrivialExtensionDatumExists → AdelicAnalysis.St_cusp → AdelicAnalysis.St_cmp → MirabolicExpansion.St_base → RankinSelbergIntegrals.ExistsPreparedData → SmoothVectors₃.LevelEigenspaceClosed → GammaMultiplicativity.ExistsSimpleVectorAtPlaces → FunctionalEquationLevel.ExistsClosedSpaceOfFormsOfLevel := by
  intro hbas hdif hdat hcusp hcmp hbase hprep hsp hsmp k _ _ _ _ f S a hf
  obtain ⟨X, hι, hc, -⟩ := hdat k
  obtain ⟨D, hD⟩ := hdif k
  have hc0 : X.c ≠ 0 := by rw [hc]; exact one_ne_zero
  obtain ⟨t, -, ht⟩ := (hbase k f.n X.c D (S : Set (Pl k)) hc0 hD).1
  have hB : MirabolicExpansion.Base X.c D (S : Set (Pl k)) t := ht _ subset_rfl fun v a1 a2 => absurd a1 a2
  obtain ⟨η, M₀, φ₀, hP, hW, -⟩ := hprep k k X f S a X.c D t hc0 hD (GeneralLinearForms.Proofs₂.MatrixZetaZeroCoefficients.parUp f S a hf) (by rw [GeneralLinearForms.Proofs₂.MatrixZetaZeroCoefficients.zeroCoefficients_self_aux]; exact hB)
  have hM : X.ιu M₀ = M₀ := Units.ext (by simp [Ext.ιu, hι])
  have hlev0 := hP.lev
  rw [hM] at hlev0
  have hmem := hP.mem
  rw [GeneralLinearForms.Proofs₂.MatrixZetaZeroCoefficients.zeroCoefficients_self_aux] at hmem
  have hφ0 : φ₀ ≠ 0 := by
    intro h
    apply hW
    unfold co
    rw [h, BoundedContinuousFunction.coe_zero, GeneralLinearForms.Proofs₂.MatrixZetaZeroCoefficients.fourierCoefficient_zero]
    rfl
  obtain ⟨M, hMdS, hle, hlt⟩ := deeper (hbas k) S M₀ hP.md
  have hlev : Lev Set.univ M (φ₀ : G k f.n → ℂ) := lev_deeper M₀ M hle _ hlev0
  have C := hcmp k f.n
  obtain ⟨⟨V, hVc, hV⟩, hst⟩ := hsp k f.n η (S : Set (Pl k)) Set.univ a M fun v hv => (hf v hv).1
  obtain ⟨⟨V₀, -, hV₀⟩, -⟩ := hsp k f.n η (S : Set (Pl k)) ∅ a M fun v hv => (hf v hv).1
  have hAt : ∀ x : GL (Fin f.n) (EE k), IsTrivialOff (S : Set (Pl k)) (jE x : G k f.n) := fun x v _ => (C.jE x).2 v
  let 𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n) :=
    { carrier := {v | v ∈ V ∧ Continuous fun x : GL (Fin f.n) (EE k) => RightTranslationOperator₂ (jE x) v}
      add_mem' := fun {u v} hu hv => ⟨V.add_mem hu.1 hv.1, by simp only [map_add]; exact hu.2.add hv.2⟩
      zero_mem' := ⟨V.zero_mem, by simpa only [map_zero] using continuous_const⟩
      smul_mem' := fun c v hv => ⟨V.smul_mem c hv.1, by simp only [map_smul]; exact hv.2.const_smul c⟩ }
  have hMd : IsModulus₂ Set.univ M := ⟨hMdS.1, hMdS.2.1, fun v hv => absurd (Set.mem_univ v) hv⟩
  have hCl : ∀ v : AdelicBoundedContinuous k f.n, v ∈ V → v ≠ 0 → InCuspidalClass f v := by
    intro v hv h0
    obtain ⟨hIn, hL⟩ := (hV v).1 hv
    have hcu : IsCuspForm (v : G k f.n → ℂ) := (hcusp k f.n v).2 v.continuous hIn.1 (fun z => ⟨η z, hIn.2.1 z⟩)
      ⟨‖v‖, fun g => v.norm_coe_le_norm g⟩ fun h => h0 (DFunLike.coe_injective h)
    refine ⟨hcu, ?_, M, hMd, hL⟩
    refine Filter.eventually_cofinite.2 (S.finite_toSet.subset fun u hu => ?_)
    by_contra hn
    exact hu ⟨a u, hf u (by simpa using hn), hIn.2.2 u hn⟩
  obtain ⟨ψ, hψ, hψ0, hψL, hψS⟩ := hsmp k S f φ₀ M (hCl φ₀ ((hV φ₀).2 ⟨hmem, hlev⟩) hφ0) hlev hlt
  obtain ⟨w, hw, hwc, rfl⟩ := lift C S V₀ φ₀ ((hV₀ φ₀).2 ⟨hmem, lev_empty C M _⟩)
    (fun y w hy hw => (hV₀ _).2 ⟨(hst w).1 y hy.2 ((hV₀ w).1 hw).1, lev_empty C M _⟩) (continuous_orbit_of_smooth φ₀ hP.sm) ψ hψ
  have hwU : w ∈ 𝒰 := ⟨(hV w).2 ⟨((hV₀ w).1 hw).1, hψL⟩, hwc⟩
  refine ⟨M, 𝒰, w, hwU, hMdS, ⟨hVc.inter closed_co, fun v hv => ?_⟩, fun v hv u hu => ((hV v).1 hv.1).1.2.2 u hu,
    fun h => hψ0 (by rw [h]; rfl), fun u hu => ⟨hlt u hu, hψS u hu⟩⟩
  obtain ⟨hIn, hL⟩ := (hV v).1 hv.1
  refine ⟨?_, hL, hv.2, fun x => ⟨(hV _).2 ⟨(hst v).1 _ (hAt x) hIn, (hst v).2 x hL⟩, ?_⟩⟩
  · by_cases h0 : v = 0
    · exact Or.inl h0
    · exact Or.inr (hCl v hv.1 h0)
  · have h1 : Continuous fun x' : GL (Fin f.n) (EE k) => RightTranslationOperator₂ (jE (x' * x)) v := hv.2.comp (continuous_mul_const x)
    refine h1.congr fun x' => ?_
    rw [right_translate_right_translate, map_mul]

end GeneralLinearForms.Proofs₂.LevelCuspidalVectors
