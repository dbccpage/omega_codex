import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.HeckeIdentityKey
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Eigenfunctionals.RightAction
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedPrincipalSeriesEmbedding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem formInner_conj_symm₂ {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} (a b : G k n → ℂ) : ip b a = conj (ip a b) := by
  rw [ip, ip, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [mul_comm]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → St_emb := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT k _ _ _ _ v f α ξ F hE m hm
  have Bs := hbas k
  have C := hcmp k f.n
  have hO := GeneralLinearForms.Proofs₂.IwasawaCompactSets.main hbas (GeneralLinearForms.Proofs₂.AdeleCompactBoxes.main hbas) hcmp (GeneralLinearForms.Proofs₂.IdeleLogNorm.main hq hbas) hmat k f.n
  obtain ⟨ϖ, hϖ⟩ := exUnif v
  have hϖ1 : ‖(ϖ : v.adicCompletion k)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff, hϖ, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by norm_num)
  set ψ : G k f.n → ℂ := fun g => m.sum fun x a => a * ξ (g * finitePlaceEmbedding v x) with hψ
  have hξI := (GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey.iwahoriFixed_iff_forall_mem_iwahoriCarrier Bs ξ).mp hE.iw
  by_contra hcon
  have hψ0 : ψ ≠ 0 := fun h0 => hcon fun g => congrFun h0 g
  have hψs : ψ ∈ spn {v} ξ := by
    have e : ψ = ∑ x ∈ m.support, m x • fun g => ξ (g * finitePlaceEmbedding v x) := by
      funext g; simp [hψ, Finsupp.sum, Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨finitePlaceEmbedding v x, GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co.on_jFin C v x, rfl⟩)
  have hClψ : InCuspidalClass f ψ := hclsp k f ξ ψ {v} hE.cl hψs hψ0
  have key : ∀ y : GL (Fin f.n) (v.adicCompletion k), ip (fun g => ψ (g * finitePlaceEmbedding v y)) ξ = 0 := by
    intro y
    have hCly : InCuspidalClass f fun g => ψ (g * finitePlaceEmbedding v y) := hclX k f ψ (finitePlaceEmbedding v y) hClψ
    obtain ⟨-, -, M, -, hLev⟩ := hCly
    obtain ⟨ht0, hLj⟩ := GeneralLinearForms.Proofs₂.EigenfunctionalExtension.level (v := v) C hLev
    obtain ⟨ι, _, hne, τ, hτ, hinv⟩ := GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey.reps Bs C hO ϖ.val ϖ.ne_zero hϖ1 (fun g => ψ (g * finitePlaceEmbedding v y)) _ ht0 hLj
    set m' : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ := ∑ c : ι, m.mapDomain fun x => τ c * y * x with hm'
    have hsum : ∀ (Φ : GL (Fin f.n) (v.adicCompletion k) → ℂ), m'.sum (fun x a => a * Φ x) = ∑ c : ι, m.sum fun x a => a * Φ (τ c * y * x) := by
      intro Φ
      rw [hm', ← Finsupp.sum_finset_sum_index (fun x => by ring) (fun x a b => by ring)]
      exact Finset.sum_congr rfl fun c _ => Finsupp.sum_mapDomain_index (fun x => by ring) (fun x a b => by ring)
    have hφy : (fun g => m'.sum fun x a => a * ξ (g * finitePlaceEmbedding v x)) = fun g => ∑ c : ι, ψ (g * finitePlaceEmbedding v (τ c) * finitePlaceEmbedding v y) := by
      funext g
      rw [hsum fun x => ξ (g * finitePlaceEmbedding v x)]
      refine Finset.sum_congr rfl fun c _ => Finsupp.sum_congr fun x _ => ?_
      rw [map_mul, map_mul]; simp only [mul_assoc]
    have hIw : IsIwahoriFixed v fun g => m'.sum fun x a => a * ξ (g * finitePlaceEmbedding v x) := by
      rw [hφy, GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey.iwahoriFixed_iff_forall_mem_iwahoriCarrier Bs]
      intro κ₀ hκ₀ g
      exact hinv κ₀ hκ₀ g
    have h1 := hE.fix m' hIw
    rw [hsum F, Finset.sum_eq_zero (fun c _ => hm (τ c * y)), hφy] at h1
    have h2 : ip (fun g => ∑ c : ι, ψ (g * finitePlaceEmbedding v (τ c) * finitePlaceEmbedding v y)) ξ = ∑ c : ι, ip (fun g => ψ (g * finitePlaceEmbedding v (τ c) * finitePlaceEmbedding v y)) ξ :=
      GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey.formInner_sum_left_of_integrable Finset.univ _ ξ fun c _ => by
        have := (hipT k f _ ξ (hclX k f ψ (finitePlaceEmbedding v y) hClψ) hE.cl).1 (finitePlaceEmbedding v (τ c))
        exact this
    have h3 : ∀ c : ι, ip (fun g => ψ (g * finitePlaceEmbedding v (τ c) * finitePlaceEmbedding v y)) ξ = ip (fun g => ψ (g * finitePlaceEmbedding v y)) ξ := fun c =>
      GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey.ipI hipT f (hclX k f ψ (finitePlaceEmbedding v y) hClψ) hE.cl hξI (hτ c)
    rw [h2, Finset.sum_congr rfl fun c _ => h3 c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have hcard : ((Fintype.card ι : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_zero.mp h1.symm).resolve_left hcard
  apply (hipT k f ψ ψ hClψ hClψ).2.2
  have e1 : ip ψ ψ = ∑ x ∈ m.support, ip (fun g => m x * ξ (g * finitePlaceEmbedding v x)) ψ :=
    GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey.formInner_sum_left_of_integrable m.support (fun x g => m x * ξ (g * finitePlaceEmbedding v x)) ψ fun x _ => by
      have := ((hipT k f ξ ψ hE.cl hClψ).1 (finitePlaceEmbedding v x)).const_mul (m x)
      refine this.congr (Eventually.of_forall fun g => ?_)
      simp only; ring
  rw [e1]
  refine Finset.sum_eq_zero fun x _ => ?_
  have e2 : ip (fun g => m x * ξ (g * finitePlaceEmbedding v x)) ψ = m x * ip (fun g => ξ (g * finitePlaceEmbedding v x)) ψ := by
    simp only [ip, mul_assoc]; exact integral_const_mul _ _
  rw [e2, (hipT k f ξ ψ hE.cl hClψ).2.1 (finitePlaceEmbedding v x), formInner_conj_symm₂, ← map_inv, key x⁻¹]; simp

end GeneralLinearForms.Proofs₂.UnramifiedPrincipalSeriesEmbedding
