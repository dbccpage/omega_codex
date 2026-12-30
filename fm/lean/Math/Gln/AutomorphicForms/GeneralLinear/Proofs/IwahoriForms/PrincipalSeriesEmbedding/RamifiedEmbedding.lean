import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.CharacterAveraging
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.TranslateInvarianceKey
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Eigenfunctionals.RightAction
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.RamifiedPrincipalSeriesEmbedding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem formInner_swap_eq_conj {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} (a b : G k n → ℂ) : ip b a = conj (ip a b) := by
  rw [ip, ip, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [mul_comm]

theorem formInner_const_mul_left {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} (r : ℂ) (a b : G k n → ℂ) : ip (fun g => r * a g) b = r * ip a b := by
  simp only [ip, mul_assoc]; exact integral_const_mul _ _

theorem formInner_const_mul_right {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} (r : ℂ) (a b : G k n → ℂ) : ip a (fun g => r * b g) = conj r * ip a b := by
  rw [formInner_swap_eq_conj, formInner_const_mul_left, map_mul, ← formInner_swap_eq_conj]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → ExistsCharacterAveragingFamily → St_embX := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT hrepX k _ _ _ _ v t ξ f ζ F hCh hClζ hIwζ hfix m hm
  have C := hcmp k f.n
  set ψ : G k f.n → ℂ := fun g => m.sum fun x a => a * ζ (g * finitePlaceEmbedding v x) with hψ
  by_contra hcon
  have hψ0 : ψ ≠ 0 := fun h0 => hcon fun g => congrFun h0 g
  have hψs : ψ ∈ spn {v} ζ := by
    have e : ψ = ∑ x ∈ m.support, m x • fun g => ζ (g * finitePlaceEmbedding v x) := by
      funext g; simp [hψ, Finsupp.sum, Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨finitePlaceEmbedding v x, GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co.on_jFin C v x, rfl⟩)
  have hClψ : InCuspidalClass f ψ := hclsp k f ζ ψ {v} hClζ hψs hψ0
  have key : ∀ y : GL (Fin f.n) (v.adicCompletion k), ip (fun g => ψ (g * finitePlaceEmbedding v y)) ζ = 0 := by
    intro y
    have hCly : InCuspidalClass f fun g => ψ (g * finitePlaceEmbedding v y) := hclX k f ψ (finitePlaceEmbedding v y) hClψ
    obtain ⟨-, -, M, -, hLev⟩ := hCly
    obtain ⟨ht0, hLj⟩ := GeneralLinearForms.Proofs₂.EigenfunctionalExtension.level (v := v) C hLev
    obtain ⟨ι, _, hne, τ, d, hτ, hIwφ⟩ := hrepX k v f.n t ξ (fun g => ψ (g * finitePlaceEmbedding v y)) _ hCh ht0 hLj
    set χ : ι → ℂ := fun c => ((∏ a : Fin f.n, ξ a (d c a) : ℂˣ) : ℂ) with hχ
    have hχ1 : ∀ c, ‖χ c‖ = 1 := by
      intro c
      simp only [hχ, Units.coe_prod, norm_prod]
      exact Finset.prod_eq_one fun a _ => hCh.2.2.2 a _ ((hτ c).2.1 a).2
    have hχc : ∀ c, conj (χ c) * χ c = 1 := fun c => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ1 c]; simp
    set m' : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ := ∑ c : ι, conj (χ c) • m.mapDomain fun x => τ c * y * x with hm'
    have hsum : ∀ (Φ : GL (Fin f.n) (v.adicCompletion k) → ℂ), m'.sum (fun x a => a * Φ x) = ∑ c : ι, conj (χ c) * m.sum fun x a => a * Φ (τ c * y * x) := by
      intro Φ
      rw [hm', ← Finsupp.sum_finset_sum_index (fun x => by ring) (fun x a b => by ring)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finsupp.sum_smul_index (fun x => by ring), Finsupp.sum_mapDomain_index (fun x => by ring) (fun x a b => by ring), Finsupp.mul_sum]
      exact Finsupp.sum_congr fun x _ => by ring
    have hφy : (fun g => m'.sum fun x a => a * ζ (g * finitePlaceEmbedding v x)) = fun g => ∑ c : ι, conj (χ c) * ψ (g * finitePlaceEmbedding v (τ c) * finitePlaceEmbedding v y) := by
      funext g
      rw [hsum fun x => ζ (g * finitePlaceEmbedding v x)]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      refine Finsupp.sum_congr fun x _ => ?_
      rw [map_mul, map_mul]; simp only [mul_assoc]
    have h1 := hfix m' (by rw [hφy]; exact hIwφ)
    rw [hsum F, Finset.sum_eq_zero (fun c _ => by rw [hm (τ c * y), mul_zero]), hφy] at h1
    have h2 : ip (fun g => ∑ c : ι, conj (χ c) * ψ (g * finitePlaceEmbedding v (τ c) * finitePlaceEmbedding v y)) ζ = ∑ c : ι, ip (fun g => conj (χ c) * ψ (g * finitePlaceEmbedding v (τ c) * finitePlaceEmbedding v y)) ζ :=
      GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey.formInner_sum_left_of_integrable Finset.univ _ ζ fun c _ => by
        have := ((hipT k f _ ζ (hclX k f ψ (finitePlaceEmbedding v y) hClψ) hClζ).1 (finitePlaceEmbedding v (τ c))).const_mul (conj (χ c))
        refine this.congr (Eventually.of_forall fun g => ?_)
        simp only; ring
    have h3 : ∀ c : ι, ip (fun g => conj (χ c) * ψ (g * finitePlaceEmbedding v (τ c) * finitePlaceEmbedding v y)) ζ = ip (fun g => ψ (g * finitePlaceEmbedding v y)) ζ := by
      intro c
      rw [formInner_const_mul_left, (hipT k f _ ζ (hclX k f ψ (finitePlaceEmbedding v y) hClψ) hClζ).2.1 (finitePlaceEmbedding v (τ c))]
      have e5 : (fun g => ζ (g * (finitePlaceEmbedding v (τ c))⁻¹)) = fun g => conj (χ c) * ζ g := by
        funext g
        have e6 := hIwζ (τ c) (hτ c).1 (d c) (fun a => ((hτ c).2.1 a).1) (hτ c).2.2 (g * (finitePlaceEmbedding v (τ c))⁻¹)
        rw [inv_mul_cancel_right] at e6
        rw [e6, ← mul_assoc, hχc c, one_mul]
      rw [e5, formInner_const_mul_right, Complex.conj_conj, ← mul_assoc, hχc c, one_mul]
    rw [h2, Finset.sum_congr rfl fun c _ => h3 c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have hcard : ((Fintype.card ι : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_zero.mp h1.symm).resolve_left hcard
  apply (hipT k f ψ ψ hClψ hClψ).2.2
  have e1 : ip ψ ψ = ∑ x ∈ m.support, ip (fun g => m x * ζ (g * finitePlaceEmbedding v x)) ψ :=
    GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey.formInner_sum_left_of_integrable m.support (fun x g => m x * ζ (g * finitePlaceEmbedding v x)) ψ fun x _ => by
      have := ((hipT k f ζ ψ hClζ hClψ).1 (finitePlaceEmbedding v x)).const_mul (m x)
      refine this.congr (Eventually.of_forall fun g => ?_)
      simp only; ring
  rw [e1]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [formInner_const_mul_left, (hipT k f ζ ψ hClζ hClψ).2.1 (finitePlaceEmbedding v x), formInner_swap_eq_conj, ← map_inv, key x⁻¹]; simp

end GeneralLinearForms.Proofs₂.RamifiedPrincipalSeriesEmbedding
