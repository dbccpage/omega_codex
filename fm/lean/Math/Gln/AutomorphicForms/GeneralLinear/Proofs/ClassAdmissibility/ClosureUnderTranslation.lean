import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.ClosureUnderAction
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.ZetaIntegral.Main
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.TwistsTranslateSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.ClassClosureUnderTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.ClassClosureUnderAction GeneralLinearForms.Proofs₂.LocalZetaIntegral

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem lvl_tr (C : AdelicGLComponentProperties k n) (M₀ : (Ad k)ˣ) (x : G k n) : ∃ M, IsModulus₂ Set.univ M ∧ ∀ F : G k n → ℂ, Lev Set.univ M₀ F → Lev Set.univ M fun g => F (g * x) := by
  have hN := C.opn 1 M₀ one_pos
  have c : Continuous fun κ : G k n => x⁻¹ * κ * x := (continuous_const.mul continuous_id).mul continuous_const
  have hU : {κ : G k n | x⁻¹ * κ * x ∈ {z : G k n | Near Set.univ 1 M₀ z}} ∈ 𝓝 (1 : G k n) := c.continuousAt.preimage_mem_nhds (by simpa using hN)
  obtain ⟨ε₁, M, hε, hM, h⟩ := C.nhd' _ hU
  refine ⟨M, hM, fun F hF κ g hκ => ?_⟩
  have m : Near Set.univ 1 M₀ (x⁻¹ * κ * x) := h κ ⟨hκ.1.trans hε.le, hκ.2⟩
  have z : Near Set.univ 0 M₀ (x⁻¹ * κ * x) := by
    refine ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, m.2.2⟩
    rw [map_mul, map_mul, infinitePart_eq_one_of_near_zero hκ, mul_one, map_inv, inv_mul_cancel]; simp
  have := hF _ (g * x) z
  beta_reduce
  rw [← this]
  congr 1
  group

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → SymmetricFunctions.St_cos → SmoothVectors₃.LevelEigenspaceClosed → GodementJacquet.TranslateSpanCuspForm → ClassRightTranslate := by
  intro _ hc _ _ _ _ cusp _ _ _ _ _ _ k _ _ _ _ f φ x hCl
  have C := hc k f.n
  obtain ⟨hcf, hsame, M₀, hM₀, hL₀⟩ := id hCl
  have cu := (cusp k f.n _).1 hcf
  have cf : IsCuspForm fun g => φ (g * x) := by
    refine (cusp k f.n _).2 (hcf.cont.comp (continuous_id.mul continuous_const)) ⟨fun γ g hγ => ?_, fun i hi hn g => ?_⟩ (fun z => ?_) (hcf.bdd.imp fun B hB g => hB _) fun e => hcf.ne ?_
    · beta_reduce; rw [mul_assoc]; exact cu.1 γ _ hγ
    · have := cu.2 i hi hn (g * x)
      simpa only [mul_assoc] using this
    · obtain ⟨c, hc'⟩ := hcf.cen z
      exact ⟨c, fun g => by beta_reduce; rw [mul_assoc]; exact hc' _⟩
    · funext g
      have := congrFun e (g * x⁻¹)
      simpa using this
  obtain ⟨M, hM, hL⟩ := lvl_tr C M₀ x
  refine ⟨cf, ?_, M, hM, hL _ hL₀⟩
  filter_upwards [hsame, C.ae x] with v ⟨a, h1, h2⟩ hv
  refine ⟨a, h1, ?_⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = x * (finitePlaceEmbedding v (gv v x))⁻¹ := ⟨_, rfl⟩
  have xv : gv v x' = 1 := by rw [hx', map_mul, map_inv, (C.jF v _).2.1, mul_inv_cancel]
  have e : (fun g => φ (g * x)) = fun g => φ (g * x') := by
    funext g
    have : x = x' * finitePlaceEmbedding v (gv v x) := by rw [hx', inv_mul_cancel_right]
    conv_lhs => rw [this]
    rw [← mul_assoc]
    exact h2.2.1 _ hv _
  show Sat v (fun g => φ (g * x)) a
  rw [e]
  refine ⟨h2.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · beta_reduce
    rw [mul_assoc, ← comm_v C xv, ← mul_assoc]
    exact h2.2.1 κ hκ _
  · have := h2.2.2 ϖ hϖ i hi (g * x')
    beta_reduce
    rw [← this]
    unfold hecke
    refine finsum_mem_congr rfl fun h _ => ?_
    beta_reduce
    rw [mul_assoc g, ← comm_v C xv, ← mul_assoc]

end GeneralLinearForms.Proofs₂.ClassClosureUnderTranslation
