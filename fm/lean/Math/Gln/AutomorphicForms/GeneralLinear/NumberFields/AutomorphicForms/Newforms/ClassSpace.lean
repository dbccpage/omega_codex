import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF ex0 muM)
open GeneralLinearForms.LocalZetaFunction (LocalMatrixIntegral restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong HasScalarZetaCoefficients Rep aJ Au)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
namespace Base
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {f : Form k}

theorem omega {φ ψ ω ω'} (hφ : InCuspidalClass f φ) (hψ : InCuspidalClass f ψ) (a : Au ω φ) (a' : Au ω' ψ) (n' : ∀ z, ‖ω' z‖ = 1) : ω = ω' := by
  obtain ⟨x, hx⟩ := s_ClassAdmissibility_St_no k f φ ψ hφ hψ
  have T := (s_ClassAdmissibility_St_ipT k f φ ψ hφ hψ).2.1
  funext z
  have c := FiniteTemperedness_ptF.scalar_mul_comm_gl₂ (n := f.n) z
  have e1 : GodementJacquet.ip (fun g => φ (g * (x * blockScalarDiagonal f.n z))) ψ = ω z * GodementJacquet.ip (fun g => φ (g * x)) ψ := by
    have : ∀ g, φ (g * (x * blockScalarDiagonal f.n z)) = ω z * φ (g * x) := fun g => by rw [← mul_assoc, ← c, a.2.2]
    simp only [GodementJacquet.ip, ← integral_const_mul, this, mul_assoc]
  have u : conj (ω' z) * ω' z = 1 := by rw [conj_mul', n']; simp
  have e2 : ∀ g, conj (ψ (g * (x * blockScalarDiagonal f.n z)⁻¹)) = ω' z * conj (ψ (g * x⁻¹)) := fun g => by
    have := a'.2.2 z (g * (x * blockScalarDiagonal f.n z)⁻¹)
    rw [c, ← c x, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_right] at this
    rw [this, map_mul, ← c x, _root_.mul_inv_rev]
    linear_combination -conj (ψ (g * (x⁻¹ * (blockScalarDiagonal f.n z)⁻¹))) * u
  rw [T, T] at e1
  rw [T] at hx
  refine mul_right_cancel₀ hx (e1.symm.trans ?_)
  simp only [GodementJacquet.ip, e2, ← integral_const_mul, mul_left_comm]

theorem au (hf : Eigen f) : ∃ ω : (Ad k)ˣ → ℂ, (∀ z, ‖ω z‖ = 1) ∧ ∀ φ, φ = 0 ∨ InCuspidalClass f φ → Au ω φ := by
  obtain ⟨ψ, hψ⟩ := s_LocalZetaFunction_eigenformClassNonempty k f hf
  obtain ⟨ω, n, a⟩ := s_LocalZetaFunction_St_cau k f ψ ∅ hψ
  refine ⟨ω, n, ?_⟩
  rintro φ (rfl | hφ)
  · exact a 0 (zero_mem _)
  obtain ⟨ω', -, a'⟩ := s_LocalZetaFunction_St_cau k f φ ∅ hφ
  have s := @LocalLevelBoundSimpleVector.self_mem_translateSpan₃
  exact omega hφ hψ (a' _ (s _ _)) (a _ (s _ _)) n ▸ a' _ (s _ _)

theorem add (hf : Eigen f) {φ ψ} (hφ : InCuspidalClass f φ) (hψ : InCuspidalClass f ψ) (h0 : φ + ψ ≠ 0) : InCuspidalClass f (φ + ψ) := by
  obtain ⟨ω, -, a⟩ := au hf
  obtain ⟨⟨c, C, b⟩, iv, z⟩ := a φ (.inr hφ)
  obtain ⟨⟨c', C', b'⟩, iv', z'⟩ := a ψ (.inr hψ)
  obtain ⟨h, s, M, -, l⟩ := hφ
  obtain ⟨h', s', M', -, l'⟩ := hψ
  have cusp := adelicAnalysis_cusp_holds k f.n
  obtain ⟨S, N, -, hN, le, -⟩ := s_LocalZetaFunction_St_mod k ∅ M M'
  refine ⟨(cusp _).2 (c.add c') ⟨fun γ g hγ => by rw [Pi.add_apply, iv γ g hγ, iv' γ g hγ, Pi.add_apply], fun i hi hn g => ?_⟩
    (fun x => ⟨ω x, fun g => by rw [Pi.add_apply, z, z', Pi.add_apply, mul_add]⟩) ⟨C + C', fun g => norm_add_le_of_le (b g) (b' g)⟩ h0, ?_,
    N, ⟨hN.1, hN.2.1, fun v hv => (hv trivial).elim⟩, fun y g hy => ?_⟩
  · have A := (adelicAnalysis_average_holds k (Blk f.n i)).int
    have u := (ClassClosureUnderAction.uni_cont (k := k) (n := f.n) i).mul (continuous_const (y := g))
    have := integral_add (A _ (c.comp u)) (A _ (c'.comp u))
    exact this.trans (by
      have e := ((cusp _).1 h).2 i hi hn g
      have e' := ((cusp _).1 h').2 i hi hn g
      exact (congrArg₂ (· + ·) e e').trans (add_zero _))
  · filter_upwards [s, s'] with v ⟨x, h1, h2⟩ ⟨x', h1', h2'⟩
    obtain rfl := satake_parameters_unique k v _ _ x x' f.cusp.ne h1 h1'
    refine ⟨x, h1, h1.1, fun κ hκ g => congrArg₂ (· + ·) (h2.2.1 κ hκ g) (h2'.2.1 κ hκ g), fun ϖ hϖ i hi g => ?_⟩
    refine (finsum_mem_add_distrib (ClassClosureUnderAction.orbit_fin symmetric_functions_aux_one v i ϖ hϖ hi)).trans ?_
    exact (congrArg₂ (· + ·) (h2.2.2 ϖ hϖ i hi g) (h2'.2.2 ϖ hϖ i hi g)).trans (mul_add ..).symm
  · exact congrArg₂ (· + ·) (l y g ⟨hy.1, hy.2.1, fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans (le v).1⟩⟩)
      (l' y g ⟨hy.1, hy.2.1, fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans (le v).2⟩⟩)

variable {m : ℕ} (F : CuspEigenformOfRank k m)

theorem V_of_mem_spn {S φ ψ} (h : F.V φ) (hψ : ψ ∈ spn S φ) : F.V ψ := by
  by_cases z : ψ = 0
  · exact .inl z
  rcases h with rfl | h
  · obtain ⟨μ, -, rfl⟩ := LocalZetaClassSpan.exists_act_eq_of_mem_translateSpan S _ _ hψ
    exact .inl (by funext g; simp [act])
  exact .inr (s_LocalZetaFunction_classClosedUnderSpan k F.f φ ψ S h hψ z)

def sp : Submodule ℂ (G k (m + 1) → ℂ) where
  carrier := {φ | F.V φ}
  zero_mem' := .inl rfl
  smul_mem' c φ h := V_of_mem_spn F h (Submodule.smul_mem _ c (LocalLevelBoundSimpleVector.self_mem_translateSpan₃ ∅ φ))
  add_mem' := by
    rintro φ ψ (rfl | h) h'
    · rwa [zero_add]
    rcases h' with rfl | h'
    · rw [add_zero]; exact .inr h
    exact (em _).imp_right (add F.eigen h h')

theorem R_mem_spn {v : Pl k} {φ ψ : G k (m + 1) → ℂ} (h : ψ ∈ spn {v} φ) (x) : R v x ψ ∈ spn {v} φ :=
  LocalLevelBoundSimpleVector.translate_mem_translateSpan₃ h (RecurrencesAndSeparation_Lib_co.on_jFin (adelicAnalysis_aux_three_holds k _) v x)

theorem stable (v : Pl k) : F.Stable v (sp F) := fun φ h => ⟨h, fun x => V_of_mem_spn F h (R_mem_spn (LocalLevelBoundSimpleVector.self_mem_translateSpan₃ _ φ) x)⟩

theorem ne : ∃ φ, φ ≠ 0 ∧ F.V φ := let ⟨φ, h⟩ := s_LocalZetaFunction_eigenformClassNonempty k F.f F.eigen; ⟨φ, h.1.ne, .inr h⟩

theorem q1 (v : Pl k) : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds k).1 v)

theorem pow {v : Pl k} {ϖ} (h : Unif v ϖ) (l : ℕ) : ‖ϖ.val ^ l‖ = (q v ^ l)⁻¹ := by
  rw [norm_pow, (((adelic_analysis_basis_statement k).nrm v _).2.1 1).1 h, _root_.zpow_neg_one, inv_pow]

theorem loc (v : Pl k) : Nonempty (Loc F v) := by
  obtain ⟨μ, hμ⟩ := (s_GodementJacquet_St_lcF k v).2.1
  obtain ⟨c, hc⟩ := s_RecurrencesAndSeparation_existsUnramifiedAdditiveCharacter k v
  obtain ⟨x, hx⟩ := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective k v (WithZero.exp (-1))
  obtain ⟨ϖ, u⟩ : ∃ ϖ, Unif v ϖ := ⟨.mk0 x fun z => WithZero.exp_ne_zero (by rw [← hx, z, map_zero]), hx⟩
  obtain ⟨d, hd, -⟩ := LocalLevelBoundSimpleVector.chr adelic_analysis_basis_statement adelic_analysis_aux_one numberFieldPlaces_residueCard_holds s_LocalZetaFunction_St_chr hc u
  obtain ⟨g, P, Q, β, C, j, h1, h2, -, h3, h4, h5, h6⟩ := s_SelbergMembership_St_loc k v μ F.f F.eigen
  refine ⟨μ, hμ, _, u, c, hc, d, (ϖ ^ d)⁻¹, ⟨?_, by rwa [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]⟩, β, -j - (m + 1) * d, C, h5, ⟨h3, fun z hz => ⟨(h4 z hz).1, ?_⟩⟩, g, P, Q, h1, h2, fun X hX => ?_⟩
  · rw [Units.val_inv_eq_inv_val, norm_inv, Units.val_pow_eq_pow_val, pow u, inv_inv]
  · have := s_WhittakerRays_St_half k v F.f z (h4 z hz)
    have z0 := norm_pos_iff.2 (h4 z hz).1
    rw [ht, div_lt_iff₀ (Real.log_pos (q1 v))] at this
    rw [← Real.log_lt_log_iff (by positivity) (one_pos.trans (q1 v)), Real.log_pow]
    push_cast; linarith
  · rw [h6 X hX, refl]; congr 4; ring

end Base

theorem s_space : St_space := fun _ _ _ _ _ F => ⟨Base.loc F, Base.sp F, let ⟨φ, h, h'⟩ := Base.ne F; (Submodule.ne_bot_iff _).2 ⟨φ, h', h⟩, Base.stable F, fun _ => .rfl⟩

end GeneralLinearForms.Newforms
