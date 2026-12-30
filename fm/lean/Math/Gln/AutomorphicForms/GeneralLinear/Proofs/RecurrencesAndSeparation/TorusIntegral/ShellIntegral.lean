import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.TorusIntegral.ShellSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.GodementJacquet.TateLocalIntegral (Ctx ScaleCoordinate int_D norm_eq_of_norm_sub_lt₅)
open GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds (IsUniformlyLocallyConstantBounded uniformlyLocallyConstant_of_aux isLocallyConstant_and_hasCompactSupport_of_ul)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
open GeneralLinearForms.GodementJacquet.TateLocalIntegral (Da_apply_self Da_apply_of_ne)
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc

theorem Lj_translate_left {t : v.adicCompletion k} {Λ : GL (Fin n) (v.adicCompletion k) → ℂ} (hΛ : HasLevelAlong v (MonoidHom.id _) t Λ) (g : GL (Fin n) (v.adicCompletion k)) :
    HasLevelAlong v (MonoidHom.id _) t fun y => Λ (g * y) := fun κ hκ x => by
  have := hΛ κ hκ (g * x)
  rwa [mul_assoc] at this

theorem x_lt (hq : 1 < q v) (hn : 0 < n) {s : ℂ} (hs : ((n : ℝ) + 1) / 2 < s.re) : ‖qs v s‖ * ‖((√(q v) : ℝ) : ℂ)‖ ^ (n - 1) < 1 := by
  have hl : 0 < Real.log (q v) := Real.log_pos hq
  rw [normCpow_eq_exp hq, sq_exp hq, ← norm_pow, ← Complex.exp_nat_mul, ← norm_mul, ← Complex.exp_add, Complex.norm_exp]
  refine Real.exp_lt_one_iff.2 ?_
  have e : (-(Real.log (q v) : ℂ) * s + ((n - 1 : ℕ) : ℂ) * ((Real.log (q v) : ℂ) / 2)).re = -Real.log (q v) * s.re + ((n : ℝ) - 1) * (Real.log (q v) / 2) := by
    rw [Nat.cast_sub hn]
    simp
  rw [e]
  nlinarith [mul_pos hl (sub_pos.2 hs)]

theorem summable_shell_series (hq : 1 < q v) (hn : 0 < n) {s : ℂ} (hs : ((n : ℝ) + 1) / 2 < s.re) (ϖ : (v.adicCompletion k)ˣ) (ν : GL (Fin n) (v.adicCompletion k) →₀ ℂ)
    {Λ : GL (Fin n) (v.adicCompletion k) → ℂ} {B : ℝ} (hB : ∀ g, ‖Λ g‖ ≤ B) : Summable fun j : ℕ => qs v s ^ j * (√(q v) ^ (j * (n - 1)) * act ν Λ (blockScalarDiagonal 1 (ϖ ^ j))) := by
  refine Summable.of_norm_bounded (g := fun j : ℕ => (‖qs v s‖ * ‖((√(q v) : ℝ) : ℂ)‖ ^ (n - 1)) ^ j * ((∑ y ∈ ν.support, ‖ν y‖) * B))
    ((summable_geometric_of_lt_one (by positivity) (x_lt hq hn hs)).mul_right _) fun j => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_mul', mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (act_le ν hB _) (by positivity)

theorem shellIntegral_invariant [ProperSpace (v.adicCompletion k)] {μ : Measure (v.adicCompletion k)} [SigmaFinite μ] {ϖ : v.adicCompletion k} {ρ : ℝ} (hc : Ctx μ ϖ ρ) (Bs : AdeleComponentProperties k)
    {i0 : Fin n} (h0 : i0.val = 0) (θ : (Fin n → v.adicCompletion k) → ℂ) (Λ : GL (Fin n) (v.adicCompletion k) → ℂ) (s : ℂ) (g : GL (Fin n) (v.adicCompletion k))
    {u : (v.adicCompletion k)ˣ} (hu : Valued.v u.val = 1) :
    ∫ d, dL (fun y => Λ (g * blockScalarDiagonal 1 u * y)) d * th2 θ i0 d * fac s d ∂(Measure.pi fun _ => μ) = ∫ d, dL (fun y => Λ (g * y)) d * th2 θ i0 d * fac s d ∂(Measure.pi fun _ => μ) := by
  have nu := norm_unit Bs hu
  have h := int_D hc i0 u.ne_zero fun d => dL (fun y => Λ (g * y)) d * th2 θ i0 d * fac s d
  rw [nu, inv_one, Complex.ofReal_one, one_mul] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun d => ?_)
  show _ = dL (fun y => Λ (g * y)) (ScaleCoordinate i0 u.val d) * th2 θ i0 (ScaleCoordinate i0 u.val d) * fac s (ScaleCoordinate i0 u.val d)
  have e1 : ∀ i, ‖ScaleCoordinate i0 u.val d i‖ = ‖d i‖ := fun i => by
    by_cases e : i = i0
    · subst e; rw [Da_apply_self, norm_mul, nu, one_mul]
    · rw [Da_apply_of_ne e]
  rw [dL_Da_eq_dL_translate_dia _ h0, fac_congr s e1]
  unfold th2
  have e2 : Function.update (ScaleCoordinate i0 u.val d) i0 0 = Function.update d i0 0 := by
    funext b
    by_cases e : b = i0
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne e, Da_apply_of_ne e]
  rw [e1, e2]
  simp only [mul_assoc]

theorem shellIntegral_eq_sum {i0 : Fin n} {μ' : Measure (Fin n → v.adicCompletion k)} {θ' : (Fin n → v.adicCompletion k) → ℂ} {Λ : GL (Fin n) (v.adicCompletion k) → ℂ} {s : ℂ}
    {ε : GL (Fin n) (v.adicCompletion k) →₀ ℂ} (hε : ∀ (F : GL (Fin n) (v.adicCompletion k) → ℂ) g, (∀ u : (v.adicCompletion k)ˣ, Valued.v u.val = 1 → F (g * blockScalarDiagonal 1 u) = F g) → act ε F g = F g)
    (hinv : ∀ g (u : (v.adicCompletion k)ˣ), Valued.v u.val = 1 → ∫ d, dL (fun y => Λ (g * blockScalarDiagonal 1 u * y)) d * θ' d * fac s d ∂μ' = ∫ d, dL (fun y => Λ (g * y)) d * θ' d * fac s d ∂μ')
    {N : ℕ} {c : Fin N → ℂ} {w : Fin N → Fin n → (v.adicCompletion k)ˣ} (hF : ∀ g, ∫ d, dL (fun y => Λ (g * y)) d * θ' d * fac s d ∂μ' = ∑ r, c r * Λ (g * dg (w r)))
    (ϖ : (v.adicCompletion k)ˣ) (e : ℤ) (j : ℕ) :
    ∫ d, dL (fun y => Λ (blockScalarDiagonal 1 (ϖ ^ (e + j)) * y)) d * θ' d * fac s d ∂μ' = ∑ r, c r * act (ε.mapDomain fun y => blockScalarDiagonal 1 (ϖ ^ e) * y * dg (w r)) Λ (blockScalarDiagonal 1 (ϖ ^ j)) := by
  have h := hε (fun g => ∫ d, dL (fun y => Λ (g * y)) d * θ' d * fac s d ∂μ') (blockScalarDiagonal 1 (ϖ ^ (e + j))) fun u hu => hinv _ u hu
  rw [← h,
    show (fun g => ∫ d, dL (fun y => Λ (g * y)) d * θ' d * fac s d ∂μ') = fun g => ∑ r ∈ Finset.univ, c r * (fun r g => Λ (g * dg (w r))) r g from funext hF, act_lin]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  rw [act_map]
  unfold act
  refine Finsupp.sum_congr fun y _ => ?_
  have : (blockScalarDiagonal 1 (ϖ ^ (e + j)) : GL (Fin n) (v.adicCompletion k)) = blockScalarDiagonal 1 (ϖ ^ j) * blockScalarDiagonal 1 (ϖ ^ e) := by rw [← blockScalar_mul, _root_.zpow_add, zpow_natCast, mul_comm]
  rw [this]
  simp only [mul_assoc]

end GeneralLinearForms.Proofs₂.LocalTorusIntegral
