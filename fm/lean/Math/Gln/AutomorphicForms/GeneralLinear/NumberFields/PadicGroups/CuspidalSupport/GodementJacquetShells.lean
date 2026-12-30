import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.StandardJacquetStep
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.ReciprocityLaws

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.GodementJacquet (Mx ex0 muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalBijection (Irr)
open GeneralLinearForms.Pairs (Place Left IsWhittaker translates model)
open GeneralLinearForms.Pairs (extendByZero_val)
open GeneralLinearForms.Main.Top GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.GodementJacquet (TsF)
open GeneralLinearForms.WhittakerRays (TruncatedTraceCharacter₂)

namespace ShellInnerProducts
open StandardInductionStep
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {m : ℕ} (L : Place v) {P Q P' Q' : ℂ → ℂ} {D : (Ad K)ˣ}

theorem residueCpow_add (s s' : ℂ) : qs v (s + s') = qs v s * qs v s' := by simp only [EpsilonFactors₂.Loc.residueCpow_eq_exp, ← exp_add]; congr 1; ring
theorem qs_neg_eq_inv (s : ℂ) : qs v (-s) = (qs v s)⁻¹ := by simp only [EpsilonFactors₂.Loc.residueCpow_eq_exp, ← Complex.exp_neg, mul_neg]
theorem shift_mem (h : P ∈ laurent v) (x : ℂ) : (fun s => P (s + x)) ∈ laurent v := by
  refine Submodule.span_le (p := (laurent v).comap (LinearMap.funLeft ℂ ℂ (· + x))).2 ?_ h
  rintro _ ⟨j, rfl⟩
  show (fun s => qs v (s + x) ^ j) ∈ laurent v
  simpa only [← mul_zpow, ← residueCpow_add, add_comm] using Pairs.FactorsLeaf.zp (v := v) (qs v x ^ j) j
theorem epsilon_mem (Y : RealIsobaricSum K) (D) : Pairs.epsilon Y D v ∈ laurent v := by
  obtain ⟨j, hj⟩ := Pairs.norm_zpow (Units.mk0 _ (Coeffs.localComponent_idele_ne_zero (v := v) D))
  have q0 : 0 < q v := one_pos.trans Pairs.one_lt_q
  convert Pairs.FactorsLeaf.zp (v := v) (EpsilonFactors₂.root Y v * qs v (-(1 / 2)) ^ (EpsilonFactors₂.cond Y v + j * Y.rank)) (EpsilonFactors₂.cond Y v + j * Y.rank) using 2 with s
  rw [Pairs.epsilon, show ‖pv v D.val‖ = _ from hj, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ q0.ne', sub_eq_add_neg, cpow_add _ _ (ofReal_ne_zero.2 (zpow_ne_zero _ q0.ne')),
    ← EpsilonFactors₂.Loc.cpow_neg_eq_residueCpow_zpow, ← EpsilonFactors₂.Loc.cpow_neg_eq_residueCpow_zpow, neg_neg, mul_assoc]
theorem numer_mem (Y : RealIsobaricSum K) (D x) : numer v D Y x ∈ laurent v := shift_mem ((s_laurent K v).mul _ (epsilon_mem Y D) _ ((s_laurent K v).euler _).1) x
theorem denom_mem (Y : RealIsobaricSum K) (x) : denom v Y x ∈ laurent v := shift_mem ((s_laurent K v).euler _).2 x
theorem eul_flip (β : Multiset ℂ) (s : ℂ) : eulerFactorPolynomial (β.map conj) (qs v (1 - s)) = EpsilonFactors₂.eul' v β (qs v s) := by
  rw [EpsilonFactors₂.Loc.eul'_eq, qs, qs, neg_sub, cpow_sub _ _ (EpsilonFactors₂.Loc.q0 v), cpow_neg, inv_inv, cpow_one, div_eq_inv_mul]
theorem cross (hP : P ∈ laurent v) (hQ : Q ∈ laurent v) (hP' : P' ∈ laurent v) (hQ' : Q' ∈ laurent v) {a : ℤ → ℂ} {z : ℂ} (z0 : z ≠ 0)
    (h : ∀ k, times v P a k = coeff v Q k * z) (h' : ∀ k, times v P' a k = coeff v Q' k * z) : P * Q' = Q * P' := by
  have : coeff v (P * Q') = coeff v (P' * Q) := Finsupp.ext fun k => mul_right_cancel₀ z0 (by
    rw [← times_coeff hP hQ', ← times_coeff hP' hQ, ← times_mul, ← times_mul, ← funext h, ← funext h', times_comm hP hP'])
  funext s
  rw [SeriesExpansions.expands ((s_laurent K v).mul _ hP _ hQ') s, this, ← SeriesExpansions.expands ((s_laurent K v).mul _ hP' _ hQ) s, mul_comm]

theorem absDet_eq_residueCpow_zpow_degree (h : GLv v m) (x : ℝ) : absDet h x = qs v x ^ degree h := by
  rw [absDet_eq, ← EpsilonFactors₂.Loc.cpow_neg_eq_residueCpow_zpow, ← ofReal_neg, ← ofReal_cpow (zpow_pos (one_pos.trans Pairs.one_lt_q) _).le, ← Real.rpow_intCast, ← Real.rpow_mul (one_pos.trans Pairs.one_lt_q).le, mul_neg]
variable {L} (std : IsStandard L.μ L.ψ)
include std
theorem shellInt_eq (r x : ℝ) (c : GLv v m → ℂ) (e : ℤ) : shellInt L r (fun h => absDet h x * c h) e = qe v m x e * shell L.μ (star (TruncatedTraceCharacter₂ v m r)) c e := by
  rw [shell, LocalMatrixIntegral, ← integral_const_mul, shellInt]
  congr 1 with y
  obtain u | ⟨g, rfl⟩ := cases y
  · simp [term, base, extendByZero_eq_zero_of_not_isUnit _ u]
  simp only [term, base, restrictToDetValuation, ← (ord_iff (WeightedShifting.det_mx_ne_zero g) e).1, extendByZero_val, TruncatedTraceCharacter₂, Pi.star_apply, ← std.1, AddChar.map_neg_eq_inv, inv_eq_conj (L.self.norm _)]
  split_ifs with a b <;> try simp; done
  have : qe v m x e = absDet g x * absDet g (-((m : ℝ) + 1) / 2) := by
    rw [← absDet_add, absDet_eq_residueCpow_zpow_degree, show degree g = e from a, qe, EpsilonFactors₂.Loc.residueCpow_eq_exp, ← exp_int_mul]; congr 1; push_cast; ring
  rw [this, one_mul]
  simp only [absDet, Equiv.apply_symm_apply, MonoidHom.id_apply, RCLike.star_def]; ring

variable (hD : IsDif D) {ρ : (kv v)ˣ} (hρ : ‖(L.δ / ρ).val‖ < 1)
include hD
theorem radius (ρ : (kv v)ˣ) : ‖ρ.val‖ = ‖pv v D.val‖ / ‖(L.δ / ρ).val‖ := by simp [← L.norm_δ std hD]
include hρ
theorem test : star (TruncatedTraceCharacter₂ v m ‖ρ.val‖) ∈ TsF (kv v) m := have := Factor.truncatedChar_mem_testFunction (n := m) hD (L.δ / ρ).ne_zero hρ
  radius std hD ρ ▸ ⟨this.1.comp star, this.2.comp_left (star_zero _)⟩
theorem dual_side {c : GLv v m → ℂ} (hc : IsCongruenceRightInvariant v (L.δ / ρ).val c) (s : ℂ) : ∫ y, integrand (transform L.μ (star (TruncatedTraceCharacter₂ v m ‖ρ.val‖))) (fun h => c h⁻¹) s y ∂muM L.μ m m = c 1 := by
  have := L.self.haar
  have F := (s_fourier K v L.μ m D _ hD (L.δ / ρ).ne_zero hρ).large
  rw [← radius std hD] at F
  have T : transform L.μ (star (TruncatedTraceCharacter₂ v m ‖ρ.val‖)) = ConjTransposeFourierTransform v L.μ (TruncatedTraceCharacter₂ v m ‖ρ.val‖) := funext fun y => by simp [transform, ConjTransposeFourierTransform, LocalMatrixFourierTransform₂, ← integral_conj, trace, mul_apply]
  have this (y) : integrand (transform L.μ (star (TruncatedTraceCharacter₂ v m ‖ρ.val‖))) (fun h => c h⁻¹) s y = c 1 * ballVolume L.μ m ‖ρ.val‖ * BallIndicator v (L.δ / ρ).val (of.symm 1) y := by
    simp only [T, F, integrand, BallIndicator]
    split_ifs with h
    · obtain ⟨k, hk, e⟩ := Pairs.exists_Kl hρ (x := of y) fun i j => (norm_entry _ i j).trans h
      obtain rfl : y = of.symm k.val := e.symm
      simp [extendByZero_val, (Pairs.mem_integralGL_iff_norm_det_eq_one.1 hk.1).2, ← Pairs.smoothOfLevel_iff.1 hc _ hk k⁻¹]
    · simp
  have b := L.self.ball 1
  simp only [Units.val_one, norm_one] at b
  simp only [this, integral_const_mul, Fourier.vol L.μ hD (L.δ / ρ).ne_zero, ballVolume, b, mul_assoc, ← ofReal_mul, ← mul_pow, mul_one_div, volume_dual L ρ]
  simp

omit hρ
theorem inverts (E : EpsilonFactors K) {f : Form K} {x} {τ : Irr v f.n} (h : IsShift f x τ) (y : τ.V) : ∀ᶠ r : ℝ in atTop, ∀ (l : Module.Dual ℂ τ.V) k,
    times v (numer v D (single f) x) (shellInt L r fun h => l (τ.ρ h y)) k = coeff v (denom v (single f) x) k * l y := by
  obtain ⟨π, i, c, h⟩ := h
  have := L.self.haar
  have M := (s_model K _ _ _ _ _ c).2
  have C := s_coeffs K (s_model K) _ _ _ _ _ c
  obtain ⟨b, -, hb⟩ := C.form
  obtain ⟨t, t0, t1, ht⟩ := exists_level ⟨⟨τ.V, π, M.adm⟩, τ.pos, c.irr⟩ y
  filter_upwards [exists_radius L (‖L.δ.val‖ / ‖t‖)] with r ⟨ρ, hρ, R⟩
  replace hρ : ‖(L.δ / ρ).val‖ ≤ ‖t‖ := by rwa [Units.val_div_eq_div_val, norm_div, div_le_comm₀ (by simp) (by simpa)]
  have T := test (m := f.n) std hD (hρ.trans_lt t1)
  choose ν _ hν using fun e => s_LocalZetaFunction_truncatedOperatorFiniteSum K v f.n L.μ t e t0 _ T
  have S (l : Module.Dual ℂ τ.V) : (shellInt L r fun h => l (τ.ρ h y)) = fun e => qe v f.n x e * shell L.μ (star (TruncatedTraceCharacter₂ v f.n ‖ρ.val‖)) (fun h => l (π h y)) e := by
    simp only [R, h, LinearMap.smul_apply, map_smul, smul_eq_mul, ← shellInt_eq std]
  have V (l : Module.Dual ℂ τ.V) (k) : times v (numer v D (single f) x) (shellInt L r fun h => l (τ.ρ h y)) k =
      l (times v (numer v D (single f) x) (fun e => qe v f.n x e • (ν e).sum fun g a => a • π g y) k) := by
    simp only [S, times_map, shell, hν _ _ (MonoidHom.id _) (fun h => l (π h y)) (Pairs.smoothOfLevel_iff.1 (ht l)), map_smul, map_finsuppSum, smul_eq_mul, one_mul, MonoidHom.id_apply]
  intro l k
  rw [V, ← smul_eq_mul, ← map_smul]
  refine congrArg l (Coeffs.eq_of_forall_inner_eq b fun z => ?_)
  obtain ⟨l, hl⟩ := Coeffs.lin b z
  rw [← b.conj_inner_symm, ← b.conj_inner_symm _ z, ← hl, ← hl, ← V, S]
  have m : (fun h => l (π h y)) ∈ coeffs π := ⟨y, l, (Coeffs.riesz M b hb l).2 ⟨z, hl⟩, rfl⟩
  obtain ⟨F, F', a, a', e⟩ := (E f v _ π i c (EpsilonFactors₂.epsilonExponentAndRootNumber v f).1 (EpsilonFactors₂.epsilonExponentAndRootNumber v f).2).2 rfl L.μ D hD _ T _ m
  have A := s_laurent K v
  obtain rfl := A.same _ _ a'.1 _ ((laurent v).smul_mem (l y) (A.euler ((Local.lr (FunctorialLifts₂.sat f) v).map conj)).1) fun s hs => by
    rw [(a'.2 s hs.le).2, dual_side std hD (hρ.trans_lt t1) (Pairs.smoothOfLevel_mono (ht l) hρ), mul_comm]; simp
  have o : overSelfDual L.μ D f.n = 1 := by simpa [overSelfDual, ← L.norm_δ std hD] using congrArg (fun r => (r * √‖L.δ.val‖) ^ (f.n * f.n)) (L.self.ball 1)
  have d := denom_mem (v := v) (single f) x
  rw [SeriesExpansions.times_eq (numer_mem _ _ _) ((laurent v).smul_mem (l y) d) _ ((f.n + 1) / 2 - x) fun s hs => ?_,
    ← ((s_series v _ ((laurent v).smul_mem (l y) d)).1 (l y • coeff v (denom v (single f) x))).1 fun s => ?_]
  · simp [mul_comm]
  · rw [Pi.smul_apply, SeriesExpansions.expands d s, Finsupp.sum_smul_index' (by simp)]
    simp [Finsupp.mul_sum, mul_assoc]
  obtain ⟨y', z', e'⟩ := (C.mem _).1 m
  have hs' : ((f.n : ℝ) + 1) / 2 ≤ (s + x).re := by simp [hs]
  refine ⟨_, by simpa only [Series.shellWeight_eq_mul_residueCpow_zpow (s + x), Series.shellWeight_eq_mul_residueCpow_zpow x, residueCpow_add, mul_zpow, mul_comm, mul_left_comm, mul_assoc] using (Series.ser L.μ T (e' ▸ C.bounded y' z')).2 _ hs', ?_⟩
  have := e (s + x)
  rw [(a.2 _ hs').2, o] at this
  simpa [numer, denom, Pairs.epsilon, eul_flip, mul_assoc, show systemOf (single f) = FunctorialLifts₂.sat f from Fin.sum_univ_one _, show EpsilonFactors₂.root (single f) v = (EpsilonFactors₂.epsilonExponentAndRootNumber v f).2 from Fin.prod_univ_one _,
    show EpsilonFactors₂.cond (single f) v = (EpsilonFactors₂.epsilonExponentAndRootNumber v f).1 from Fin.sum_univ_one _, show (single f).rank = f.n from Fin.sum_univ_one _] using this.symm
end ShellInnerProducts

end GeneralLinearForms.Deligne
