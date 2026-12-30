import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.SignTwist
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.MaassMeanValue
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.CuspidalMatrixCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
def SlotAll : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : Cusp K (Fin 2)) (u₁ u₂ : ℂ) (w : ArchimedeanGL₃ K 2 → ℂ),
  |(u₁ - u₂).re| < 1 → RankinSelbergTheory.RankinSelbergArchimedeanGL2.SphericalWhittakerFunction π (RankinSelbergTheory.RankinSelbergArchimedeanGL2.ωs u₁ u₂) w → HasComplexPlaceTorusShape w u₁ u₂
theorem besFacG' (hS : SlotAll) : MaassWhittakerBesselFactorisation := fun K _ _ π e u₁ u₂ hu hM hμ => by
  have F : FacEx := _root_.RankinSelbergTheory.WhittakerModels.facEx _root_.RankinSelbergTheory.S1.scOf
  have hW : ∃ W₀, Adm false π W₀ ∧ ∀ v, W₀ v 1 = 1 :=
    _root_.RankinSelbergTheory.CuspidalMatrixCoefficients.ex_one (b := false) (π := π) fun v => C4.ψf v ▸ (C4.gw F two_pos hu v).inv
  obtain ⟨w, W⟩ := exists_isSignTwistedWhittaker F hu hM hμ hW
  have W' : RankinSelbergTheory.RankinSelbergArchimedeanGL2.SphericalWhittakerFunction π (RankinSelbergTheory.RankinSelbergArchimedeanGL2.ωs u₁ u₂) w := ⟨W.ne, W.fac, W.cont, W.eqv, W.fixC, W.mvC, W.wk⟩
  obtain ⟨c, hc⟩ := full W (hS K π u₁ u₂ w hμ W') fun v x s hs => RankinSelbergTheory.RankinSelbergArchimedeanGL2.whittaker_mul_posScalar_complexPlace W' v x hs
  have c0 : c ≠ 0 := fun e0 => W.ne (funext fun g => by
    obtain ⟨u, t, k, x, y, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := iwasawa_archimedean_gl2 g
    rw [hc u t k x y a1 a2 a3 a4 a5 a6 a7, e0, zero_mul]; rfl)
  refine ⟨fun x => c⁻¹ * w x, ⟨continuous_const.mul W.cont, fun u t k x y a1 a2 a3 a4 a5 a6 a7 => ?_⟩, fac_c W.fac _⟩
  simp only
  rw [hc u t k x y a1 a2 a3 a4 a5 a6 a7, inv_mul_cancel_left₀ c0]
end RankinSelbergTheory.SignTwist₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.BesselFactorisation
open RankinSelbergTheory.SignTwist₂ (two_der gR gR_second_order_differential_equation realWhittakerRadial_polynomial_bound exists_realWhittakerRadial_ne_zero SlotAll aC)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels RankinSelbergTheory.RankinSelbergArchimedeanGL2
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
variable {K : Type} [Field K] [NumberField K]
theorem slot_fin' {ν : ℂ} {f f1 f2 : ℝ → ℂ} (h1 : ∀ τ, HasDerivAt f (f1 τ) τ) (h2 : ∀ τ, HasDerivAt f1 (f2 τ) τ)
    (hode : ∀ τ, 2 * f2 τ - 2 * f1 τ - 2 * ((2 * Real.pi * Real.exp τ : ℝ) : ℂ) ^ 2 * f τ = (2 * ν ^ 2 - 1 / 2) * f τ)
    {B : ℝ} (hB : ∀ τ, 0 ≤ τ → ‖f τ‖ ≤ B) : ∃ c, ∀ y, 0 < y → f (Real.log y) = c * gR ν y := by
  set F : ℝ → ℂ := fun y => f (Real.log y)
  set F1 : ℝ → ℂ := fun y => f1 (Real.log y) / y
  set F2 : ℝ → ℂ := fun y => (f2 (Real.log y) - f1 (Real.log y)) / (y : ℂ) ^ 2
  have sc : ∀ {h h' : ℝ → ℂ}, (∀ τ, HasDerivAt h (h' τ) τ) → ∀ y : ℝ, 0 < y →
      HasDerivAt (fun y => h (Real.log y)) (h' (Real.log y) / y) y := fun {h h'} d y hy => by
    have := (d (Real.log y)).scomp y (Real.hasDerivAt_log hy.ne')
    exact this.congr_deriv (by rw [Complex.real_smul]; push_cast; ring)
  have d1 : ∀ y, 0 < y → HasDerivAt F (F1 y) y := sc h1
  have d2 : ∀ y, 0 < y → HasDerivAt F1 (F2 y) y := fun y hy => by
    have y0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    have i : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
    have := (sc h2 y hy).div i y0
    refine this.congr_deriv ?_
    simp only [F2]; field_simp
  obtain ⟨a1, a2, a3⟩ := two_der d1 d2
  obtain ⟨b1, b2, b3⟩ := gR_second_order_differential_equation ν
  have eF : ∀ y : ℝ, 0 < y → (y : ℂ) ^ 2 * deriv (deriv F) y + (1 / 4 - ν ^ 2 + 2 * (Real.pi : ℂ) * ((0 : ℝ) : ℂ) * (y : ℂ) - 4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2) * F y = 0 := fun y hy => by
    have y0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    have o := hode (Real.log y)
    rw [Real.exp_log hy] at o
    rw [a3 y hy]
    have e : (y : ℂ) ^ 2 * F2 y = f2 (Real.log y) - f1 (Real.log y) := by simp only [F2]; field_simp
    rw [e]
    simp only [F]
    push_cast at o ⊢
    linear_combination (1 / 2) * o
  obtain ⟨c₁, c₂, hc, hl⟩ := LanglandsTunnell.linearDependent_of_whittaker_equation_of_moderateGrowth ν 0 F (gR ν) a1 a2 eF
    ⟨max B 0, 0, fun y hy => by rw [Real.rpow_zero, mul_one]; exact (hB _ (Real.log_nonneg hy)).trans (le_max_left _ _)⟩ b1 b2 b3 (realWhittakerRadial_polynomial_bound ν)
  obtain ⟨y₀, hy₀, hg⟩ := exists_realWhittakerRadial_ne_zero ν
  have c0 : c₁ ≠ 0 := fun e => by
    have := hl y₀ hy₀
    rw [e, zero_mul, zero_add] at this
    have c2 : c₂ = 0 := (mul_eq_zero.1 this).resolve_right hg
    exact hc (by rw [e, c2]; rfl)
  refine ⟨-c₂ / c₁, fun y hy => ?_⟩
  have := hl y hy
  simp only [F] at this
  field_simp
  linear_combination this
theorem integrable_restrict_unitary_complex {F : GL (Fin 2) ℂ → ℂ} (h : Continuous F) : Integrable (fun k : MaximalCompactGL ℂ 2 => F k.1) (hm _) := by
  have := maximalCompact_prob
  exact (h.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem int_poly (c₁ c₂ c₃ c₄ : ℂ) : ∫ k : MaximalCompactGL ℂ 2, (c₁ * ((a1 k.1 ^ 2 : ℝ) : ℂ) + c₂ * ((a1 k.1 * (mm k.1).re : ℝ) : ℂ) +
    c₃ * (((mm k.1).re ^ 2 : ℝ) : ℂ) + c₄) ∂hm _ = c₁ / 3 + c₃ / 3 + c₄ := by
  have := maximalCompact_prob
  obtain ⟨m1, m2, m3⟩ := second_moments_maximalCompact
  have i1 := integrable_restrict_unitary_real (F := fun k => a1 k ^ 2) (a1_cont.pow 2)
  have i2 := integrable_restrict_unitary_real (F := fun k => a1 k * (mm k).re) (a1_cont.mul (Complex.continuous_re.comp continuous_auxMap))
  have i3 := integrable_restrict_unitary_real (F := fun k => (mm k).re ^ 2) ((Complex.continuous_re.comp continuous_auxMap).pow 2)
  have ca := a1_cont; have cm := continuous_auxMap
  have j1 := integrable_restrict_unitary_complex (F := fun k => c₁ * ((a1 k ^ 2 : ℝ) : ℂ)) (by fun_prop)
  have j2 := integrable_restrict_unitary_complex (F := fun k => c₂ * ((a1 k * (mm k).re : ℝ) : ℂ)) (by fun_prop)
  have j3 := integrable_restrict_unitary_complex (F := fun k => c₃ * (((mm k).re ^ 2 : ℝ) : ℂ)) (by fun_prop)
  have h1 : ∫ k : MaximalCompactGL ℂ 2, c₁ * ((a1 k.1 ^ 2 : ℝ) : ℂ) ∂hm _ = c₁ / 3 := by
    rw [integral_const_mul, integral_complex_ofReal, m1]; push_cast; ring
  have h2 : ∫ k : MaximalCompactGL ℂ 2, c₂ * ((a1 k.1 * (mm k.1).re : ℝ) : ℂ) ∂hm _ = 0 := by
    rw [integral_const_mul, integral_complex_ofReal, m3]; simp
  have h3 : ∫ k : MaximalCompactGL ℂ 2, c₃ * (((mm k.1).re ^ 2 : ℝ) : ℂ) ∂hm _ = c₃ / 3 := by
    rw [integral_const_mul, integral_complex_ofReal, m2]; push_cast; ring
  have h4 : ∫ _k : MaximalCompactGL ℂ 2, c₄ ∂hm _ = c₄ := by simp
  have a12 := integral_add j1 j2
  have a123 := integral_add (j1.add j2) j3
  have obj43 := integral_add ((j1.add j2).add j3) (integrable_const c₄)
  simp only [Pi.add_apply] at a12 a123 obj43
  rw [obj43, a123, a12, h1, h2, h3, h4]; ring

theorem second_deriv_unitary_average_bessel {σ : ℂ} {ρ s : ℝ} {G : ℝ → ℂ} (hG : ContDiff ℝ 2 G) : ∃ Φ : ℝ → ℂ,
    (∀ t, HasDerivAt (fun t => ∫ k : MaximalCompactGL ℂ 2, Γf σ ρ s G (cc k.1 t) ∂hm _) (Φ t) t) ∧ HasDerivAt Φ (4 / 3 * (deriv (deriv G) s -
      2 * (σ + 1) * deriv G s + (σ ^ 2 + 2 * σ - 16 * Real.pi ^ 2 * ρ ^ 2) * G s)) 0 := by
  have d := second_deriv_unitary_average_along_curves (contDiff_auxFunction (σ := σ) (ρ := ρ) (s₀ := s) hG) ccc continuous_cocycle_first continuous_cocycle_second (fun k => hcc k.1) fun k => hcc' k.1
  refine ⟨_, fun t => (d t).1, (d 0).2.congr_deriv ?_⟩
  rw [integral_congr_ae (g := fun k : MaximalCompactGL ℂ 2 => (4 * σ ^ 2 * G s - 8 * σ * deriv G s + 4 * deriv (deriv G) s - 4 * σ * G s +
      4 * deriv G s) * ((a1 k.1 ^ 2 : ℝ) : ℂ) + (32 * Real.pi * ρ * Complex.I * (G s - σ * G s + deriv G s)) *
      ((a1 k.1 * (mm k.1).re : ℝ) : ℂ) + (-64 * Real.pi ^ 2 * ρ ^ 2 * G s) * (((mm k.1).re ^ 2 : ℝ) : ℂ) +
      (4 * σ * G s - 4 * deriv G s)) (.of_forall fun k => ?_), int_poly]
  · ring
  obtain ⟨a, b, c⟩ := cc_zero k.2
  simp only [a, b, c, Prod.mk_zero_zero, Γf_d1 hG, Γf_d2 hG, LineExponent₂]
  push_cast
  linear_combination (64 * Real.pi ^ 2 * ρ ^ 2 * ((mm k.1).re : ℂ) ^ 2 * G s) * Complex.I_sq
theorem whittaker_bessel_ode {π : Cusp K (Fin 2)} {u₁ u₂ : ℂ} {w : ArchimedeanGL₃ K 2 → ℂ} (W : SphericalWhittakerFunction π (ωs u₁ u₂) w) (v : CP K) {x₀ : ArchimedeanGL₃ K 2}
    (hx : x₀.2 v = 1) (s : ℝ) : deriv (deriv (WhittakerAlongDiagonal w v x₀)) s - 2 * (u₁ + u₂ + 1) * deriv (WhittakerAlongDiagonal w v x₀) s +
      ((u₁ + u₂ + 1) ^ 2 - (u₁ - u₂) ^ 2 - 16 * Real.pi ^ 2 * (Real.exp s : ℂ) ^ 2) * WhittakerAlongDiagonal w v x₀ s = 0 := by
  obtain ⟨Φ, a, b⟩ := second_deriv_unitary_average_bessel (σ := u₁ + u₂) (ρ := Real.exp s) (s := s) (contDiff_two_Gw W v x₀)
  obtain ⟨Ψ, c, d⟩ := second_deriv_unitary_average_bessel (σ := -(1 + (u₁ - u₂))) (ρ := 0) (s := 0) (G := fun _ => 1) contDiff_const
  obtain rfl : Φ = fun t => Ψ t * WhittakerAlongDiagonal w v x₀ s := funext fun t => by
    have := a t
    rw [funext (mvΓ W v hx s)] at this
    exact this.unique ((c t).mul_const _)
  have := b.unique (d.mul_const _)
  simp only [deriv_const', deriv_const, Complex.ofReal_zero] at this
  linear_combination (3 / 4) * this
theorem slotAll : SlotAll := by
  intro K _ _ π u₁ u₂ w _ W v x₀ hx
  obtain ⟨φ, sc, hw⟩ := W.wk
  obtain ⟨B, hB⟩ := sc.bd 0
  have bd : ∀ x, ‖w x‖ ≤ B := fun x => by rw [hw]; exact RightDerivativesBounded.norm ((sm_WK_and_sem_WK (additiveCharacter_property false) sc.cont sc.sm sc.bd 1).2 0 B hB) _
  have cd := contDiff_two_Gw W v x₀
  have ode := whittaker_bessel_ode W v hx
  have e : ∀ τ : ℝ, w (x₀ * RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂ v (aC τ)) = Complex.exp (-(u₁ + u₂) * τ) * WhittakerAlongDiagonal w v x₀ τ := fun τ => by
    have p := Real.exp_pos (-(τ / 2))
    have := whittaker_mul_posScalar_complexPlace W v (x₀ * RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂ v (RankinSelbergArchimedeanGL2.dd (Real.exp τ : ℂ) 1 (ex_ne τ) one_ne_zero)) p
    rw [mul_assoc, ← map_mul, SignTwist₂.cpow_exp] at this
    refine .trans (congrArg (fun g => w (x₀ * RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂ v g)) (Units.ext ?_)) (this.trans (by rw [WhittakerAlongDiagonal]; congr 2; push_cast; ring))
    ext i j; fin_cases i <;> fin_cases j <;> simp [aC, RankinSelbergArchimedeanGL2.dd, ← Complex.exp_add]
    ring_nf
  generalize WhittakerAlongDiagonal w v x₀ = G at cd ode e
  obtain ⟨a, ha⟩ : ∃ a, a = -(u₁ + u₂) - 1 / 2 := ⟨_, rfl⟩
  have dE : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => Complex.exp (a * (τ - Real.log 2 : ℝ))) (a * Complex.exp (a * (τ - Real.log 2 : ℝ))) τ :=
    fun τ => ((((hasDerivAt_id τ).sub_const _).ofReal_comp.const_mul a).cexp).congr_deriv (by simp [mul_comm])
  obtain ⟨c, hc⟩ := slot_fin' (ν := u₁ - u₂) (f := fun τ => Complex.exp (a * (τ - Real.log 2 : ℝ)) * G (τ - Real.log 2))
    (fun τ => (dE τ).mul ((dG cd _).comp_sub_const τ _))
    (fun τ => (((dE τ).const_mul a).mul ((dG cd _).comp_sub_const τ _)).add ((dE τ).mul ((dG' cd _).comp_sub_const τ _)))
    (fun τ => by
      have := ode (τ - Real.log 2)
      rw [Real.exp_sub, Real.exp_log two_pos] at this
      generalize Complex.exp (a * (τ - Real.log 2 : ℝ)) = E
      rw [ha]; push_cast at this ⊢
      linear_combination 2 * E * this) (B := Real.exp (Real.log 2 / 2) * B) fun τ t0 => by
      have := bd (x₀ * RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂ v (aC (τ - Real.log 2)))
      rw [e] at this
      rw [ha, sub_mul, sub_eq_add_neg, Complex.exp_add, mul_right_comm, norm_mul, mul_comm]
      refine mul_le_mul ?_ this (norm_nonneg _) (Real.exp_pos _).le
      rw [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      norm_num; linarith
  refine ⟨c * √2, fun τ => ?_⟩
  have := hc (2 * Real.exp τ) (by positivity)
  rw [Real.log_mul two_ne_zero (Real.exp_pos τ).ne', Real.log_exp, add_sub_cancel_left, gR, mul_div_cancel_left₀ _ two_ne_zero,
    Real.sqrt_mul two_pos.le, ← Real.exp_half] at this
  rw [e, show -(u₁ + u₂) * τ = (τ / 2 : ℝ) + a * τ by rw [ha]; push_cast; ring, Complex.exp_add, mul_assoc, this,
    show Real.exp τ = Real.exp (τ / 2) * Real.exp (τ / 2) by rw [← Real.exp_add, add_halves]]
  push_cast; ring
theorem besFacG : MaassWhittakerBesselFactorisation := SignTwist₂.besFacG' slotAll
theorem besFac : MaassFixedVectorBesselFactorisation := fun K _ _ _ π e u₁ u₂ u M h => by
  obtain ⟨w, ⟨a, b⟩, c⟩ := besFacG K π e u₁ u₂ u M h
  have : IsEmpty (AutomorphicRepresentationsGL.RP K) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  exact ⟨w, ⟨a, fun u t k y p q r s => by simpa using b u t k isEmptyElim y p isEmptyElim q isEmptyElim r isEmptyElim s⟩, c⟩
end RankinSelbergTheory.BesselFactorisation
end
end
