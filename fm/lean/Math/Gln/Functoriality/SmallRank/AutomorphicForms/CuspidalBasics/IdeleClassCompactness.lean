import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ClassGroupAndUnits
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CuspForms
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem in
theorem unit_part : ∃ R : ℝ, ∀ y : InfinitePlace K → ℝ, ∃ (u : (𝓞 K)ˣ) (τ : ℝ),
    ∀ w : InfinitePlace K, |Real.log (w ((u : 𝓞 K) : K)) + y w - τ| ≤ R := by
  classical
  obtain ⟨R, hR, h⟩ := CellEstimates.dir_lattice (F := K)
  refine ⟨R + Fintype.card {w : InfinitePlace K // w ≠ w₀} * R, fun y => ?_⟩
  set τ := (∑ w, w.mult * y w) / ∑ w : InfinitePlace K, (w.mult : ℝ) with hτ
  obtain ⟨u, hu⟩ := h fun w => w.1.mult * (y w.1 - τ)
  refine ⟨u, τ, ?_⟩
  set f : InfinitePlace K → ℝ := fun w => w.mult * (Real.log (w ((u : 𝓞 K) : K)) + y w - τ) with hf
  have h1 : ∀ w : {w : InfinitePlace K // w ≠ w₀}, |f w.1| ≤ R := by
    intro w
    have := (norm_le_pi_norm _ w).trans hu
    rw [Pi.add_apply, logEmbedding_component, Real.norm_eq_abs] at this
    refine le_of_eq_of_le (congrArg _ ?_) this
    simp only [hf]
    change _ = _ + _ * Real.log (w.1 ((u : 𝓞 K) : K))
    ring
  have m1 : ∀ w : InfinitePlace K, (1 : ℝ) ≤ w.mult := fun w => by exact_mod_cast w.one_le_mult
  have h2 : ∑ w, f w = 0 := by
    have := sum_mult_mul_log u
    have p : 0 < ∑ w : InfinitePlace K, (w.mult : ℝ) :=
      Finset.sum_pos (fun w _ => one_pos.trans_le (m1 w)) Finset.univ_nonempty
    simp only [hf, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [show ∑ w : InfinitePlace K, w.mult * Real.log (w ((u : 𝓞 K) : K)) = 0 from this, hτ]
    field_simp
    ring
  intro w
  refine le_trans (b := |f w|) (by
    rw [hf, abs_mul, abs_of_pos (one_pos.trans_le (m1 w))]
    exact le_mul_of_one_le_left (abs_nonneg _) (m1 w)) ?_
  by_cases hw : w = w₀
  · subst hw
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at h2
    have : f w₀ = -∑ w : {w : InfinitePlace K // w ≠ w₀}, f w.1 := by linarith
    rw [this, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ R fun w _ => h1 w).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ]
    linarith
  · have := h1 ⟨w, hw⟩
    have h3 : (0 : ℝ) ≤ Fintype.card {w : InfinitePlace K // w ≠ w₀} * R := by positivity
    linarith
theorem unit_cpt {A : Type} [Monoid A] [TopologicalSpace A] [T1Space A] [ContinuousMul A] {C C' : Set A}
    (h : IsCompact C) (h' : IsCompact C') : IsCompact {u : Aˣ | u.val ∈ C ∧ (u⁻¹).val ∈ C'} :=
  Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (h.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 h'))
theorem log_cpt {A : Type} [RCLike A] (R : ℝ) : IsCompact {u : Aˣ | |Real.log ‖u.val‖| ≤ R} := by
  have := unit_cpt (isCompact_closedBall (0 : A) (Real.exp R)) (isCompact_closedBall (0 : A) (Real.exp R))
  convert this using 1
  ext u
  have : 0 < ‖u.val‖ := norm_pos_iff.2 u.ne_zero
  simp only [Set.mem_setOf_eq, abs_le, mem_closedBall_zero_iff, Units.val_inv_eq_inv_val, norm_inv]
  rw [← Real.log_le_iff_le_exp this, ← Real.log_le_iff_le_exp (inv_pos.2 this), Real.log_inv, neg_le, and_comm]
theorem idele_cpt : ∃ C : Set (IdeleGroup₃ K), IsCompact C ∧ ∀ x, ∃ (q : Kˣ) (τ : ℝ), principalIdele₂ K q * aI τ * x ∈ C := by
  classical
  obtain ⟨j, j0, hj⟩ := LocalHarmonicAnalysis.Red.fin_part (F := K)
  obtain ⟨R, hR⟩ := unit_part (K := K)
  have j0' : (j : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 j0
  refine ⟨_, ((isCompact_univ_pi fun _ => log_cpt R).prod (isCompact_univ_pi fun _ => log_cpt R)).prod
    (unit_cpt isCompact_integralFiniteAdeles₄ (isCompact_integralFiniteAdeles₄.image (continuous_const_mul (algebraMap K (FiniteAdeles₄ K) (j : K)⁻¹)))),
    fun x => ?_⟩
  obtain ⟨q, q0, hq⟩ := hj (fun v => ev v x.2.val) (fun v => (x.2.isUnit.map _).ne_zero) (finite_mulSupport_norm_ev x.2)
  obtain ⟨u, τ, hu⟩ := hR fun w => Real.log (w q) + if h : w.IsReal then Real.log ‖(x.1.1 ⟨w, h⟩).val‖ else
    Real.log ‖(x.1.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩).val‖
  have u0 : ((u : 𝓞 K) : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 u.ne_zero
  have p : ∀ (w : InfinitePlace K) {a : K}, a ≠ 0 → w a ≠ 0 := fun w a h => (InfinitePlace.pos_iff.2 h).ne'
  have c2 : ∀ v, ‖ev v (principalIdele₂ K (Units.mk0 _ (mul_ne_zero u0 q0)) * aI (-τ) * x).2.val‖ =
      ‖toV v q * ev v x.2.val‖ := fun v => by
    have a := SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) (u : 𝓞 K)
    have b := SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
    have e : ‖toV v ((u : 𝓞 K) : K)‖ * ‖toV v (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)‖ = 1 := by
      rw [← norm_mul, ← map_mul,
        show ((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = ((u * u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) from rfl]
      simp
    have : ‖toV v ((u : 𝓞 K) : K)‖ = 1 := by
      nlinarith [norm_nonneg (toV v ((u : 𝓞 K) : K)), norm_nonneg (toV v (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K))]
    change ‖toV v (_ * q) * 1 * ev v x.2.val‖ = _
    rw [map_mul, mul_one, mul_assoc, norm_mul, this, one_mul]
  refine ⟨Units.mk0 _ (mul_ne_zero u0 q0), -τ, ⟨fun w _ => ?_, fun w _ => ?_⟩, fun v => c2 v ▸ (hq v).1,
    algebraMap K _ (j : K) * ((principalIdele₂ K (Units.mk0 _ (mul_ne_zero u0 q0)) * aI (-τ) * x).2⁻¹).val, fun v => ?_, ?_⟩
  · refine le_of_eq_of_le (congrArg abs ?_) (hu w.1)
    change Real.log ‖reE w (_ * q) * Real.exp (-τ) * (x.1.1 w).val‖ = _
    rw [dif_pos w.2, norm_mul, norm_mul, Real.norm_eq_abs (reE w _), abs_realEmbedding_eq_place, map_mul,
      Real.log_mul (by simp [u0, q0]) (by simp), Real.log_mul (by simp [u0, q0]) (by simp),
      Real.log_mul (p _ u0) (p _ q0)]
    simp; ring
  · refine le_of_eq_of_le (congrArg abs ?_) (hu w.1)
    change Real.log ‖coE w (_ * q) * Complex.exp (-τ : ℝ) * (x.1.2 w).val‖ = _
    rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 w.2), norm_mul, norm_mul, norm_complexEmbedding_eq_place, map_mul,
      Real.log_mul (by simp [u0, q0]) (by simp), Real.log_mul (by simp [u0, q0]) (by simp),
      Real.log_mul (p _ u0) (p _ q0)]
    simp [Complex.norm_exp]; ring
  · rw [map_mul, norm_mul, map_units_inv, norm_inv, ev_alg,
      mul_inv_le_iff₀ (norm_pos_iff.2 ((Units.isUnit _).map _).ne_zero), one_mul, c2]
    exact (hq v).2
  · beta_reduce
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ j0', map_one, one_mul]
theorem idele1_cpt : ∃ C : Set (IdeleGroup₃ K), IsCompact C ∧ (∀ x ∈ C, abI x = 1) ∧
    ∀ x, abI x = 1 → ∃ q : Kˣ, principalIdele₂ K q * x ∈ C := by
  obtain ⟨C, hC, h⟩ := idele_cpt (K := K)
  have d : (dK K : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := K)).ne'
  refine ⟨_, hC.image (f := fun x => aI (-(Real.log (abI x) / dK K)) * x)
    ((continuous_archimedeanScalarIdele.comp ((continuous_ideleNorm₃.log fun _ => (ideleNorm_pos₂ _).ne').div_const _).neg).mul continuous_id), ?_,
    fun x hx => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    rw [ideleNorm_mul₃, ideleNorm_archimedeanScalar, mul_neg, mul_div_cancel₀ _ d, Real.exp_neg, Real.exp_log (ideleNorm_pos₂ _),
      inv_mul_cancel₀ (ideleNorm_pos₂ _).ne']
  obtain ⟨q, τ, e⟩ := h x
  refine ⟨q, _, e, ?_⟩
  simp only [ideleNorm_mul₃, ideleNorm_principal_eq_one, hx, ideleNorm_archimedeanScalar, one_mul, mul_one, Real.log_exp, mul_div_cancel_left₀ _ d]
  rw [aI_neg_eq_inv, mul_comm (principalIdele₂ K q), mul_assoc, inv_mul_cancel_left]
theorem Hecke.unit (χ : Hecke K) {x} (hx : abI x = 1) : ‖(χ.χ x : ℂ)‖ = 1 := by
  obtain ⟨C, hC, -, h⟩ := idele1_cpt (K := K)
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (Units.continuous_val.comp χ.cont).continuousOn
  have key : ∀ x, abI x = 1 → ‖(χ.χ x : ℂ)‖ ≤ 1 := fun x hx => by
    by_contra! a
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B a
    obtain ⟨q, e⟩ := h (x ^ n) (by rw [idelicNorm_pow, hx, one_pow])
    have := hB _ e
    simp only [Function.comp, map_mul, χ.triv, one_mul, map_pow, Units.val_pow_eq_pow_val, norm_pow] at this
    linarith
  have := key x⁻¹ (by rw [ideleNorm_inv, hx, inv_one])
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv,
    inv_le_one₀ (norm_pos_iff.2 (Units.ne_zero _))] at this
  exact le_antisymm (key x hx) this
theorem exists_exp {f : ℝ → ℂ} (hc : Continuous f) (h0 : f 0 = 1) (hm : ∀ s t, f (s + t) = f s * f t) :
    ∃ s : ℂ, ∀ t : ℝ, f t = Complex.exp (s * t) := by
  have hF : ∀ t, HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, f x) (f t) t := fun t =>
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  obtain ⟨a, ha⟩ : ∃ a, ∫ x in (0 : ℝ)..a, f x ≠ 0 := by
    by_contra! z
    have := hF 0
    simp only [z] at this
    exact one_ne_zero (h0 ▸ this.unique (hasDerivAt_const _ _))
  set c := ∫ x in (0 : ℝ)..a, f x
  have e : ∀ t, f t = ((∫ x in (0 : ℝ)..(t + a), f x) - ∫ x in (0 : ℝ)..t, f x) / c := fun t => by
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      eq_div_iff ha, ← intervalIntegral.integral_const_mul]
    simp only [← hm]
    rw [intervalIntegral.integral_comp_add_left]; simp
  have hd : ∀ t, HasDerivAt f ((f a - 1) / c * f t) t := fun t => by
    have := (((hF (t + a)).comp_add_const t a).sub (hF t)).div_const c
    rw [hm, show (f t * f a - f t) / c = (f a - 1) / c * f t by ring] at this
    exact this.congr_of_eventuallyEq (.of_forall e)
  refine ⟨(f a - 1) / c, fun t => ?_⟩
  set s := (f a - 1) / c
  have : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-s * t) * f t) 0 t := fun t => by
    have := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)).cexp.mul (hd t)
    exact this.congr_deriv (by simp; ring)
  have := is_const_of_deriv_eq_zero (fun t => (this t).differentiableAt) (fun t => (this t).deriv) t 0
  simp only [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, neg_mul, Complex.exp_neg] at this
  exact (inv_mul_eq_one₀ (Complex.exp_ne_zero _)).1 this |>.symm
theorem Hecke.exp (χ : Hecke K) : ∃ s : ℂ, ∀ t : ℝ, (χ.χ (aI t) : ℂ) = Complex.exp (s * t) :=
  exists_exp (Units.continuous_val.comp (χ.cont.comp continuous_archimedeanScalarIdele)) (by simp [archimedeanScalarIdele_zero]) fun s t => by simp [archimedeanScalarIdele_add]
theorem idelicNorm_ne_zero (x : IdeleGroup₃ K) : (abI x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ideleNorm_pos₂ x).ne'
theorem abI_mul_cpow (z : ℂ) (x y : IdeleGroup₃ K) : (abI (x * y) : ℂ) ^ z = (abI x : ℂ) ^ z * (abI y : ℂ) ^ z := by
  rw [ideleNorm_mul₃, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (ideleNorm_pos₂ x).le (ideleNorm_pos₂ y).le]
theorem continuous_abI_cpow (z : ℂ) : Continuous fun x : IdeleGroup₃ K => (abI x : ℂ) ^ z :=
  (Complex.continuous_ofReal.comp continuous_ideleNorm₃).cpow continuous_const fun x =>
    Complex.ofReal_mem_slitPlane.2 (ideleNorm_pos₂ x)
theorem abI_aI_cpow_eq_exp (z : ℂ) (t : ℝ) : (abI (aI t : IdeleGroup₃ K) : ℂ) ^ z = Complex.exp (z * dK K * t) := by
  rw [ideleNorm_archimedeanScalar, Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    ← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  push_cast; ring_nf
def Hecke.mk' (c : IdeleGroup₃ K → ℂ) (hc : Continuous c) (hm : ∀ x y, c (x * y) = c x * c y)
    (hr : ∀ a, c (principalIdele₂ K a) = 1) : Hecke K where
  χ := MonoidHom.toHomUnits ⟨⟨c, by rw [← map_one (principalIdele₂ K), hr]⟩, hm⟩
  cont := Units.continuous_iff.2 ⟨hc, hc.comp continuous_inv⟩
  triv a := Units.ext (hr a)
def Hecke.abs (K : Type) [Field K] [NumberField K] (z : ℂ) : Hecke K :=
  Hecke.mk' (fun x => (abI x : ℂ) ^ z) (continuous_abI_cpow z) (abI_mul_cpow z) fun a => by simp [ideleNorm_principal_eq_one]
theorem Hecke.loc_eq (χ : Hecke K) (v) : χ.loc v = χ.χ.comp (jIH v) := MonoidHom.ext
  (Classical.epsilon_spec (p := fun c : (Fv K v)ˣ →* ℂˣ => ∀ x, c x = χ.χ (localIdeleEmbedding₂ v x))
    ⟨χ.χ.comp (jIH v), fun _ => rfl⟩)
theorem Hecke.ext' {χ χ' : Hecke K} (h : ∀ x, (χ.χ x : ℂ) = χ'.χ x) : χ = χ' := by
  cases χ; cases χ'; congr; exact MonoidHom.ext fun x => Units.ext (h x)
theorem heckeAbs : T.HeckeAbs := fun K _ _ => ⟨fun z => ⟨Hecke.abs K z, fun _ => rfl⟩, fun χ => ⟨by
  obtain ⟨s, hs⟩ := χ.exp
  have d : (dK K : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := K)).ne'
  refine ⟨s.re / dK K, fun x => ?_⟩
  have := χ.unit (x := aI (-(Real.log (abI x) / dK K)) * x) (by
    rw [ideleNorm_mul₃, ideleNorm_archimedeanScalar, mul_neg, mul_div_cancel₀ _ d, Real.exp_neg, Real.exp_log (ideleNorm_pos₂ _),
      inv_mul_cancel₀ (ideleNorm_pos₂ _).ne'])
  rw [map_mul, Units.val_mul, norm_mul, hs, Complex.norm_exp, Complex.re_mul_ofReal, mul_neg, Real.exp_neg,
    inv_mul_eq_one₀ (Real.exp_ne_zero _)] at this
  rw [← this, Real.rpow_def_of_pos (ideleNorm_pos₂ _)]; congr 1; ring,
  fun v => by rw [χ.loc_eq]; exact ⟨χ.cont.comp (continuous_localIdeleInclusion v), fun _ => rfl⟩⟩⟩
section inv
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (π : Cusp K ι)
theorem Cusp.ne : π.1 ≠ ⊥ := fun e => by
  obtain ⟨-, _, _, -, -, h⟩ := π.2
  exact h.2.1 (by rw [e, Submodule.map_bot])
theorem Cusp.cont {φ} (hφ : φ ∈ π.1) : Continuous φ := by
  obtain ⟨⟨s, hs⟩, _, _, -, -, h⟩ := π.2
  rw [funext (hs.eq hφ)]
  exact (by have := continuous_logNormDet (K := K) (ι := ι); fun_prop : Continuous fun g => Complex.exp (s * tG g)).mul
    ((h.1.1 ⟨φ, hφ, rfl⟩).1.comp continuous_normOneProj)
theorem Cusp.rat {φ} (hφ : φ ∈ π.1) (γ g) : φ (rationalToAdelicGL₄ K ι γ * g) = φ g := by
  obtain ⟨⟨s, hs⟩, _, _, -, -, h⟩ := π.2
  rw [hs.eq hφ, hs.eq hφ g, logNormDet_mul, normOneProj_mul, tG_eq_zero_of_mem_G1 ⟨_, rat_mem γ⟩, normOneProj_coe ⟨_, rat_mem γ⟩, zero_add]
  exact congrArg _ ((h.1.1 ⟨φ, hφ, rfl⟩).2.1 ⟨_, rat_mem γ⟩ ⟨γ, rfl⟩ (pj g))
theorem Cusp.rinv : SymplecticTransfer.IsRightInvariantSpace π.1 := fun g φ hφ => by
  obtain ⟨⟨s, hs⟩, _, _, -, -, h⟩ := π.2
  obtain ⟨ψ, hψ, e⟩ := h.1.2.1 (pj g) _ ⟨φ, hφ, rfl⟩
  convert π.1.smul_mem (Complex.exp (s * tG g)) hψ using 1
  funext x
  rw [SymplecticTransfer.rt, hs.eq hφ, Pi.smul_apply, hs.eq hψ, logNormDet_mul, normOneProj_mul, show ψ (pj x).1 = _ from congrFun e (pj x)]
  push_cast
  rw [mul_add, Complex.exp_add, smul_eq_mul, mul_left_comm, mul_assoc]; rfl
theorem Cusp.exists_ne : ∃ φ ∈ π.1, ∃ g, φ g ≠ 0 := by
  obtain ⟨φ, h, h0⟩ := (Submodule.ne_bot_iff _).1 π.ne
  exact ⟨φ, h, Function.ne_iff.1 h0⟩
theorem exp_inj {s s' : ℂ} (h : ∀ t : ℝ, Complex.exp (s * t) = Complex.exp (s' * t)) : s = s' := by
  have d : ∀ s : ℂ, HasDerivAt (fun t : ℝ => Complex.exp (s * t)) s 0 := fun s => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul s).cexp
  exact (d s).unique (funext h ▸ d s')
theorem Cusp.cen_unique {s s'} (h : Cen π.1 s) (h' : Cen π.1 s') : s = s' := by
  obtain ⟨φ, hφ, g, h0⟩ := π.exists_ne
  exact exp_inj fun t => mul_right_cancel₀ h0 ((h φ hφ t g).symm.trans (h' φ hφ t g))
end inv
theorem inv : T.Inv := fun _ _ _ _ _ _ _ π =>
  ⟨π.rinv, π.ne, fun _ h => ⟨π.cont h, π.rat h⟩, fun _ _ => π.cen_unique⟩
end AutomorphicRepresentationsGL
