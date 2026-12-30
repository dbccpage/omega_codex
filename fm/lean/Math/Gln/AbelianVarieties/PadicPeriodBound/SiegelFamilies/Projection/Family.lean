import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Projection.NullPointCone
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.ConstantsAndDenominators
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.ThetaJetDifferentiable

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.I
variable {K : IntermediateField ℚ ℂ} {b n m g : ℕ}

def IsLocalSectionAt (y : (Fin n → ℂ) → Fin n → ℂ) (z : Fin n → ℂ) (s : (Fin n → ℂ) → Fin n → ℂ) : Prop :=
  AnalyticAt ℂ s 0 ∧ s 0 = z ∧ ∀ᶠ ξ in 𝓝 0, y (s ξ) = y z + ξ
theorem exists_sec {y : (Fin n → ℂ) → Fin n → ℂ} {z} (h : AnalyticAt ℂ y z) (k : ∀ v, fderiv ℂ y z v = 0 → v = 0) : ∃ s, IsLocalSectionAt y z s := by
  have hi : Function.Injective (fderiv ℂ y z).toLinearMap := LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 k)
  let e := (LinearMap.linearEquivOfInjective _ hi rfl).toContinuousLinearEquiv
  have h1 : ContDiffAt ℂ ⊤ y z := h.contDiffAt
  have h2 : HasFDerivAt y (e : (Fin n → ℂ) →L[ℂ] Fin n → ℂ) z := h.differentiableAt.hasFDerivAt
  have h3 := (h1.to_localInverse h2 (by simp)).analyticAt
  have t : Tendsto (fun ξ => y z + ξ) (𝓝 0) (𝓝 (y z)) := (continuous_const.add continuous_id).tendsto' _ _ (add_zero _)
  exact ⟨fun ξ => h1.localInverse h2 (by simp) (y z + ξ), h3.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _),
    by simpa using h1.localInverse_apply_image h2 (by simp), t.eventually (h1.hasStrictFDerivAt' h2 (by simp)).eventually_right_inverse⟩

section
variable {R : Type} [CommRing R] (j : R →+* ℂ) {y : ℂ → Fin n → ℂ} {a : ℂ → ℂ} {a' : ℂ} (hy : ∀ i, HasDerivAt (y · i) 0 0)
include hy
theorem der_mv (q : MP (Fin n) R) : HasDerivAt (fun s => MvPolynomial.eval₂Hom j (y s) q) 0 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) (j c)
  | add p q hp hq => simpa only [map_add, add_zero] using hp.fun_add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval₂Hom_X', add_zero, mul_zero, zero_mul] using hp.fun_mul (hy i)
theorem hasDerivAt_polynomial_eval_curve (ha : HasDerivAt a a' 0) (B : PP n R) : HasDerivAt (fun s => B.eval₂ (MvPolynomial.eval₂Hom j (y s)) (a s))
    (B.derivative.eval₂ (MvPolynomial.eval₂Hom j (y 0)) (a 0) * a') 0 := by
  induction B using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, Polynomial.eval₂_add, add_mul] using hp.fun_add hq
  | monomial k c =>
    simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, map_mul, map_natCast]
    convert (der_mv j hy c).fun_mul (ha.fun_pow k) using 1
    ring
end

variable (D : ProjectionData₂ (IntegersAwayFrom₂ K b) (CharacteristicVector₂ (g + g)) n m) (Z : Lin n g)
def lv (τ : Fin n → ℂ) : ℂ := ∑ i, (IntegersAwayFrom₂ K b).subtype (D.lam i) * nul (Z τ) i
def xi (τ : Fin n → ℂ) : CharacteristicVector₂ (g + g) → ℂ := D.nz (IntegersAwayFrom₂ K b).subtype (nul (Z τ))
def yv (τ : Fin n → ℂ) (i : Fin n) : ℂ := MvPolynomial.eval₂ (IntegersAwayFrom₂ K b).subtype (xi D Z τ) (D.t i)
def T1 : Set (Fin n → ℂ) := {τ ∈ {τ | Sieg (Z τ)} | lv D Z τ ≠ 0}
def Phi : Raw K n g := ⟨CharacteristicVector₂ (g + g), 0, StandardAlternatingMatrix₂ ℤ g, b, D.d, {τ ∈ T1 D Z | MvPolynomial.aeval (yv D Z τ) D.d ≠ 0}, yv D Z,
  fun z => Classical.epsilon (IsLocalSectionAt (yv D Z) z), fun τ => MvPolynomial.eval₂ (IntegersAwayFrom₂ K b).subtype (xi D Z τ) D.a,
  fun i τ z => (lv D Z τ)⁻¹ * AH.hth (Z τ) (ch i) z, fun τ => AH.top (AH.O₀ (Z τ)), fun τ => AH.bot (AH.O₀ (Z τ))⟩
def cf (B : PP n (IntegersAwayFrom₂ K b)) (τ : Fin n → ℂ) : ℂ := D.ev (IntegersAwayFrom₂ K b).subtype (xi D Z τ) B * (D.y (IntegersAwayFrom₂ K b).subtype (xi D Z τ) D.d)⁻¹
structure Hy : Prop where
  b0 : b ≠ 0
  alg : D.Alg cl
  gen : ∀ x, (∀ k, MvPolynomial.eval₂ (IntegersAwayFrom₂ K b).subtype x (D.s k) = 0) ↔ ∀ f ∈ IX g, MvPolynomial.aeval x f = 0
  rng : Function.Injective Z ∧ ∀ M, M ∈ Set.range Z ↔ M.IsSymm

theorem coeffFunction_mem_regular (B) : cf D Z B ∈ (Phi D Z).Reg := by
  refine mul_mem (?_ : (fun τ => D.ev (IntegersAwayFrom₂ K b).subtype (xi D Z τ) B) ∈ _) (Algebra.subset_adjoin (.inr (.inl rfl)))
  induction B using Polynomial.induction_on' with
  | add p q hp hq => simp only [ProjectionData₂.ev, Polynomial.eval₂_add]; exact add_mem hp hq
  | monomial k c =>
    simp only [ProjectionData₂.ev, Polynomial.eval₂_monomial]
    exact mul_mem (LevelRing.K.pol_reg (Φ := Phi D Z) c) (pow_mem (Algebra.subset_adjoin (.inl rfl)) k)
theorem per_eq (τ) : (2 * Real.pi * I : ℂ) • (Phi D Z).per τ = AH.O₀ (Z τ) := by
  ext i j
  induction i using Fin.addCases with
  | left i => exact congrFun₂ (LevelRing.Z.top_per (Phi D Z) τ) i j
  | right i => exact congrFun₂ (LevelRing.Z.bot_per (Phi D Z) τ) i j

variable {D Z}
theorem xi_l {τ} (t : τ ∈ T1 D Z) : ∑ i, (IntegersAwayFrom₂ K b).subtype (D.lam i) * xi D Z τ i = 1 := by
  rw [← inv_mul_cancel₀ t.2, lv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
theorem thetaNull_eq_mul_normalised {τ} (t : τ ∈ T1 D Z) (i) : nul (Z τ) i = lv D Z τ * xi D Z τ i := (mul_inv_cancel_left₀ t.2 _).symm
namespace Hy
variable (h : Hy D Z)
include h
theorem sym (τ) : (Z τ).IsSymm := (h.rng.2 _).1 ⟨τ, rfl⟩
theorem xi_s {τ} (t : τ ∈ T1 D Z) (k) : MvPolynomial.eval₂ (IntegersAwayFrom₂ K b).subtype (xi D Z τ) (D.s k) = 0 := (h.gen _).2 (fun f ⟨⟨e, he⟩, hf⟩ => by
  rw [xi, ProjectionData₂.nz, LevelRing.K.aeval_smul he, hf _ t.1, mul_zero]) k
theorem eqs {τ} (t : τ ∈ T1 D Z) (o) : D.E cl (IntegersAwayFrom₂ K b).subtype (xi D Z τ) o = 0 := h.alg.pt _ _ (h.xi_s t) (xi_l t) o
theorem normalisedNull_eq_coeffFunction {τ} (t : τ ∈ (Phi D Z).T) (i) : xi D Z τ i = cf D Z (D.P i) τ :=
  (eq_mul_inv_iff_mul_eq₀ t.2).2 ((mul_comm _ _).trans (sub_eq_zero.1 (h.eqs t.1 (some (.inl i)))))
theorem sum_coeffFunction_mul_eq_one {τ} (t : τ ∈ (Phi D Z).T) (β) : ∑ δ, cf D Z (D.Q β δ) τ * xi D Z τ (cl β δ) = 1 := by
  simp only [cf, mul_right_comm, ← Finset.sum_mul]
  exact (mul_inv_eq_one₀ t.2).2 (sub_eq_zero.1 (h.eqs t.1 (some (.inr β))))
theorem et {τ} (t : τ ∈ (Phi D Z).T) : cf D Z D.W τ * D.ev (IntegersAwayFrom₂ K b).subtype (xi D Z τ) D.A.derivative = 1 := by
  have := congrArg (D.ev (IntegersAwayFrom₂ K b).subtype (xi D Z τ)) h.alg.et
  have e : D.ev (IntegersAwayFrom₂ K b).subtype (xi D Z τ) D.A = 0 := h.eqs t.1 none
  simp only [ProjectionData₂.ev, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this e
  rw [e, mul_zero, zero_add] at this
  rw [cf, mul_right_comm]
  exact (mul_inv_eq_one₀ t.2).2 this
theorem analyticOnNhd_thetaNull₃ (i) : AnalyticOnNhd ℂ (fun τ => nul (Z τ) i) {τ | Sieg (Z τ)} := LevelRing.Z.analyticOnNhd_thetaNull₃ (LevelRing.Z.sieg_open h.sym) (fun _ h => h) i
theorem analyticOnNhd_normalisingFactor : AnalyticOnNhd ℂ (lv D Z) {τ | Sieg (Z τ)} := Finset.analyticOnNhd_fun_sum _ fun i _ => analyticOnNhd_const.mul (h.analyticOnNhd_thetaNull₃ i)
theorem analyticOnNhd_polynomial_eval_family (f) : AnalyticOnNhd ℂ (fun τ => MvPolynomial.eval₂ (IntegersAwayFrom₂ K b).subtype (xi D Z τ) f) (T1 D Z) := by
  simp only [← MvPolynomial.eval_map]
  exact LevelRing.Z.analyticOnNhd_mvPolynomial_eval₂ (fun i τ t => ((h.analyticOnNhd_normalisingFactor τ t.1).inv t.2).mul (h.analyticOnNhd_thetaNull₃ i τ t.1)) _
theorem analyticOnNhd_projectionCoord : AnalyticOnNhd ℂ (yv D Z) (T1 D Z) := AnalyticOnNhd.pi fun _ => h.analyticOnNhd_polynomial_eval_family _
theorem op : IsOpen (Phi D Z).T ∧ IsPreconnected (Phi D Z).T :=
  have o := LevelRing.K.open_ne' (LevelRing.Z.sieg_open h.sym) h.analyticOnNhd_normalisingFactor
  ⟨LevelRing.K.open_ne' o (LevelRing.K.analyticOnNhd_mvPolynomial_aeval h.analyticOnNhd_projectionCoord _), LevelRing.K.conn o (LevelRing.K.conn (LevelRing.Z.sieg_open h.sym) (LevelRing.Z.sieg_convex h.sym).isPreconnected h.analyticOnNhd_normalisingFactor) (LevelRing.K.analyticOnNhd_mvPolynomial_aeval h.analyticOnNhd_projectionCoord _)⟩

theorem chart (hI : ImmRow) {z} (t : z ∈ (Phi D Z).T) (v) (e : fderiv ℂ (yv D Z) z v = 0) : v = 0 := by
  have ln : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] {f : (Fin n → ℂ) → G}, AnalyticAt ℂ f z →
      HasDerivAt (fun s : ℂ => f (z + s • v)) (fderiv ℂ f z v) 0 := fun hf => by
    simpa using hasDerivAt_along_complex_line (y := z) (v := v) (t := 0) (by simpa using hf.differentiableAt)
  have nr : ∀ᶠ s : ℂ in 𝓝 0, z + s • v ∈ (Phi D Z).T :=
    ((by fun_prop : Continuous fun s : ℂ => z + s • v).tendsto' 0 z (by simp)).eventually (h.op.1.mem_nhds t)
  have hy := hasDerivAt_pi.1 (e ▸ ln (h.analyticOnNhd_projectionCoord z t.1))
  have po := hasDerivAt_polynomial_eval_curve (IntegersAwayFrom₂ K b).subtype hy (ln (h.analyticOnNhd_polynomial_eval_family D.a z t.1))
  have a0 := (po D.A).unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (nr.mono fun s hs => h.eqs hs.1 none))
  rw [zero_smul, add_zero] at a0
  rw [(mul_eq_zero.1 a0).resolve_left (right_ne_zero_of_mul_eq_one (h.et t))] at po
  refine h.rng.1 ((hI g (Z z) (Z v) (fderiv ℂ (lv D Z) z v / lv D Z z) t.1.1 (h.sym v) fun β => HasDerivAt.deriv ?_).trans (map_zero Z).symm)
  have x0 : HasDerivAt (fun s : ℂ => cf D Z (D.P β) (z + s • v)) 0 0 := by
    have := (po (D.P β)).fun_mul ((der_mv (IntegersAwayFrom₂ K b).subtype hy D.d).fun_inv (by rw [zero_smul, add_zero]; exact t.2))
    simp only [mul_zero, zero_mul, neg_zero, zero_div, add_zero] at this
    exact this
  have := ((ln (h.analyticOnNhd_normalisingFactor z t.1.1)).fun_mul x0).congr_of_eventuallyEq (f₁ := fun s : ℂ => nul (Z z + s • Z v) β)
    (nr.mono fun s hs => by beta_reduce; rw [← h.normalisedNull_eq_coeffFunction hs, ← thetaNull_eq_mul_normalised hs.1, map_add, map_smul])
  convert this using 1
  rw [zero_smul, add_zero, ← h.normalisedNull_eq_coeffFunction t, thetaNull_eq_mul_normalised t.1, mul_zero, add_zero, ← mul_assoc, div_mul_cancel₀ _ t.1.2]

theorem bas (hI : ImmRow) {l : ℕ} (h1 : Odd l) (h2 : 2 * l ∣ b) (h3 : ee (1 / (32 * l)) ∈ K) (ne : (Phi D Z).T.Nonempty) : Bas (Phi D Z) l := by
  have zz : ∀ i j, Differentiable ℂ fun τ => Z τ i j := fun i j =>
    (LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j).comp Z)).differentiable
  refine ⟨⟨h1, h.b0, h2, h3⟩, ⟨h.op.1, ⟨ne, h.op.2⟩, fun τ t => ⟨t.2, per_eq D Z τ ▸ (AH.frame_O₀ t.1.1).1⟩⟩,
    ⟨h.analyticOnNhd_projectionCoord.mono fun _ t => t.1, fun z t => Classical.epsilon_spec (exists_sec (h.analyticOnNhd_projectionCoord z t.1) (h.chart hI t))⟩,
    ⟨(h.analyticOnNhd_polynomial_eval_family _).mono fun _ t => t.1, fun i j => ?_, fun i => ?_⟩, D.A, D.U, D.W, h.alg.mo, h.alg.et, fun τ t => h.eqs t.1 none⟩
  · have : ∀ τ, (Phi D Z).per τ i j = (2 * Real.pi * I : ℂ)⁻¹ * AH.O₀ (Z τ) i j := fun τ => by
      rw [← per_eq D Z, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ AH.two_mul_pi_mul_I_ne_zero₂]
    simp only [this, AH.O₀, AH.blk, reindex_apply, submatrix_apply]
    refine osgood_analyticOnNhd_of_differentiableOn h.op.1 (Differentiable.differentiableOn (Differentiable.const_mul ?_ _))
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
    · exact zz i j
    all_goals exact differentiable_const _
  · refine osgood_analyticOnNhd_of_differentiableOn (h.op.1.prod isOpen_univ) fun w t => DifferentiableAt.differentiableWithinAt ?_
    refine (((h.analyticOnNhd_normalisingFactor _ t.1.1.1).inv t.1.1.2).differentiableAt.comp w differentiableAt_fst).mul ?_
    simp only [AH.Je.holomorphicTheta_eq_series]
    obtain ⟨L, hL, -⟩ := AH.Je.ser_deriv (z := (of.symm (Z w.1), w.2)) t.1.1.1 [] (ch i)
    exact hL.differentiableAt.comp w (f := fun w : (Fin n → ℂ) × (Fin g → ℂ) => (of.symm (Z w.1), w.2))
      ((differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => (zz i j _).comp w differentiableAt_fst).prodMk differentiableAt_snd)
end Hy

end MumfordTateTateForms.LG.LevelRing.I
