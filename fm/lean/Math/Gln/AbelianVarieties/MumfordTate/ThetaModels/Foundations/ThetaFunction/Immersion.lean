import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.Product

namespace Abc.ThetaFunction

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem dense_ne_zero_of_holomorphic_section (h : IsPeriodMatrix Ω) {k : ℝ} {F : RealVector n →
    ℂ} (hF : IsHolomorphicSection Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  obtain ⟨f, hf, e⟩ := hF
  have f0 : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (dense_ne_zero_of_differentiable hf f0).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, expPiI_apply_ne_zero, hP]

theorem isOpen_theta_translate_ne_zero (h : IsPeriodMatrix Ω) (a : RealVector n) :
    IsOpen {x | realTheta Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.isHolomorphicSection_realTheta.continuous.comp (by fun_prop)) continuous_const

theorem dense_theta_translate_ne_zero (h : IsPeriodMatrix Ω) (a : RealVector n) :
    Dense {x | realTheta Ω (a + x) ≠ 0} :=
  (dense_ne_zero_of_holomorphic_section h h.isHolomorphicSection_realTheta
    h.realTheta_ne_zero).preimage (Homeomorph.addLeft a).isOpenMap

theorem IsPeriodMatrix.thetaVector_ne_zero (h : IsPeriodMatrix Ω) (hm : Even m) (h0 : m ≠ 0)
    (a : RealVector n) : thetaCoordinate m Ω a ≠ 0 := by
  intro hv
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, u2⟩ :=
    ((dense_theta_translate_ne_zero h y).inter_of_isOpen_left (dense_theta_translate_ne_zero h (-y))
    (isOpen_theta_translate_ne_zero h y)).nonempty
  obtain ⟨e, he⟩ := exists_sum_thetaVector_eq_prod h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by
    abel)
  have := he a
  rw [hv, ← hy] at this
  have u3 : realTheta Ω (y + -u) ≠ 0 := by
    rw [← realTheta_neg, show -(y + -u) = -y + u by abel]
    exact u2
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) u3) u3 this.symm

omit [Fintype n] in
theorem latticePoint_single_fst (i : n) :
    latticeVector (Pi.single i 1, 0) = ((Pi.single i 1, 0) : RealVector n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [latticeVector]
    · simp [latticeVector, e]
  · simp [latticeVector]

omit [Fintype n] in
theorem latticePoint_single_snd (i : n) :
    latticeVector (0, Pi.single i 1) = ((0, Pi.single i 1) : RealVector n) := by
  ext j
  · simp [latticeVector]
  · by_cases e : j = i
    · subst e; simp [latticeVector]
    · simp [latticeVector, e]

theorem linearMap_eq_zero_of_lattice {N : RealVector n →ₗ[ℝ] ℝ} (hN : ∀ l,
    N (latticeVector l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [latticePoint_single_fst] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [latticePoint_single_snd] using hN (0, Pi.single i 1)

theorem norm_expPi_ofReal_eq_one (r : ℝ) : ‖expPiI r‖ = 1 := by
  rw [expPiI, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem exists_int_of_expPi_two_mul_eq_one {r : ℝ} (h : expPiI ((2 * r : ℝ) : ℂ) = 1) :
    ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem translate_theta_add_latticePoint (h : IsPeriodMatrix Ω) (a w : RealVector n) (l : (n →
    ℤ) × (n → ℤ)) :
    levelTranslate 1 a (realTheta Ω) (w + latticeVector l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * expPiI
      (-(realSymplectic (latticeVector l) w : ℝ)) *
      expPiI ((2 * realSymplectic a (latticeVector l) : ℝ) : ℂ) * levelTranslate 1 a
        (realTheta Ω) w := by
  simp only [levelTranslate, add_right_comm w (latticeVector l), theta_add_latticePoint_eq h]
  have e : expPiI ((1 : ℝ) * realSymplectic a (w + latticeVector l)) * expPiI
    (-(realSymplectic (latticeVector l) (w + a) : ℝ)) =
      expPiI (-(realSymplectic (latticeVector l) w : ℝ)) * expPiI
        ((2 * realSymplectic a (latticeVector l) : ℝ) : ℂ) * expPiI
        ((1 : ℝ) * realSymplectic a w) := by
    rw [← expPiI_add, ← expPiI_add, ← expPiI_add]
    congr 1
    rw [symplectic_add_snd, symplectic_add_snd, symplectic_swap_eq_neg (latticeVector l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * realTheta Ω (w + a)) * e

omit [DecidableEq n] in
theorem prod_translate_theta_of_sum_eq_zero (a : RealVector n) {x y z w : RealVector n}
    (hs : x + y + z + w = 0) :
    levelTranslate 1 a (realTheta Ω) x * levelTranslate 1 a (realTheta Ω) y * levelTranslate 1 a
      (realTheta Ω) z * levelTranslate 1 a (realTheta Ω) w =
      realTheta Ω (a + x) * realTheta Ω (a + y) * realTheta Ω (a + z) * realTheta Ω (a + w) := by
  have e : expPiI ((1 : ℝ) * realSymplectic a x) * expPiI ((1 : ℝ) * realSymplectic a y) * expPiI
    ((1 : ℝ) * realSymplectic a z) *
      expPiI ((1 : ℝ) * realSymplectic a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← expPiI_add, ← expPiI_add, ← expPiI_add, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← symplectic_add_snd, ← symplectic_add_snd, ← symplectic_add_snd, hs, symplectic_zero_snd]
    simp [expPiI_zero]
  simp only [levelTranslate, add_comm _ a]
  linear_combination (realTheta Ω (a + x) * realTheta Ω (a + y) * realTheta Ω (a + z) * realTheta Ω
    (a + w)) * e

theorem IsPeriodMatrix.exists_lattice_of_thetaVector_eq_smul (h : IsPeriodMatrix Ω)
    {a a' : RealVector n} {c : ℂ} (k : thetaCoordinate 2 Ω a = c • thetaCoordinate 2 Ω a') :
    ∃ l, a = a' + latticeVector l := by
  classical
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.thetaVector_ne_zero even_two two_ne_zero a (by simpa using k)
  set F := levelTranslate 1 a (realTheta Ω) with hF
  set G := levelTranslate 1 a' (realTheta Ω) with hG
  set S : Set (RealVector n) :=
    {x | realTheta Ω (a + x) ≠ 0} ∩ {x | realTheta Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S :=
    (isOpen_theta_translate_ne_zero h a).inter (isOpen_theta_translate_ne_zero h a')
  have hd : Dense S :=
    (dense_theta_translate_ne_zero h a).inter_of_isOpen_left (dense_theta_translate_ne_zero h a')
    (isOpen_theta_translate_ne_zero h a)
  have F0 : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (expPiI_apply_ne_zero _) (by rw [add_comm]; exact hx.1)
  have G0 : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (expPiI_apply_ne_zero _) (by rw [add_comm]; exact hx.2)
  let r : RealVector n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (F0 x hx) (G0 x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dite_eq_left hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ :=
    exists_character_of_prod_four_eq ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := exists_sum_thetaVector_eq_prod h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← prod_translate_theta_of_sum_eq_zero _ hs] at e1 e2
    have e3 : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := G0 x hx
    have := G0 y hy
    have := G0 z hz
    have := G0 w hw
    field_simp
    linear_combination e3)
  let X : RealVector n → ℂ := fun x => χ x
  have X0 : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have XX : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have XS : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have X1 : X 0 = 1 := by
    have := XX 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (X0 0)
  obtain ⟨f, hf, ef⟩ := h.isHolomorphicSection_realTheta.levelTranslate h a
  obtain ⟨g, hg, eg⟩ := h.isHolomorphicSection_realTheta.levelTranslate h a'
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ (fun z => X (P.symm z)) (P w) := by
    have g0 : g (P w) ≠ 0 := by
      have := G0 w hw
      rw [hG, eg, ← hP] at this
      exact right_ne_zero_of_mul this
    have : DifferentiableAt ℂ (fun z => f z * (g z)⁻¹ * (C : ℂ)⁻¹) (P w) :=
      ((hf _).mul ((hg _).inv g0)).mul_const _
    apply this.congr_of_eventuallyEq
    have : ∀ᶠ z in 𝓝 (P w), P.symm z ∈ S :=
      P.symm.continuous.continuousAt.eventually (ho.mem_nhds (by simpa using hw))
    filter_upwards [this] with z hz
    rw [XS _ hz, hF, hG, ef, eg, mul_div_mul_left _ _ (expPiI_apply_ne_zero _), ← hP,
      P.apply_symm_apply,
      div_eq_mul_inv, div_eq_mul_inv]
  have D2 : Differentiable ℂ fun z => X (P.symm z) := by
    intro z₀
    have : (fun z => X (P.symm z)) =
        fun z => X (P.symm (z + (P w - z₀))) * X (P.symm (z₀ - P w)) := by
      funext z
      rw [← XX, ← map_add]
      congr 2
      abel
    rw [this]
    refine DifferentiableAt.mul_const ?_ _
    exact DifferentiableAt.comp (g := fun z => X (P.symm z)) z₀ (by simpa using D1) (by fun_prop)
  have Xc : Continuous X := by
    have := D2.continuous.comp P.continuous
    convert this using 1
    funext x
    simp
  have Xl : ∀ l,
    X (latticeVector l) = expPiI ((2 * realSymplectic (a - a') (latticeVector l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, u2⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (latticeVector l)).isOpenMap) ho).nonempty
    have e1 := XS _ u2
    simp only [Homeomorph.coe_addRight] at e1
    rw [XX, XS _ u1, hF, hG, translate_theta_add_latticePoint h, translate_theta_add_latticePoint h,
      ← hF, ← hG] at e1
    have e2 : expPiI ((2 * realSymplectic a (latticeVector l) : ℝ) : ℂ) =
        expPiI ((2 * realSymplectic (a - a') (latticeVector l) : ℝ) : ℂ) * expPiI
          ((2 * realSymplectic a' (latticeVector l) : ℝ) : ℂ) := by
      rw [← expPiI_add, ← ofReal_add, ← mul_add, ← symplectic_add_fst, sub_add_cancel]
    rw [e2] at e1
    have := F0 u u1
    have := G0 u u1
    have := C.ne_zero
    have := expPiI_apply_ne_zero (-(realSymplectic (latticeVector l) u : ℝ))
    have := expPiI_apply_ne_zero ((2 * realSymplectic a' (latticeVector l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : RealVector n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [XX, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (X0 x)) (norm_ne_zero_iff.2 (X0 y))]
  have Nc : Continuous N := Xc.norm.log fun x => norm_ne_zero_iff.2 (X0 x)
  have N0 := linearMap_eq_zero_of_lattice (N := (N.toRealLinearMap Nc : RealVector n →ₗ[ℝ] ℝ))
    fun l => by
    change Real.log ‖X (latticeVector l)‖ = 0
    rw [Xl, norm_expPi_ofReal_eq_one, Real.log_one]
  have Xn : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun N0 x
    rw [← Real.exp_log (norm_pos_iff.2 (X0 x)), this, Real.exp_zero]
  have Xe : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [Xn])) (P x) (P 0)
    simpa [X1] using this
  have I : ∀ l, ∃ k : ℤ, realSymplectic (a - a') (latticeVector l) = k :=
    fun l => exists_int_of_expPi_two_mul_eq_one (by rw [← Xl, Xe])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [latticePoint_single_snd] at this
    simp [realSymplectic] at this
    simp only [latticeVector, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [latticePoint_single_fst] at this
    simp [realSymplectic] at this
    simp only [latticeVector, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

theorem analyticOnNhd_theta_series (h : IsPeriodMatrix Ω) :
    AnalyticOnNhd ℂ (riemannTheta Ω) Set.univ :=
  analyticOnNhd_riemannTheta (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem exists_sum_holThetaVector_eq_prod (h : IsPeriodMatrix Ω) {a b c d : n →
    ℂ} (hs : a + b + c + d = 0) :
    ∃ e : LevelIndex n 2 → ℂ, ∀ z, ∑ i, e i * holomorphicCoordinate 2 Ω z i =
      riemannTheta Ω (z + a) * riemannTheta Ω (z + b) * riemannTheta Ω (z + c) * riemannTheta Ω
        (z + d) := by
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := exists_sum_thetaVector_eq_prod h even_two two_ne_zero hs'
  set K := expPiI (complexOfReal a.1 ⬝ᵥ P a + complexOfReal b.1 ⬝ᵥ P b + complexOfReal c.1 ⬝ᵥ P c +
    complexOfReal d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := expPiI_apply_ne_zero _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.thetaCoordinate_eq_smul_holomorphicCoordinate, realTheta, ← hP, map_add,
      Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    complexOfReal_add] at e1
  have e2 : expPiI ((complexOfReal x.1 + complexOfReal a.1) ⬝ᵥ (P x + P a)) * expPiI
    ((complexOfReal x.1 + complexOfReal b.1) ⬝ᵥ (P x + P b)) *
      expPiI ((complexOfReal x.1 + complexOfReal c.1) ⬝ᵥ (P x + P c)) * expPiI
        ((complexOfReal x.1 + complexOfReal d.1) ⬝ᵥ (P x + P d)) =
      expPiI (2 ^ 2 * (complexOfReal x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← expPiI_add, ← expPiI_add, ← expPiI_add, ← expPiI_add]
    congr 1
    have s1 : complexOfReal x.1 ⬝ᵥ P a + complexOfReal x.1 ⬝ᵥ P b + complexOfReal x.1 ⬝ᵥ P c +
      complexOfReal x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : complexOfReal a.1 ⬝ᵥ P x + complexOfReal b.1 ⬝ᵥ P x + complexOfReal c.1 ⬝ᵥ P x +
      complexOfReal d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← complexOfReal_add,
        ← complexOfReal_add,
        ← complexOfReal_add, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [complexOfReal, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have E0 := expPiI_apply_ne_zero (2 ^ 2 * (complexOfReal x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero E0 K0)
  have e3 : expPiI (2 ^ 2 * (complexOfReal x.1 ⬝ᵥ P x)) * K * ∑ i,
    K⁻¹ * e i * holomorphicCoordinate 2 Ω (P x) i =
      ∑ i, e i * (expPiI (2 ^ 2 * (complexOfReal x.1 ⬝ᵥ P x)) * holomorphicCoordinate 2 Ω
        (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [e3, e1, ← e2]
  ring

theorem exists_theta_add_period_eq (h : IsPeriodMatrix Ω) (l : (n → ℤ) × (n → ℤ)) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    riemannTheta Ω (z + periodPoint Ω (latticeVector l)) = κ * expPiI
      (-2 * (complexOfReal (latticeVector l).1 ⬝ᵥ z)) * riemannTheta Ω z := by
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * expPiI (-(complexOfReal (latticeVector l).1 ⬝ᵥ P
    (latticeVector l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (expPiI_apply_ne_zero _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := theta_add_latticePoint_eq h l x
  generalize latticeVector l = y at e1 ⊢
  simp only [realTheta, ← hP, map_add, Prod.fst_add, complexOfReal_add] at e1
  have s : complexOfReal x.1 ⬝ᵥ P y = complexOfReal y.1 ⬝ᵥ P x - (realSymplectic y x : ℝ) := by
    have : complexOfReal x.1 ⬝ᵥ Ω *ᵥ complexOfReal y.1 = complexOfReal y.1 ⬝ᵥ Ω *ᵥ complexOfReal
      x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, complexOfReal u ⬝ᵥ complexOfReal v = ((u ⬝ᵥ v : ℝ) : ℂ) :=
      fun u v => by
      simp [complexOfReal, dotProduct]
    simp only [hP, periodPoint, dotProduct_add, this, c1, realSymplectic]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : expPiI ((complexOfReal x.1 + complexOfReal y.1) ⬝ᵥ (P x + P y)) * expPiI
    (-(complexOfReal y.1 ⬝ᵥ P y)) *
      expPiI (-2 * (complexOfReal y.1 ⬝ᵥ P x)) = expPiI (-(realSymplectic y x : ℝ)) * expPiI
        (complexOfReal x.1 ⬝ᵥ P x) := by
    rw [← expPiI_add, ← expPiI_add, ← expPiI_add]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (expPiI_apply_ne_zero ((complexOfReal x.1 + complexOfReal y.1) ⬝ᵥ
    (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * riemannTheta Ω (P x)) * e2

omit [DecidableEq n] in
theorem hasDerivAt_along_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem IsPeriodMatrix.eq_zero_of_fderiv_holThetaVector (h : IsPeriodMatrix Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (holomorphicCoordinate 2 Ω) z t = c • holomorphicCoordinate 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  have an := analyticOnNhd_theta_series h
  have dθ : Differentiable ℂ (riemannTheta Ω) := differentiableOn_univ.1 an.differentiableOn
  have dv : Differentiable ℂ (holomorphicCoordinate 2 Ω) := differentiableOn_univ.1
    (analyticOnNhd_holomorphicCoordinate (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z =>
      z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (riemannTheta Ω) w t
  have dD : Differentiable ℂ D :=
    (differentiableOn_univ.1 an.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have θ0 : riemannTheta Ω ≠ 0 :=
    fun e => h.realTheta_ne_zero (funext fun a => by simp [realTheta, e])
  have hd := dense_ne_zero_of_differentiable dθ θ0
  have ho : IsOpen {w | riemannTheta Ω w ≠ 0} := isOpen_ne_fun dθ.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := exists_character_of_prod_four_eq ho hd
    (h := fun w => Multiplicative.ofAdd (D w / riemannTheta Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ :=
      exists_sum_holThetaVector_eq_prod h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((hasDerivAt_along_line dθ z (x - z) t).fun_mul (hasDerivAt_along_line dθ z
      (y - z) t)).fun_mul
      (hasDerivAt_along_line dθ z (u - z) t)).fun_mul (hasDerivAt_along_line dθ z (w - z) t)
    have l2 := hasDerivAt_along_line dv z 0 t
    simp only [add_zero, k] at l2
    have l3 := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 l2 i).const_mul (e i)
    simp only [he] at l3
    have l4 := l1.unique l3
    have l5 : ∑ i, e i * (c • holomorphicCoordinate 2 Ω z) i = c * ∑ i,
      e i * holomorphicCoordinate 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [l5, he] at l4
    simp only [zero_smul, add_zero, add_sub_cancel] at l4
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : riemannTheta Ω x ≠ 0 := hx
    have hy' : riemannTheta Ω y ≠ 0 := hy
    have hu' : riemannTheta Ω u ≠ 0 := hu
    have hw' : riemannTheta Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination l4)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have NS : ∀ w, riemannTheta Ω w ≠ 0 → N w = D w / riemannTheta Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (riemannTheta Ω w)⁻¹ - C.toAdd) w :=
      ((dD _).mul ((dθ _).inv hw)).sub_const _
    apply this.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hw] with x hx
    rw [NS x hx, div_eq_mul_inv]
  have D2 : Differentiable ℂ N := by
    intro z₀
    have : (N : (n → ℂ) → ℂ) = fun x => N (x + (w - z₀)) + N (z₀ - w) := by
      funext x
      rw [← map_add]
      congr 1
      abel
    rw [this]
    refine DifferentiableAt.add_const _ ?_
    exact DifferentiableAt.comp (g := N) z₀ (by simpa using D1) (by fun_prop)
  have NL : ∀ x, N x = fderiv ℂ N 0 x := fun x => by
    have a := (N.toRealLinearMap D2.continuous).hasFDerivAt (x := 0)
    have b := (D2 0).hasFDerivAt.restrictScalars ℝ
    have := HasFDerivAt.unique a b
    exact DFunLike.congr_fun this x
  have Nl : ∀ l, N (periodPoint Ω (latticeVector l)) = Real.pi * I *
    (-2 * (complexOfReal (latticeVector l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, κ0, hκ⟩ := exists_theta_add_period_eq h l
    have l1 := hasDerivAt_along_line dθ w (periodPoint Ω (latticeVector l)) t
    have l2 := hasDerivAt_along_line dθ w 0 t
    simp only [add_zero] at l2
    have l3 : HasDerivAt (fun s : ℂ =>
      Real.pi * I * (-2 * (complexOfReal (latticeVector l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (complexOfReal (latticeVector l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const
        (complexOfReal (latticeVector l).1 ⬝ᵥ t)).const_add
        (complexOfReal (latticeVector l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have l4 := (l3.cexp.const_mul κ).fun_mul l2
    simp only [hκ, expPiI] at l1
    have l5 := l1.unique l4
    simp only [zero_smul, add_zero] at l5
    have hw' : riemannTheta Ω w ≠ 0 := hw
    have hw2 : riemannTheta Ω (w + periodPoint Ω (latticeVector l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero κ0 (expPiI_apply_ne_zero _)) hw'
    have e1 := NS _ hw2
    rw [map_add, NS _ hw', hκ] at e1
    simp only [D, l5, expPiI] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (complexOfReal (latticeVector l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (complexOfReal (latticeVector l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have L0 : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := Nl (0, Pi.single i 1)
    have e : periodPoint Ω (latticeVector (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [latticePoint_single_snd]
      funext j
      by_cases e : j = i
      · subst e; simp [periodPoint, complexOfReal, mulVec, dotProduct]
      · simp [periodPoint, complexOfReal, mulVec, dotProduct, e]
    rw [e, NL, latticePoint_single_snd] at this
    simpa [complexOfReal, dotProduct] using this
  funext i
  have := Nl (Pi.single i 1, 0)
  rw [NL, L0, latticePoint_single_fst] at this
  have e : complexOfReal (Pi.single i 1) ⬝ᵥ t = t i := by
    have : complexOfReal (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [complexOfReal]
      · simp [complexOfReal, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end Abc.ThetaFunction
