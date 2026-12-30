import Gln.AnabelianGeometry.RiemannExistence.PrimitiveElementStatements
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.CharacteristicPolynomial.CramerIdentity
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.FibreCardinality

noncomputable section

namespace NonPolarizableAndCovers

open MvPolynomial
open scoped Matrix

theorem artinReesFibreSeparation_mem_smul_top {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (J : Ideal R) (z : ι → R) :
    z ∈ J • (⊤ : Submodule R (ι → R)) ↔ ∀ i, z i ∈ J := by
  constructor
  · intro hz
    refine Submodule.smul_induction_on (p := fun z : ι → R => ∀ i, z i ∈ J) hz ?_ ?_
    · intro r hr m _ i
      simp only [Pi.smul_apply, smul_eq_mul]
      exact J.mul_mem_right _ hr
    · intro a b ha hb i
      simp only [Pi.add_apply]
      exact J.add_mem (ha i) (hb i)
  · intro hz
    rw [← Finset.univ_sum_single z]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    have e : (Pi.single i (z i) : ι → R) = z i • (Pi.single i 1 : ι → R) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [e]
    exact Submodule.smul_mem_smul (hz i) Submodule.mem_top

theorem artinReesFibreSeparation_artinRees {R M M' : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [Module.Finite R M'] (I : Ideal R) (φ : M →ₗ[R] M') :
    ∃ k : ℕ, ∀ n ≥ k, ∀ u : M, φ u ∈ I ^ n • (⊤ : Submodule R M') →
      ∃ v ∈ I ^ (n - k) • (⊤ : Submodule R M), φ u = φ v := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range φ)
  refine ⟨k, fun n hn u hu => ?_⟩
  have h1 : φ u ∈ I ^ n • (⊤ : Submodule R M') ⊓ LinearMap.range φ := ⟨hu, LinearMap.mem_range_self φ u⟩
  rw [hk n hn] at h1
  have h2 : φ u ∈ I ^ (n - k) • LinearMap.range φ := Submodule.smul_mono le_rfl inf_le_right h1
  rw [LinearMap.range_eq_map, ← Submodule.map_smul''] at h2
  obtain ⟨v, hv, hvu⟩ := h2
  exact ⟨v, hv, hvu.symm⟩

theorem artinReesFibreSeparation_artinRees_mul {R ι : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Fintype ι]
    [DecidableEq ι] (I : Ideal R) (D : R) (hD : D ≠ 0) :
    ∃ k : ℕ, ∀ n ≥ k, ∀ z : ι → R, (∀ i, D * z i ∈ I ^ n) → ∀ i, z i ∈ I ^ (n - k) := by
  obtain ⟨k, hk⟩ := artinReesFibreSeparation_artinRees I (D • LinearMap.id : (ι → R) →ₗ[R] (ι → R))
  refine ⟨k, fun n hn z hz => ?_⟩
  obtain ⟨v, hv, hvz⟩ := hk n hn z ((artinReesFibreSeparation_mem_smul_top _ _).2 (fun i => by simpa using hz i))
  have e : z = v := by
    funext i
    have := congrFun hvz i
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hD this
  rw [e]; exact (artinReesFibreSeparation_mem_smul_top _ _).1 hv

def AgreesWithPolyToOrder {n : ℕ} (x : Fin n → ℂ) (N : ℕ) (g : (Fin n → ℂ) → ℂ) (P : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ w ∈ Metric.ball x r, ‖g w - eval w P‖ ≤ C * ‖w - x‖ ^ N

section Approx
variable {n : ℕ} {x : Fin n → ℂ} {N : ℕ}

theorem artinReesFibreSeparation_approx_of {g : (Fin n → ℂ) → ℂ} {P : MvPolynomial (Fin n) ℂ} (C r : ℝ) (hr : 0 < r)
    (H : ∀ w ∈ Metric.ball x r, ‖g w - eval w P‖ ≤ C * ‖w - x‖ ^ N) : AgreesWithPolyToOrder x N g P :=
  ⟨max C 0, r, le_max_right _ _, hr, fun w hw => (H w hw).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _))⟩

theorem artinReesFibreSeparation_approx_poly (x : Fin n → ℂ) (N : ℕ) (P : MvPolynomial (Fin n) ℂ) :
    AgreesWithPolyToOrder x N (fun w => eval w P) P :=
  ⟨0, 1, le_rfl, one_pos, fun w _ => by simp⟩

theorem artinReesFibreSeparation_approx_congr {g g' : (Fin n → ℂ) → ℂ} {P : MvPolynomial (Fin n) ℂ} (r0 : ℝ) (hr0 : 0 < r0)
    (he : ∀ w ∈ Metric.ball x r0, g w = g' w) (hg : AgreesWithPolyToOrder x N g P) : AgreesWithPolyToOrder x N g' P := by
  obtain ⟨C, r, hC, hr, H⟩ := hg
  refine ⟨C, min r r0, hC, lt_min hr hr0, fun w hw => ?_⟩
  rw [← he w (Metric.ball_subset_ball (min_le_right _ _) hw)]
  exact H w (Metric.ball_subset_ball (min_le_left _ _) hw)

theorem artinReesFibreSeparation_approx_add {g g' : (Fin n → ℂ) → ℂ} {P P' : MvPolynomial (Fin n) ℂ}
    (hg : AgreesWithPolyToOrder x N g P) (hg' : AgreesWithPolyToOrder x N g' P') : AgreesWithPolyToOrder x N (g + g') (P + P') := by
  obtain ⟨C, r, hC, hr, H⟩ := hg
  obtain ⟨C', r', hC', hr', H'⟩ := hg'
  refine ⟨C + C', min r r', add_nonneg hC hC', lt_min hr hr', fun w hw => ?_⟩
  have h1 := H w (Metric.ball_subset_ball (min_le_left _ _) hw)
  have h2 := H' w (Metric.ball_subset_ball (min_le_right _ _) hw)
  calc ‖(g + g') w - eval w (P + P')‖ = ‖(g w - eval w P) + (g' w - eval w P')‖ := by
        rw [Pi.add_apply, map_add]; congr 1; ring
    _ ≤ ‖g w - eval w P‖ + ‖g' w - eval w P'‖ := norm_add_le _ _
    _ ≤ C * ‖w - x‖ ^ N + C' * ‖w - x‖ ^ N := add_le_add h1 h2
    _ = (C + C') * ‖w - x‖ ^ N := by ring

theorem artinReesFibreSeparation_approx_neg {g : (Fin n → ℂ) → ℂ} {P : MvPolynomial (Fin n) ℂ}
    (hg : AgreesWithPolyToOrder x N g P) : AgreesWithPolyToOrder x N (-g) (-P) := by
  obtain ⟨C, r, hC, hr, H⟩ := hg
  refine ⟨C, r, hC, hr, fun w hw => ?_⟩
  have e : (-g) w - eval w (-P) = -(g w - eval w P) := by rw [Pi.neg_apply, map_neg]; ring
  rw [e, norm_neg]; exact H w hw

theorem artinReesFibreSeparation_poly_near (Q : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    ∃ ρ > 0, ∀ w ∈ Metric.ball x ρ, ‖eval w Q‖ ≤ ‖eval x Q‖ + 1 := by
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousAt_iff.1 ((MvPolynomial.continuous_eval Q).continuousAt (x := x)) 1 one_pos
  refine ⟨ρ, hρ, fun w hw => ?_⟩
  have h1 : ‖eval w Q - eval x Q‖ < 1 := by rw [← dist_eq_norm]; exact hρ' hw
  have h2 := norm_le_norm_add_norm_sub' (eval w Q) (eval x Q)
  linarith

theorem artinReesFibreSeparation_approx_mul {g g' : (Fin n → ℂ) → ℂ} {P P' : MvPolynomial (Fin n) ℂ}
    (hg : AgreesWithPolyToOrder x N g P) (hg' : AgreesWithPolyToOrder x N g' P') : AgreesWithPolyToOrder x N (g * g') (P * P') := by
  obtain ⟨C, r, hC, hr, H⟩ := hg
  obtain ⟨C', r', hC', hr', H'⟩ := hg'
  obtain ⟨ρ1, hρ1, K1⟩ := artinReesFibreSeparation_poly_near P x
  obtain ⟨ρ2, hρ2, K2⟩ := artinReesFibreSeparation_poly_near P' x
  have hB1 : 0 ≤ ‖eval x P‖ + 1 + C := by have := norm_nonneg (eval x P); linarith
  have hB2 : 0 ≤ ‖eval x P'‖ + 1 := by have := norm_nonneg (eval x P'); linarith
  refine ⟨(‖eval x P‖ + 1 + C) * C' + C * (‖eval x P'‖ + 1), min (min r r') (min (min ρ1 ρ2) 1),
    add_nonneg (mul_nonneg hB1 hC') (mul_nonneg hC hB2),
    lt_min (lt_min hr hr') (lt_min (lt_min hρ1 hρ2) one_pos), fun w hw => ?_⟩
  have hw' := hw
  rw [Metric.mem_ball, lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff] at hw'
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hw'
  have hd : ‖w - x‖ < 1 := by rw [← dist_eq_norm]; exact h5
  have ht0 : 0 ≤ ‖w - x‖ ^ N := pow_nonneg (norm_nonneg _) _
  have ht1 : ‖w - x‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) hd.le
  have e1 := H w h1
  have e2 := H' w h2
  have k1 := K1 w h3
  have k2 := K2 w h4
  have hgb : ‖g w‖ ≤ ‖eval x P‖ + 1 + C := by
    calc ‖g w‖ ≤ ‖eval w P‖ + ‖g w - eval w P‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ (‖eval x P‖ + 1) + C * 1 := add_le_add k1 (e1.trans (mul_le_mul_of_nonneg_left ht1 hC))
      _ = _ := by ring
  calc ‖(g * g') w - eval w (P * P')‖ = ‖g w * (g' w - eval w P') + (g w - eval w P) * eval w P'‖ := by
        rw [Pi.mul_apply, map_mul]; congr 1; ring
    _ ≤ ‖g w‖ * ‖g' w - eval w P'‖ + ‖g w - eval w P‖ * ‖eval w P'‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ (‖eval x P‖ + 1 + C) * (C' * ‖w - x‖ ^ N) + (C * ‖w - x‖ ^ N) * (‖eval x P'‖ + 1) :=
        add_le_add (mul_le_mul hgb e2 (norm_nonneg _) hB1) (mul_le_mul e1 k2 (norm_nonneg _) (mul_nonneg hC ht0))
    _ = _ := by ring

theorem artinReesFibreSeparation_approx_unique (hb : VanishingOrderMemIdealPow) {g : (Fin n → ℂ) → ℂ} {P P' : MvPolynomial (Fin n) ℂ}
    (hg : AgreesWithPolyToOrder x N g P) (hg' : AgreesWithPolyToOrder x N g P') : P - P' ∈ (RingHom.ker (eval x)) ^ N := by
  obtain ⟨C, r, hC, hr, H⟩ := hg
  obtain ⟨C', r', hC', hr', H'⟩ := hg'
  refine hb (P - P') x N (C + C') (min r r') (lt_min hr hr') (fun w hw => ?_)
  have h1 := H w (Metric.ball_subset_ball (min_le_left _ _) hw)
  have h2 := H' w (Metric.ball_subset_ball (min_le_right _ _) hw)
  calc ‖eval w (P - P')‖ = ‖(g w - eval w P') - (g w - eval w P)‖ := by rw [map_sub]; congr 1; ring
    _ ≤ ‖g w - eval w P'‖ + ‖g w - eval w P‖ := norm_sub_le _ _
    _ ≤ C' * ‖w - x‖ ^ N + C * ‖w - x‖ ^ N := add_le_add h2 h1
    _ = (C + C') * ‖w - x‖ ^ N := by ring

theorem artinReesFibreSeparation_approx_at {g : (Fin n → ℂ) → ℂ} {P : MvPolynomial (Fin n) ℂ} (hN : 1 ≤ N)
    (hg : AgreesWithPolyToOrder x N g P) : g x = eval x P := by
  obtain ⟨C, r, hC, hr, H⟩ := hg
  have := H x (Metric.mem_ball_self hr)
  rw [sub_self, norm_zero, zero_pow (by omega), mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end Approx

def TaylorRing {n : ℕ} (x : Fin n → ℂ) (N : ℕ) : Subring ((Fin n → ℂ) → ℂ) where
  carrier := {g | ∃ P, AgreesWithPolyToOrder x N g P}
  mul_mem' := by rintro a b ⟨P, hP⟩ ⟨P', hP'⟩; exact ⟨_, artinReesFibreSeparation_approx_mul hP hP'⟩
  one_mem' := ⟨1, artinReesFibreSeparation_approx_congr 1 one_pos (fun w _ => by simp) (artinReesFibreSeparation_approx_poly x N 1)⟩
  add_mem' := by rintro a b ⟨P, hP⟩ ⟨P', hP'⟩; exact ⟨_, artinReesFibreSeparation_approx_add hP hP'⟩
  zero_mem' := ⟨0, artinReesFibreSeparation_approx_congr 1 one_pos (fun w _ => by simp) (artinReesFibreSeparation_approx_poly x N 0)⟩
  neg_mem' := by rintro a ⟨P, hP⟩; exact ⟨_, artinReesFibreSeparation_approx_neg hP⟩

def approximatingPoly {n : ℕ} {x : Fin n → ℂ} {N : ℕ} (g : TaylorRing x N) : MvPolynomial (Fin n) ℂ :=
  Classical.choose g.2

theorem approximatingPoly_spec {n : ℕ} {x : Fin n → ℂ} {N : ℕ} (g : TaylorRing x N) :
    AgreesWithPolyToOrder x N (g : (Fin n → ℂ) → ℂ) (approximatingPoly g) :=
  Classical.choose_spec g.2

theorem artinReesFibreSeparation_lift_eq (hb : VanishingOrderMemIdealPow) {n : ℕ} {x : Fin n → ℂ} {N : ℕ} (g : TaylorRing x N) {P : MvPolynomial (Fin n) ℂ}
    (hP : AgreesWithPolyToOrder x N (g : (Fin n → ℂ) → ℂ) P) :
    Ideal.Quotient.mk ((RingHom.ker (eval x)) ^ N) (approximatingPoly g) = Ideal.Quotient.mk _ P :=
  Ideal.Quotient.eq.2 (artinReesFibreSeparation_approx_unique hb (approximatingPoly_spec g) hP)

def taylorQuotientMap (hb : VanishingOrderMemIdealPow) {n : ℕ} (x : Fin n → ℂ) (N : ℕ) :
    TaylorRing x N →+* MvPolynomial (Fin n) ℂ ⧸ (RingHom.ker (eval x)) ^ N where
  toFun g := Ideal.Quotient.mk _ (approximatingPoly g)
  map_one' := by
    rw [artinReesFibreSeparation_lift_eq hb 1 (P := 1) (artinReesFibreSeparation_approx_congr 1 one_pos (fun w _ => by simp) (artinReesFibreSeparation_approx_poly x N 1)),
      map_one]
  map_mul' g g' := by
    rw [artinReesFibreSeparation_lift_eq hb (g * g') (artinReesFibreSeparation_approx_mul (approximatingPoly_spec g) (approximatingPoly_spec g')), map_mul]
  map_zero' := by
    rw [artinReesFibreSeparation_lift_eq hb 0 (P := 0) (artinReesFibreSeparation_approx_congr 1 one_pos (fun w _ => by simp) (artinReesFibreSeparation_approx_poly x N 0)),
      map_zero]
  map_add' g g' := by
    rw [artinReesFibreSeparation_lift_eq hb (g + g') (artinReesFibreSeparation_approx_add (approximatingPoly_spec g) (approximatingPoly_spec g')), map_add]

theorem artinReesFibreSeparation_tau_apply (hb : VanishingOrderMemIdealPow) {n : ℕ} (x : Fin n → ℂ) (N : ℕ) (g : TaylorRing x N) :
    taylorQuotientMap hb x N g = Ideal.Quotient.mk _ (approximatingPoly g) := rfl

theorem artinReesFibreSeparation_tau_eq (hb : VanishingOrderMemIdealPow) {n : ℕ} {x : Fin n → ℂ} {N : ℕ} (g : TaylorRing x N) {P : MvPolynomial (Fin n) ℂ}
    (hP : AgreesWithPolyToOrder x N (g : (Fin n → ℂ) → ℂ) P) : taylorQuotientMap hb x N g = Ideal.Quotient.mk _ P :=
  artinReesFibreSeparation_lift_eq hb g hP

theorem artinReesFibreSeparation_tau_congr (hb : VanishingOrderMemIdealPow) {n : ℕ} {x : Fin n → ℂ} {N : ℕ} (g g' : TaylorRing x N) (r0 : ℝ) (hr0 : 0 < r0)
    (he : ∀ w ∈ Metric.ball x r0, (g : (Fin n → ℂ) → ℂ) w = (g' : (Fin n → ℂ) → ℂ) w) :
    taylorQuotientMap hb x N g = taylorQuotientMap hb x N g' :=
  (artinReesFibreSeparation_tau_eq hb g' (artinReesFibreSeparation_approx_congr r0 hr0 he (approximatingPoly_spec g))).symm

def polyToTaylorRing {n : ℕ} (x : Fin n → ℂ) (N : ℕ) : MvPolynomial (Fin n) ℂ →+* TaylorRing x N where
  toFun P := ⟨fun w => eval w P, P, artinReesFibreSeparation_approx_poly x N P⟩
  map_one' := Subtype.ext (funext fun w => by simp)
  map_mul' P Q := Subtype.ext (funext fun w => by simp)
  map_zero' := Subtype.ext (funext fun w => by simp)
  map_add' P Q := Subtype.ext (funext fun w => by simp)

theorem artinReesFibreSeparation_poly_apply {n : ℕ} (x : Fin n → ℂ) (N : ℕ) (P : MvPolynomial (Fin n) ℂ) (w : Fin n → ℂ) :
    ((polyToTaylorRing x N P : TaylorRing x N) : (Fin n → ℂ) → ℂ) w = eval w P := rfl

theorem artinReesFibreSeparation_tau_poly (hb : VanishingOrderMemIdealPow) {n : ℕ} (x : Fin n → ℂ) (N : ℕ) (P : MvPolynomial (Fin n) ℂ) :
    taylorQuotientMap hb x N (polyToTaylorRing x N P) = Ideal.Quotient.mk _ P :=
  artinReesFibreSeparation_tau_eq hb _ (artinReesFibreSeparation_approx_poly x N P)

def taylorRingEval {n : ℕ} (x : Fin n → ℂ) (N : ℕ) (w : Fin n → ℂ) : TaylorRing x N →+* ℂ :=
  (Pi.evalRingHom (fun _ : Fin n → ℂ => ℂ) w).comp (TaylorRing x N).subtype

theorem artinReesFibreSeparation_ev_apply {n : ℕ} (x : Fin n → ℂ) (N : ℕ) (w : Fin n → ℂ) (g : TaylorRing x N) :
    taylorRingEval x N w g = (g : (Fin n → ℂ) → ℂ) w := rfl

theorem map_det_vandermonde {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {d : ℕ} (v : Fin d → R) :
    φ (Matrix.vandermonde v).det = (Matrix.vandermonde (fun i => φ (v i))).det := by
  rw [RingHom.map_det]; congr 1; ext i j; simp [Matrix.vandermonde_apply]

def pullbackRegularFuns {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {Y : Type} (p : Y → NonvanishingLocus₃ h) : Subalgebra ℂ (Y → ℂ) where
  carrier := {c | ∃ (a : MvPolynomial (Fin n) ℂ) (N : ℕ), ∀ y,
    c y = eval (p y : Fin n → ℂ) a / eval (p y : Fin n → ℂ) h ^ N}
  mul_mem' := by
    rintro c c' ⟨a, N, ha⟩ ⟨a', N', ha'⟩
    refine ⟨a * a', N + N', fun y => ?_⟩
    simp only [Pi.mul_apply, ha, ha', map_mul, pow_add]
    rw [div_mul_div_comm]
  add_mem' := by
    rintro c c' ⟨a, N, ha⟩ ⟨a', N', ha'⟩
    refine ⟨a * h ^ N' + a' * h ^ N, N + N', fun y => ?_⟩
    have hw : eval (p y : Fin n → ℂ) h ≠ 0 := (p y).2
    simp only [Pi.add_apply, ha, ha', map_add, map_mul, map_pow, pow_add]
    field_simp
  algebraMap_mem' := by
    intro r
    exact ⟨C r, 0, fun y => by simp⟩

theorem artinReesFibreSeparation_integral_to {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {Y : Type} (p : Y → NonvanishingLocus₃ h) (c : Y → ℂ)
    (hc : IsIntegral (pullbackRegularFuns h p) c) : IntegralOverLocalizationAway h (fun y => (p y : Fin n → ℂ)) c := by
  obtain ⟨P, hmon, hP⟩ := hc
  have hcoef : ∀ i : Fin P.natDegree, ∃ (a : MvPolynomial (Fin n) ℂ) (N : ℕ), ∀ y : Y,
      ((P.coeff i : pullbackRegularFuns h p) : Y → ℂ) y = eval (p y : Fin n → ℂ) a / eval (p y : Fin n → ℂ) h ^ N :=
    fun i => (P.coeff i).2
  choose a N ha using hcoef
  refine ⟨P.natDegree, ∑ i, N i, fun i => a i * h ^ ((∑ j, N j) - N i), fun y => ?_⟩
  have hw : eval (p y : Fin n → ℂ) h ≠ 0 := (p y).2
  have key : ∀ i, eval (p y : Fin n → ℂ) (a i * h ^ ((∑ j, N j) - N i)) / eval (p y : Fin n → ℂ) h ^ (∑ j, N j) =
      eval (p y : Fin n → ℂ) (a i) / eval (p y : Fin n → ℂ) h ^ N i := by
    intro i
    have hle : N i ≤ ∑ j, N j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [map_mul, map_pow]
    conv_rhs => rw [← mul_div_mul_right _ _ (pow_ne_zero ((∑ j, N j) - N i) hw)]
    rw [← pow_add, Nat.add_sub_cancel' hle]
  have e : Polynomial.eval₂ (algebraMap (pullbackRegularFuns h p) (Y → ℂ)) c P =
      c ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, ((P.coeff i : pullbackRegularFuns h p) : Y → ℂ) * c ^ i := by
    conv_lhs => rw [hmon.as_sum]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    rfl
  have hr := congrFun (e.symm.trans hP) y
  simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at hr
  rw [Finset.sum_range (fun i => ((P.coeff i : pullbackRegularFuns h p) : Y → ℂ) y * c y ^ i)] at hr
  simp only [key]
  simpa only [ha] using hr

theorem artinReesFibreSeparation_integral_of {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {Y : Type} (p : Y → NonvanishingLocus₃ h) (f : Y → ℂ)
    (hf : IntegralOverLocalizationAway h (fun y => (p y : Fin n → ℂ)) f) : IsIntegral (pullbackRegularFuns h p) f := by
  obtain ⟨m, N, a, hroot⟩ := hf
  let cc : Fin m → pullbackRegularFuns h p := fun i =>
    ⟨fun y => eval (p y : Fin n → ℂ) (a i) / eval (p y : Fin n → ℂ) h ^ N, ⟨a i, N, fun y => rfl⟩⟩
  refine ⟨Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (cc i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
  funext y
  have e := hroot y
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply]
  exact e

theorem mem_bSet_iff_continuous_and_isIntegral {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)
    (f : Y → ℂ) : f ∈ IntegralContinuousFunctions h p ↔ Continuous f ∧ IsIntegral (pullbackRegularFuns h p) f :=
  ⟨fun hf => ⟨hf.1, artinReesFibreSeparation_integral_of h p f hf.2⟩, fun hf => ⟨hf.1, artinReesFibreSeparation_integral_to h p f hf.2⟩⟩

theorem pow_mem_bSet {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → NonvanishingLocus₃ h}
    {f : Y → ℂ} (hf : f ∈ IntegralContinuousFunctions h p) (j : ℕ) : (fun y => f y ^ j) ∈ IntegralContinuousFunctions h p := by
  rw [mem_bSet_iff_continuous_and_isIntegral] at hf ⊢
  have e : (fun y => f y ^ j) = f ^ j := funext fun y => (Pi.pow_apply f j y).symm
  rw [e]
  exact ⟨hf.1.pow j, hf.2.pow j⟩

theorem sum_eval_mul_pow_mem_bSet {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → NonvanishingLocus₃ h}
    (hp : Continuous p) {f : Y → ℂ} (hf : f ∈ IntegralContinuousFunctions h p) {d : ℕ} (a : Fin d → MvPolynomial (Fin n) ℂ) :
    (fun y => ∑ k : Fin d, eval (p y : Fin n → ℂ) (a k) * f y ^ (k : ℕ)) ∈ IntegralContinuousFunctions h p := by
  rw [mem_bSet_iff_continuous_and_isIntegral] at hf ⊢
  have hc : ∀ k, Continuous (fun y => eval (p y : Fin n → ℂ) (a k)) := fun k =>
    (MvPolynomial.continuous_eval (a k)).comp (continuous_subtype_val.comp hp)
  refine ⟨continuous_finsetSum _ (fun k _ => (hc k).mul (hf.1.pow _)), ?_⟩
  have e : (fun y => ∑ k : Fin d, eval (p y : Fin n → ℂ) (a k) * f y ^ (k : ℕ)) =
      ∑ k : Fin d, (fun y => eval (p y : Fin n → ℂ) (a k)) * f ^ (k : ℕ) := by
    funext y; simp [Finset.sum_apply]
  rw [e]
  refine IsIntegral.sum _ (fun k _ => IsIntegral.mul ?_ (hf.2.pow _))
  have hm : (fun y => eval (p y : Fin n → ℂ) (a k)) ∈ pullbackRegularFuns h p := ⟨a k, 0, fun y => by simp⟩
  exact isIntegral_algebraMap (R := pullbackRegularFuns h p) (A := Y → ℂ) (x := ⟨_, hm⟩)

open scoped Classical in
theorem artinReesFibreSeparation_disc {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} {p : Y → NonvanishingLocus₃ h}
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (f : Y → ℂ) {d : ℕ} (hd : 0 < d) (u : NonvanishingLocus₃ h) (t : Fin d → Y)
    (himg : (hfin u).toFinset = Finset.univ.image t) (hinj : Function.Injective t) :
    FibreDiscriminant p hfin f u = (Matrix.vandermonde (fun i => f (t i))).det ^ 2 := by
  unfold FibreDiscriminant
  rw [← Finset.prod_eq_multiset_prod, himg, Finset.prod_image (fun i _ j _ hij => hinj hij)]
  exact discr_prod_X_sub_C_eq_det_vandermonde_sq hd _

theorem artinReesFibreSeparation_smul_mulVec {Q : Type*} [CommRing Q] {d : ℕ} (a : Q) (M : Matrix (Fin d) (Fin d) Q) (v : Fin d → Q) :
    (a • M) *ᵥ v = a • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem artinReesFibreSeparation_cramer {Q : Type*} [CommRing Q] {d : ℕ} (Vq V'q Mq : Matrix (Fin d) (Fin d) Q) (c dD dD' : Q)
    (N1 N2 L : ℕ) (h1 : c ^ N1 * Vq.det ^ 2 = dD) (h3 : c ^ N2 * V'q.det ^ 2 = dD')
    (h2 : (c ^ L * dD) • V'q = c ^ N1 • (Vq * Mq)) (ε : Fin d → Q) :
    dD • ((c ^ (N1 + L) * dD') • (Vq.det • (Vq.adjugate *ᵥ ε)) -
        c ^ (N1 + N2) • (Mq *ᵥ (V'q.det • (V'q.adjugate *ᵥ ε)))) = 0 ∧
      Vq *ᵥ (Vq.det • (Vq.adjugate *ᵥ ε)) = Vq.det ^ 2 • ε := by
  have hα : Vq *ᵥ (Vq.det • (Vq.adjugate *ᵥ ε)) = Vq.det ^ 2 • ε := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, artinReesFibreSeparation_smul_mulVec,
      Matrix.one_mulVec, smul_smul, sq]
  have hα' : V'q *ᵥ (V'q.det • (V'q.adjugate *ᵥ ε)) = V'q.det ^ 2 • ε := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, artinReesFibreSeparation_smul_mulVec,
      Matrix.one_mulVec, smul_smul, sq]
  refine ⟨?_, hα⟩
  set α' := V'q.det • (V'q.adjugate *ᵥ ε) with hα'def
  set z := (c ^ (N1 + L) * dD') • (Vq.det • (Vq.adjugate *ᵥ ε)) - c ^ (N1 + N2) • (Mq *ᵥ α') with hz
  have e2 : c ^ (N1 + N2) • ((Vq * Mq) *ᵥ α') = (c ^ N2 * (c ^ L * dD)) • (V'q *ᵥ α') := by
    rw [pow_add, mul_comm (c ^ N1), ← smul_smul, ← artinReesFibreSeparation_smul_mulVec, ← h2, artinReesFibreSeparation_smul_mulVec,
      smul_smul]
  have hsc : (c ^ (N1 + L) * dD') * Vq.det ^ 2 = c ^ N2 * (c ^ L * dD) * V'q.det ^ 2 := by
    rw [← h1, ← h3]; ring
  have hVz : Vq *ᵥ z = 0 := by
    rw [hz, Matrix.mulVec_sub, Matrix.mulVec_smul, hα, Matrix.mulVec_smul, Matrix.mulVec_mulVec, e2, hα',
      smul_smul, smul_smul, hsc, sub_self]
  have hz0 : Vq.det • z = 0 := by
    rw [← Matrix.one_mulVec z, ← artinReesFibreSeparation_smul_mulVec, ← Matrix.adjugate_mul, ← Matrix.mulVec_mulVec, hVz,
      Matrix.mulVec_zero]
  rw [← h1, sq, ← mul_assoc, mul_smul, hz0, smul_zero]

open scoped Classical in
theorem artinReesFibreSeparation_sections {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → NonvanishingLocus₃ h}
    (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (x : NonvanishingLocus₃ h) (y0 : Y) {d : ℕ}
    (hd : Nat.card (p ⁻¹' {x}) = d) :
    ∃ (V : Set (Fin n → ℂ)) (S : Fin d → (Fin n → ℂ) → Y), IsOpen V ∧ (x : Fin n → ℂ) ∈ V ∧
      (∀ i, ContinuousOn (S i) V) ∧ (∀ i, ∀ w ∈ V, (p (S i w) : Fin n → ℂ) = w) ∧
      (∀ w ∈ V, ∃ hU : w ∈ NonvanishingLocus₃ h, (hfin ⟨w, hU⟩).toFinset = Finset.univ.image (fun i => S i w) ∧
        Function.Injective (fun i => S i w)) := by
  classical
  obtain ⟨U, I, _, s, hU, hxU, hs, hinj, himg⟩ := exists_local_sections_listing_fibres hp hfin x
  have hps : ∀ (u : U) (j : I), p (s j u) = u := by
    intro u j
    have := Finset.mem_image_of_mem (fun i => s i u) (Finset.mem_univ j)
    rw [← himg u, Set.Finite.mem_toFinset] at this
    exact Set.mem_singleton_iff.1 this
  have h1 : (hfin x).toFinset.card = d := by
    rw [← Set.ncard_eq_toFinset_card _ (hfin x), ← Nat.card_coe_set_eq]; exact hd
  have hcard : Fintype.card I = d := by
    rw [← h1, show (hfin x).toFinset = (hfin ((⟨x, hxU⟩ : U) : NonvanishingLocus₃ h)).toFinset from rfl, himg ⟨x, hxU⟩,
      Finset.card_image_of_injective _ (hinj _), Finset.card_univ]
  let e : Fin d ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  have hUh : IsOpen (NonvanishingLocus₃ h) := isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
  let V : Set (Fin n → ℂ) := {w | ∃ hw : w ∈ NonvanishingLocus₃ h, (⟨w, hw⟩ : NonvanishingLocus₃ h) ∈ U}
  have hV : V = Subtype.val '' U := by
    ext w; constructor
    · rintro ⟨hw, hu⟩; exact ⟨⟨w, hw⟩, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
  let S : Fin d → (Fin n → ℂ) → Y := fun i w =>
    if hw : ∃ hw : w ∈ NonvanishingLocus₃ h, (⟨w, hw⟩ : NonvanishingLocus₃ h) ∈ U then s (e i) ⟨⟨w, hw.fst⟩, hw.snd⟩ else y0
  have hS : ∀ i w (hw : w ∈ V), S i w = s (e i) ⟨⟨w, hw.fst⟩, hw.snd⟩ := fun i w hw => dif_pos hw
  refine ⟨V, S, by rw [hV]; exact hUh.isOpenMap_subtype_val U hU, ⟨x.2, hxU⟩, fun i => ?_, fun i w hw => ?_,
    fun w hw => ⟨hw.fst, ?_, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e1 : V.domRestrict (S i) = s (e i) ∘ (fun w : V => (⟨⟨w.1, w.2.fst⟩, w.2.snd⟩ : U)) := by
      funext w; exact hS i w.1 w.2
    rw [e1]
    exact (hs (e i)).comp (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _)
  · rw [hS i w hw, hps]
  · rw [show (hfin ⟨w, hw.fst⟩).toFinset = (hfin ((⟨⟨w, hw.fst⟩, hw.snd⟩ : U) : NonvanishingLocus₃ h)).toFinset from rfl,
      himg ⟨⟨w, hw.fst⟩, hw.snd⟩]
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨e.symm j, by rw [hS _ w hw]; simp⟩
    · rintro ⟨i, rfl⟩; exact ⟨e i, (hS i w hw).symm⟩
  · intro i j hij
    have hij' : s (e i) ⟨⟨w, hw.fst⟩, hw.snd⟩ = s (e j) ⟨⟨w, hw.fst⟩, hw.snd⟩ := by
      rw [← hS i w hw, ← hS j w hw]; exact hij
    exact e.injective (hinj _ hij')

end NonPolarizableAndCovers

end
