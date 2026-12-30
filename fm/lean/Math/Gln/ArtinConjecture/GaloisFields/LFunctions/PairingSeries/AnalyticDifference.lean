import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
set_option autoImplicit false
open NumberField Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.brT
open ArtinGalois.Pair

variable {F : Type} [Field F] [NumberField F]

theorem two_le_q (w : RamanujanSelberg.Pl F) : (2 : ℝ) ≤ RamanujanSelberg.q w := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  show ((2 : ℕ) : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ)
  exact_mod_cast (show 2 ≤ Ideal.absNorm w.asIdeal by omega)

theorem q_pos (w : RamanujanSelberg.Pl F) : (0 : ℝ) < RamanujanSelberg.q w := lt_of_lt_of_le two_pos (two_le_q w)

theorem bd_nonneg {ϑ : ℝ} {x : Dat F} (h : Bd ϑ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v m, 0 < m → ‖x v m‖ ≤ C * (RamanujanSelberg.q v : ℝ) ^ ((1 / 2 - ϑ) * m) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg _, fun v m hm => (hC v m hm).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (q_pos v).le _)

theorem norm_term (x y : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) :
    ‖term x y z p‖ = ‖x p.1 (p.2 + 1)‖ * ‖y p.1 (p.2 + 1)‖ /
      ((p.2 + 1 : ℝ) * (RamanujanSelberg.q p.1 : ℝ) ^ ((p.2 + 1 : ℝ) * (1 + z.re))) := by
  have hm : ‖((p.2 : ℂ) + 1)‖ = (p.2 : ℝ) + 1 := by
    rw [show ((p.2 : ℂ) + 1) = ((p.2 + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]; push_cast; rfl
  simp only [term, norm_div, norm_mul, norm_star, norm_cpow_eq_rpow_re_of_pos (q_pos p.1), hm]
  congr 3
  simp [Complex.mul_re]

theorem term_le {ϑ Cx Cy : ℝ} {x y : Dat F} (hx : ∀ v m, 0 < m → ‖x v m‖ ≤ Cx * (RamanujanSelberg.q v : ℝ) ^ ((1 / 2 - ϑ) * m))
    (hy : ∀ v m, 0 < m → ‖y v m‖ ≤ Cy * (RamanujanSelberg.q v : ℝ) ^ ((1 / 2 - ϑ) * m)) (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy)
    (z : ℂ) (hz : -ϑ ≤ z.re) (p : RamanujanSelberg.Pl F × ℕ) :
    ‖term x y z p‖ ≤ Cx * Cy * ((RamanujanSelberg.q p.1 : ℝ) ^ (-ϑ)) ^ (p.2 + 1) := by
  rw [norm_term]
  have hq := q_pos p.1
  have hq1 : (1 : ℝ) ≤ RamanujanSelberg.q p.1 := by linarith [two_le_q p.1]
  have e1 := hx p.1 (p.2 + 1) (Nat.succ_pos _)
  have e2 := hy p.1 (p.2 + 1) (Nat.succ_pos _)
  push_cast at e1 e2
  set m : ℝ := (p.2 : ℝ) + 1 with hmdef
  set Q : ℝ := (RamanujanSelberg.q p.1 : ℝ) with hQ
  have hm : 1 ≤ m := by rw [hmdef]; linarith [(Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)]
  have den : Q ^ (m * (1 - ϑ)) ≤ m * Q ^ (m * (1 + z.re)) := by
    refine (Real.rpow_le_rpow_of_exponent_le hq1 (show m * (1 - ϑ) ≤ m * (1 + z.re) by nlinarith)).trans ?_
    exact le_mul_of_one_le_left (Real.rpow_nonneg hq.le _) hm
  have hh : Q ^ ((1 / 2 - ϑ) * m) * Q ^ ((1 / 2 - ϑ) * m) = Q ^ (-ϑ * m) * Q ^ (m * (1 - ϑ)) := by
    rw [← Real.rpow_add hq, ← Real.rpow_add hq]; ring_nf
  have hr : (Q ^ (-ϑ)) ^ (p.2 + 1) = Q ^ (-ϑ * m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; push_cast; rfl
  rw [hr, div_le_iff₀ (by positivity)]
  calc ‖x p.1 (p.2 + 1)‖ * ‖y p.1 (p.2 + 1)‖ ≤ (Cx * Q ^ ((1 / 2 - ϑ) * m)) * (Cy * Q ^ ((1 / 2 - ϑ) * m)) :=
        mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
    _ = Cx * Cy * Q ^ (-ϑ * m) * Q ^ (m * (1 - ϑ)) := by
        rw [mul_mul_mul_comm, hh]; ring
    _ ≤ Cx * Cy * Q ^ (-ϑ * m) * (m * Q ^ (m * (1 + z.re))) :=
        mul_le_mul_of_nonneg_left den (by positivity)

theorem term_summable {x y : Dat F} (hx : Conv x) (hy : Conv y) (z : ℂ) (hz : 0 < z.re) :
    Summable (term x y z) := by
  refine Summable.of_norm_bounded ((hx _ hz).add (hy _ hz)) fun p => ?_
  simp only [norm_term, Complex.ofReal_re]
  have h1 : ‖x p.1 (p.2 + 1)‖ * ‖y p.1 (p.2 + 1)‖ ≤
      ‖x p.1 (p.2 + 1)‖ * ‖x p.1 (p.2 + 1)‖ + ‖y p.1 (p.2 + 1)‖ * ‖y p.1 (p.2 + 1)‖ := by
    nlinarith [sq_nonneg (‖x p.1 (p.2 + 1)‖ - ‖y p.1 (p.2 + 1)‖), norm_nonneg (x p.1 (p.2 + 1)),
      norm_nonneg (y p.1 (p.2 + 1))]
  have hq := q_pos p.1
  rw [← add_div]
  gcongr

def DifferingPlaces (a a' b b' : Dat F) : Set (RamanujanSelberg.Pl F) := {v | ¬ ∀ m, 0 < m → a v m = b v m ∧ a' v m = b' v m}

theorem Sd_finite {a a' b b' : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces a' b') : (DifferingPlaces a a' b b').Finite := by
  have := h.and h'
  rw [Filter.eventually_cofinite] at this
  refine this.subset fun v hv => ?_
  simp only [DifferingPlaces, Set.mem_ofPred_eq] at hv ⊢
  exact fun H => hv fun m hm => ⟨H.1 m hm, H.2 m hm⟩

def dt (a a' b b' : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) : ℂ := term b b' z p - term a a' z p

theorem dt_eq_zero_of_not_mem_Sd (a a' b b' : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) (hp : p.1 ∉ DifferingPlaces a a' b b') :
    dt a a' b b' z p = 0 := by
  simp only [DifferingPlaces, Set.mem_ofPred_eq, not_not] at hp
  obtain ⟨e1, e2⟩ := hp (p.2 + 1) (Nat.succ_pos _)
  simp [dt, term, e1, e2]

def D (a a' b b' : Dat F) (z : ℂ) : ℂ := ∑' p, dt a a' b b' z p

theorem exists_summable_bound_norm_dt {ϑ : ℝ} (hϑ : 0 < ϑ) {a a' b b' : Dat F} (ha : Bd ϑ a) (ha' : Bd ϑ a') (hb : Bd ϑ b)
    (hb' : Bd ϑ b') (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces a' b') :
    ∃ u : RamanujanSelberg.Pl F × ℕ → ℝ, Summable u ∧ ∀ p z, -ϑ ≤ z.re → ‖dt a a' b b' z p‖ ≤ u p := by
  obtain ⟨Ca, hCa0, hCa⟩ := bd_nonneg ha
  obtain ⟨Ca', hCa0', hCa'⟩ := bd_nonneg ha'
  obtain ⟨Cb, hCb0, hCb⟩ := bd_nonneg hb
  obtain ⟨Cb', hCb0', hCb'⟩ := bd_nonneg hb'
  have hS := Sd_finite h h'
  set K : ℝ := Cb * Cb' + Ca * Ca' with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨fun p => if p.1 ∈ DifferingPlaces a a' b b' then K * ((RamanujanSelberg.q p.1 : ℝ) ^ (-ϑ)) ^ (p.2 + 1) else 0, ?_, ?_⟩
  · have hnn : 0 ≤ fun p : RamanujanSelberg.Pl F × ℕ =>
        if p.1 ∈ DifferingPlaces a a' b b' then K * ((RamanujanSelberg.q p.1 : ℝ) ^ (-ϑ)) ^ (p.2 + 1) else 0 := by
      intro p
      have := q_pos p.1
      dsimp only
      split_ifs
      · positivity
      · exact le_refl _
    refine (summable_prod_of_nonneg hnn).2 ⟨fun v => ?_, ?_⟩
    · by_cases hv : v ∈ DifferingPlaces a a' b b'
      · simp only [hv, if_true]
        have h0 : 0 ≤ (RamanujanSelberg.q v : ℝ) ^ (-ϑ) := Real.rpow_nonneg (q_pos v).le _
        have h1 : (RamanujanSelberg.q v : ℝ) ^ (-ϑ) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by linarith [two_le_q v]) (by linarith)
        exact ((summable_geometric_of_lt_one h0 h1).mul_left (K * (RamanujanSelberg.q v : ℝ) ^ (-ϑ))).congr
          fun n => by ring
      · simp only [hv, if_false]; exact summable_zero
    · refine summable_of_ne_finset_zero (s := hS.toFinset) fun v hv => ?_
      rw [Set.Finite.mem_toFinset] at hv
      simp [hv]
  · intro p z hz
    by_cases hp : p.1 ∈ DifferingPlaces a a' b b'
    · simp only [hp, if_true]
      refine (norm_sub_le _ _).trans ?_
      have e1 := term_le hCb hCb' hCb0 hCb0' z hz p
      have e2 := term_le hCa hCa' hCa0 hCa0' z hz p
      calc _ ≤ Cb * Cb' * ((RamanujanSelberg.q p.1 : ℝ) ^ (-ϑ)) ^ (p.2 + 1) + Ca * Ca' * ((RamanujanSelberg.q p.1 : ℝ) ^ (-ϑ)) ^ (p.2 + 1) :=
            add_le_add e1 e2
        _ = _ := by ring
    · simp only [hp, if_false, dt_eq_zero_of_not_mem_Sd a a' b b' z p hp, norm_zero, le_refl]

theorem differentiable_dt (a a' b b' : Dat F) (p : RamanujanSelberg.Pl F × ℕ) : Differentiable ℂ fun z => dt a a' b b' z p := by
  have hq : ((RamanujanSelberg.q p.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (q_pos _).ne'
  have key : ∀ x y : Dat F, Differentiable ℂ fun z => term x y z p := by
    intro x y z
    unfold term
    refine DifferentiableAt.div (differentiableAt_const _) ?_ ?_
    · exact (differentiableAt_const _).mul (((differentiableAt_const _).mul
        ((differentiableAt_const _).add differentiableAt_id)).const_cpow (Or.inl hq))
    · refine mul_ne_zero (Nat.cast_add_one_ne_zero p.2) fun h0 => hq ?_
      exact ((Complex.cpow_eq_zero_iff _ _).1 h0).1
  exact (key b b').sub (key a a')

theorem D_analytic {ϑ : ℝ} (hϑ : 0 < ϑ) {a a' b b' : Dat F} (ha : Bd ϑ a) (ha' : Bd ϑ a') (hb : Bd ϑ b)
    (hb' : Bd ϑ b') (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces a' b') :
    AnalyticOnNhd ℂ (D a a' b b') {z | -ϑ < z.re} := by
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_norm_dt hϑ ha ha' hb hb' h h'
  have ho : IsOpen {z : ℂ | -ϑ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ ho
  exact differentiableOn_tsum_of_summable_norm hu (fun p => (differentiable_dt a a' b b' p).differentiableOn) ho
    (fun p w hw => hle p w (le_of_lt hw))

theorem Z_eq {ϑ : ℝ} (hϑ : 0 < ϑ) {a a' b b' : Dat F} (ha : Bd ϑ a) (ha' : Bd ϑ a') (hb : Bd ϑ b)
    (hb' : Bd ϑ b') (hc : Conv a) (hc' : Conv a') (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces a' b') (z : ℂ) (hz : 0 < z.re) :
    Z b b' z = Z a a' z + D a a' b b' z := by
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_norm_dt hϑ ha ha' hb hb' h h'
  have h1 := term_summable hc hc' z hz
  have h2 : Summable (fun p => dt a a' b b' z p) :=
    Summable.of_norm_bounded hu (fun p => hle p z (by linarith))
  unfold Z D
  rw [← h1.tsum_add h2]
  congr 1; funext p; simp [dt]

end ArtinGaloisProofs.brT
