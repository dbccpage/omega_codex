import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.RootsCovering

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical

theorem cont_eval₂ {A T : Type} [CommRing A] [TopologicalSpace T] (φ : T → A →+* ℂ)
    (hφ : ∀ a, Continuous fun t => φ t a) (p : Polynomial A) :
    Continuous fun q : T × ℂ => p.eval₂ (φ q.1) q.2 := by
  have : (fun q : T × ℂ => p.eval₂ (φ q.1) q.2) =
      fun q => ∑ i ∈ Finset.range (p.natDegree + 1), φ q.1 (p.coeff i) * q.2 ^ i := by
    funext q; exact Polynomial.eval₂_eq_sum_range _ _
  rw [this]
  exact continuous_finsetSum _ fun i _ => ((hφ _).comp continuous_fst).mul (continuous_snd.pow i)

theorem cont_eval₂₂ {A T : Type} [CommRing A] [TopologicalSpace T] (φ : T → A →+* ℂ)
    (hφ : ∀ a, Continuous fun t => φ t a) (r : Polynomial (Polynomial A)) :
    Continuous fun q : (T × ℂ) × ℂ => r.eval₂ (Polynomial.eval₂RingHom (φ q.1.1) q.1.2) q.2 := by
  have : (fun q : (T × ℂ) × ℂ => r.eval₂ (Polynomial.eval₂RingHom (φ q.1.1) q.1.2) q.2) =
      fun q => ∑ i ∈ Finset.range (r.natDegree + 1), (r.coeff i).eval₂ (φ q.1.1) q.1.2 * q.2 ^ i := by
    funext q; rw [Polynomial.eval₂_eq_sum_range]; rfl
  rw [this]
  exact continuous_finsetSum _ fun i _ =>
    ((cont_eval₂ φ hφ _).comp continuous_fst).mul (continuous_snd.pow i)

def PolynomialDividedDifference (c : ℕ → ℂ) (N : ℕ) (z z' : ℂ) : ℂ :=
  ∑ i ∈ Finset.range N, c i * ∑ j ∈ Finset.range i, z ^ j * z' ^ (i - 1 - j)

theorem polynomialDividedDifference_sub (c : ℕ → ℂ) (N : ℕ) (z z' : ℂ) :
    (∑ i ∈ Finset.range N, c i * z ^ i) - (∑ i ∈ Finset.range N, c i * z' ^ i) =
      PolynomialDividedDifference c N z z' * (z - z') := by
  unfold PolynomialDividedDifference
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, mul_assoc, geom_sum₂_mul]

theorem polynomialDividedDifference_diag (c : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    PolynomialDividedDifference c N z z = ∑ i ∈ Finset.range N, c i * ((i : ℂ) * z ^ (i - 1)) := by
  unfold PolynomialDividedDifference
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => z ^ (i - 1)) (fun j hj => by
    rw [← pow_add]; congr 1; have := Finset.mem_range.1 hj; omega)]
  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem polynomialDividedDifference_cont {T : Type} [TopologicalSpace T] (c : ℕ → T → ℂ) (hc : ∀ i, Continuous (c i))
    (N : ℕ) : Continuous fun q : T × ℂ × ℂ => PolynomialDividedDifference (fun i => c i q.1) N q.2.1 q.2.2 := by
  unfold PolynomialDividedDifference
  refine continuous_finsetSum _ fun i _ => ((hc i).comp continuous_fst).mul ?_
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_fst.comp continuous_snd).pow j).mul ((continuous_snd.comp continuous_snd).pow _)

theorem eval_eq_sum_range_of_natDegree_eq (P : Polynomial ℂ) {n : ℕ} (h : P.natDegree = n) (z : ℂ) :
    P.eval z = ∑ i ∈ Finset.range (n + 1), P.coeff i * z ^ i := by
  rw [Polynomial.eval_eq_sum_range, h]

theorem eval_derivative_eq_dividedDifference (P : Polynomial ℂ) {n : ℕ} (h : P.natDegree = n) (z : ℂ) :
    (Polynomial.derivative P).eval z = PolynomialDividedDifference (fun i => P.coeff i) (n + 1) z z := by
  rw [polynomialDividedDifference_diag, Polynomial.derivative_eval, Polynomial.sum_over_range, h]
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro m; simp

theorem norm_root_le_of_monic₂ (p : Polynomial ℂ) (hp : p.Monic) (z : ℂ) (hz : p.eval z = 0) :
    ‖z‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  have hS : 0 ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases h1 : ‖z‖ ≤ 1
  · linarith
  push Not at h1
  have hN : p.natDegree ≠ 0 := by
    intro h0
    have : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp h0
    rw [this, Polynomial.eval_one] at hz
    exact one_ne_zero hz
  have hsum : p.eval z = z ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i := by
    conv_lhs => rw [hp.as_sum]
    simp [Polynomial.eval_finsetSum]
  rw [hsum, add_eq_zero_iff_eq_neg] at hz
  have h2 : ‖z‖ ^ p.natDegree ≤
      (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) * ‖z‖ ^ (p.natDegree - 1) := by
    rw [← norm_pow, hz, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1.le (by have := Finset.mem_range.1 hi; omega)) (norm_nonneg _)
  have h3 : ‖z‖ ^ p.natDegree = ‖z‖ * ‖z‖ ^ (p.natDegree - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [h3] at h2
  have h4 : 0 < ‖z‖ ^ (p.natDegree - 1) := by positivity
  have := le_of_mul_le_mul_right h2 h4
  linarith

def FamilyDividedDifference {T : Type} (P : T → Polynomial ℂ) (n : ℕ) (q : T × ℂ × ℂ) : ℂ :=
  PolynomialDividedDifference (fun i => (P q.1).coeff i) (n + 1) q.2.1 q.2.2

theorem exists_continuous_local_simple_root {T : Type} [TopologicalSpace T] (n : ℕ) (P : T → Polynomial ℂ)
    (hm : ∀ t, (P t).Monic) (hdeg : ∀ t, (P t).natDegree = n)
    (hc : ∀ i, Continuous fun t => (P t).coeff i)
    (t0 : T) (z0 : ℂ) (h0 : (P t0).eval z0 = 0) (h1 : (Polynomial.derivative (P t0)).eval z0 ≠ 0)
    (V : Set (T × ℂ)) (hV : V ∈ nhds (t0, z0)) :
    ∃ U : Set T, IsOpen U ∧ t0 ∈ U ∧ ∃ ε > 0, ∃ r : T → ℂ, ContinuousOn r U ∧
      (∀ t ∈ U, ∀ z, dist z z0 < ε → (t, z) ∈ V) ∧
      (∀ t ∈ U, (P t).eval (r t) = 0 ∧ dist (r t) z0 < ε) ∧
      (∀ t ∈ U, ∀ z, dist z z0 < ε → (P t).eval z = 0 → z = r t) := by
  have hDc : Continuous (FamilyDividedDifference P n) := polynomialDividedDifference_cont (fun i t => (P t).coeff i) hc (n + 1)
  have hsub : ∀ t z z', (P t).eval z - (P t).eval z' = FamilyDividedDifference P n (t, z, z') * (z - z') := by
    intro t z z'
    rw [eval_eq_sum_range_of_natDegree_eq (P t) (hdeg t), eval_eq_sum_range_of_natDegree_eq (P t) (hdeg t)]
    exact polynomialDividedDifference_sub _ _ _ _
  have hcz : Continuous fun q : T × ℂ => (P q.1).eval q.2 := by
    have : (fun q : T × ℂ => (P q.1).eval q.2) =
        fun q => ∑ i ∈ Finset.range (n + 1), (P q.1).coeff i * q.2 ^ i := by
      funext q; exact eval_eq_sum_range_of_natDegree_eq (P q.1) (hdeg q.1) q.2
    rw [this]
    exact continuous_finsetSum _ fun i _ => ((hc i).comp continuous_fst).mul (continuous_snd.pow i)
  have hD0 : FamilyDividedDifference P n (t0, z0, z0) ≠ 0 := by
    have : FamilyDividedDifference P n (t0, z0, z0) = (Polynomial.derivative (P t0)).eval z0 :=
      (eval_derivative_eq_dividedDifference (P t0) (hdeg t0) z0).symm
    rw [this]; exact h1
  have hev : ∀ᶠ q in nhds (t0, (z0, z0)), FamilyDividedDifference P n q ≠ 0 ∧ (q.1, q.2.1) ∈ V := by
    refine (hDc.continuousAt.eventually_ne hD0).and ?_
    have hcm : Continuous fun q : T × ℂ × ℂ => (q.1, q.2.1) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    exact hcm.continuousAt.preimage_mem_nhds hV
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hprod⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hpb
  have key : ∀ t, pa t → ∀ z z', dist z z0 < δ → dist z' z0 < δ →
      FamilyDividedDifference P n (t, z, z') ≠ 0 ∧ (t, z) ∈ V := by
    intro t ht z z' hz hz'
    exact hprod ht (hδb (by rw [Prod.dist_eq]; exact max_lt hz hz'))
  have huniq : ∀ t, pa t → ∀ z z', dist z z0 < δ → dist z' z0 < δ → (P t).eval z = 0 →
      (P t).eval z' = 0 → z = z' := by
    intro t ht z z' hz hz' e1 e2
    have h3 := hsub t z z'
    rw [e1, e2, sub_zero, eq_comm, mul_eq_zero] at h3
    rcases h3 with h | h
    · exact absurd h (key t ht z z' hz hz').1
    · exact sub_eq_zero.1 h
  have hεpos : 0 < δ / 2 := by positivity
  have hcz0 : Continuous fun t => (P t).eval z0 := hcz.comp (continuous_id.prodMk continuous_const)
  set U := interior {t | pa t} ∩ {t | ‖(P t).eval z0‖ < (δ / 2) ^ n} with hU
  have hUo : IsOpen U := isOpen_interior.inter (isOpen_lt hcz0.norm continuous_const)
  have hpaU : ∀ t ∈ U, pa t := fun t ht => interior_subset ht.1
  have hex : ∀ t, ∃ w : ℂ, t ∈ U → (P t).eval w = 0 ∧ dist w z0 < δ / 2 := by
    intro t
    by_cases ht : t ∈ U
    · obtain ⟨w, hw, hwd⟩ := A1roots_exists_root_near (P t) (hm t) z0 (δ / 2) hεpos
        (by rw [hdeg t]; exact ht.2)
      exact ⟨w, fun _ => ⟨hw, hwd⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose r hr using hex
  have ht0 : t0 ∈ U := by
    refine ⟨mem_interior_iff_mem_nhds.2 hpa, ?_⟩
    show ‖(P t0).eval z0‖ < (δ / 2) ^ n
    rw [h0, norm_zero]; positivity
  refine ⟨U, hUo, ht0, δ / 2, hεpos, r, ?_, fun t ht z hz => (key t (hpaU t ht) z z (by linarith)
    (by linarith)).2, fun t ht => hr t ht, fun t ht z hz hz0 => huniq t (hpaU t ht) z (r t)
    (by linarith) (by linarith [(hr t ht).2]) hz0 (hr t ht).1⟩
  intro t1 ht1
  refine (Metric.continuousAt_iff'.2 fun η hη => ?_).continuousWithinAt
  have hη' : 0 < min η (δ / 2 - dist (r t1) z0) := lt_min hη (by linarith [(hr t1 ht1).2])
  have hc1 : Continuous fun t => (P t).eval (r t1) := hcz.comp (continuous_id.prodMk continuous_const)
  have hev1 : ∀ᶠ t in nhds t1, ‖(P t).eval (r t1)‖ < (min η (δ / 2 - dist (r t1) z0)) ^ n := by
    have : ‖(P t1).eval (r t1)‖ < (min η (δ / 2 - dist (r t1) z0)) ^ n := by
      rw [(hr t1 ht1).1, norm_zero]; positivity
    exact (isOpen_lt hc1.norm continuous_const).mem_nhds this
  filter_upwards [hev1, hUo.mem_nhds ht1] with t ht htU
  obtain ⟨w, hw, hwd⟩ := A1roots_exists_root_near (P t) (hm t) (r t1) _ hη' (by rw [hdeg t]; exact ht)
  have hwz : dist w z0 < δ / 2 := by
    have := dist_triangle w (r t1) z0
    have : min η (δ / 2 - dist (r t1) z0) ≤ δ / 2 - dist (r t1) z0 := min_le_right _ _
    linarith
  have hwr : w = r t := huniq t (hpaU t htU) w (r t) (by linarith) (by linarith [(hr t htU).2]) hw
    (hr t htU).1
  rw [← hwr]
  exact lt_of_lt_of_le hwd (min_le_left _ _)

end NonPolarizableAndCovers

end
