import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.SO.C
open MvPowerSeries Finsupp
section
variable {R σ : Type} [CommRing R] [DecidableEq σ] {F G : MvPowerSeries σ R}
theorem exists_eq_single_one_add_of_ne_zero {a : σ →₀ ℕ} {m : σ} (h : a m ≠ 0) : ∃ r, a = single m 1 + r :=
  exists_add_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))
theorem ad_c1 (n : σ) : coeff (single n 1) (F * G) =
    constantCoeff F * coeff (single n 1) G + coeff (single n 1) F * constantCoeff G := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.antidiagonal_succ]
  simp
theorem ad_c2 (hF : constantCoeff F = 0) (hG : constantCoeff G = 0) (m k : σ) :
    coeff (single m 1 + single k 1) (F * G) = ∑ q ∈ ({(single m 1, single k 1), (single k 1, single m 1)} : Finset ((σ →₀ ℕ) × (σ →₀ ℕ))),
      coeff q.1 F * coeff q.2 G := by
  rw [coeff_mul]
  refine (Finset.sum_subset (fun q hq => Finset.HasAntidiagonal.mem_antidiagonal.2 ?_) fun ⟨a, b⟩ hq hn => ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    exacts [rfl, add_comm _ _]
  have e : a + b = single m 1 + single k 1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  by_cases ha : a = 0
  · simp [ha, hF]
  by_cases hb : b = 0
  · simp [hb, hG]
  exfalso
  apply hn
  have key : ∀ a b : σ →₀ ℕ, a + b = single m 1 + single k 1 → a m ≠ 0 → b ≠ 0 → a = single m 1 ∧ b = single k 1 := by
    intro a b e h hb
    obtain ⟨r, rfl⟩ := exists_eq_single_one_add_of_ne_zero h
    rw [add_assoc, add_right_inj] at e
    have := congrArg degree e
    rw [map_add, degree_single] at this
    have h1 := mt (degree_eq_zero_iff b).1 hb
    have h2 := (degree_eq_zero_iff r).1 (by omega)
    subst h2
    exact ⟨add_zero _, (zero_add _).symm.trans e⟩
  by_cases h : a m = 0
  · have := DFunLike.congr_fun e m
    simp only [Finsupp.add_apply, single_eq_same] at this
    obtain ⟨rfl, rfl⟩ := key b a (add_comm a b ▸ e) (by omega) ha
    simp
  · obtain ⟨rfl, rfl⟩ := key a b e h hb
    simp
def adL (J : Ideal R) (n : ℕ) (F : MvPowerSeries σ R) : Prop := ∀ I : σ →₀ ℕ, I.degree < n → coeff I F ∈ J
theorem ad_mul {J : Ideal R} {n : ℕ} (h : adL J n F) : adL J n (F * G) := fun I hI => by
  rw [coeff_mul]
  refine sum_mem fun q hq => J.mul_mem_right _ (h _ ?_)
  have := congrArg degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hq)
  rw [map_add] at this
  omega
theorem ad_reg {J : Ideal R} {n : ℕ} {m : σ} (h0 : constantCoeff F = 0) (hu : IsUnit (coeff (single m 1) F))
    (h : adL J (n + 1) (F * G)) : adL J n G := by
  intro I
  induction' e : 2 * I.degree - I m using Nat.strong_induction_on with N ih generalizing I
  intro hI
  have h1 := h (single m 1 + I) (by rw [map_add, degree_single]; omega)
  rw [coeff_mul, ← Finset.add_sum_erase _ _ (Finset.HasAntidiagonal.mem_antidiagonal.2 (rfl : (single m 1, I).1 + (single m 1, I).2 = _)),
    J.add_mem_iff_left, J.unit_mul_mem_iff_mem hu] at h1
  · exact h1
  refine sum_mem fun ⟨a, b⟩ hq => ?_
  obtain ⟨hn, hq⟩ := Finset.mem_erase.1 hq
  have e1 : a + b = single m 1 + I := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  by_cases ha : a = 0
  · simp [ha, h0]
  have e2 := congrArg degree e1
  have e3 := DFunLike.congr_fun e1 m
  simp only [map_add, degree_single, Finsupp.add_apply, single_eq_same] at e2 e3
  have h2 := mt (degree_eq_zero_iff a).1 ha
  have h3 := a.le_degree m
  have h4 := b.le_degree m
  have h5 := I.le_degree m
  refine J.mul_mem_left _ (ih _ ?_ b rfl (by omega))
  by_contra hc
  obtain ⟨r, rfl⟩ := exists_eq_single_one_add_of_ne_zero (a := a) (m := m) (by omega)
  rw [map_add, degree_single] at e2 h3
  simp only [Finsupp.add_apply, single_eq_same] at e3 h3
  have h6 := r.le_degree m
  have := (degree_eq_zero_iff r).1 (by omega)
  subst this
  rw [add_zero, add_right_inj] at e1
  exact hn (by rw [e1, add_zero])
def adE (i : σ) (F : MvPowerSeries σ R) : MvPowerSeries σ R := fun d => (d i : R) * coeff d F
omit [DecidableEq σ] in
theorem adE_co (i : σ) (d) : coeff d (adE i F) = (d i : R) * coeff d F := rfl
theorem adE_mul (i : σ) : adE i (F * G) = adE i F * G + F * adE i G := by
  ext d
  simp only [adE_co, map_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, Finsupp.add_apply, Nat.cast_add]
  ring
theorem adE_X {i j : σ} (h : j ≠ i) : adE i (1 + X j : MvPowerSeries σ R) = 0 := by
  ext d
  rw [adE_co, map_add, coeff_one, coeff_X, map_zero]
  split_ifs with h1 h2 h2
  · simp [h1]
  · simp [h1]
  · simp [h2, h]
  · simp
theorem ad_wedge [IsLocalRing R] {h : ℕ} (h2 : 2 ≤ h) (J : Ideal R) (a b f : Fin h ⊕ Fin h → R)
    (hu : IsUnit (∑ i, a i * f i)) (hb : ∑ i, b i * f i ∈ J)
    (w1 : ∀ j k, k ≠ j → a k * b j.swap - b k * a j.swap ∈ J)
    (w2 : ∀ j k, k ≠ j → a k * b k.swap - b k * a k.swap ∈ J → a j * b j.swap - b j * a j.swap ∈ J) :
    (∃ m, IsUnit (a m)) ∧ ∀ n, b n ∈ J := by
  obtain ⟨m, hm⟩ : ∃ m, IsUnit (a m) := by
    by_contra hc
    exact (sum_mem fun i _ => (IsLocalRing.maximalIdeal R).mul_mem_right _ (fun h => hc ⟨i, h⟩) :
      ∑ i, a i * f i ∈ IsLocalRing.maximalIdeal R) hu
  have w3 : ∀ n, n ≠ m.swap → a m * b n - b m * a n ∈ J := fun n hn => by
    have := w1 n.swap m (fun e => hn (by rw [e, Sum.swap_swap]))
    rwa [Sum.swap_swap] at this
  obtain ⟨k, k1, k2⟩ : ∃ k, k ≠ m ∧ k ≠ m.swap := by
    have : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.2 h2
    rcases m with m | m <;> obtain ⟨k, hk⟩ := exists_ne m <;> exact ⟨.inl k, by simp [hk], by simp [hk]⟩
  have w4 : ∀ n, a m * b n - b m * a n ∈ J := fun n => by
    by_cases hn : n = m.swap
    · subst hn
      refine w2 m k k1 ((J.unit_mul_mem_iff_mem hm).1 ?_)
      convert sub_mem (J.mul_mem_left (a k) (w3 k.swap fun e => k1 (Sum.swap_leftInverse.injective e)))
        (J.mul_mem_left (a k.swap) (w3 k k2)) using 1
      ring
    · exact w3 n hn
  have w5 : b m ∈ J := by
    rw [← J.unit_mul_mem_iff_mem hu]
    convert sub_mem (J.mul_mem_left (a m) hb) (sum_mem fun n (_ : n ∈ Finset.univ) => J.mul_mem_right (f n) (w4 n)) using 1
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact ⟨⟨m, hm⟩, fun n => (J.unit_mul_mem_iff_mem hm).1 (by simpa using add_mem (w4 n) (J.mul_mem_right (a n) w5))⟩
def adS {h : ℕ} : Fin h ⊕ Fin h → R := Sum.elim 1 (-1)
omit [DecidableEq σ] in
theorem adS_u {h : ℕ} (j : Fin h ⊕ Fin h) : IsUnit (adS j : R) := by cases j <;> simp [adS]
omit [DecidableEq σ] in
theorem ad_mu {h : ℕ} (Y : Fin h ⊕ Fin h → R) (j k : Fin h ⊕ Fin h) :
    SurfaceGroupOuterActions.mu Y (Pi.single j.swap (adS j * Y k) - Pi.single k.swap (adS k * Y j)) = 0 := by
  have e : ∀ (j : Fin h ⊕ Fin h) t, SurfaceGroupOuterActions.mu Y (Pi.single j.swap (adS j * t)) = Y j * t := fun j t => by
    cases j <;> simp [SurfaceGroupOuterActions.mu, adS, Pi.single_apply]
  have s : ∀ u v, SurfaceGroupOuterActions.mu Y (u - v) = SurfaceGroupOuterActions.mu Y u - SurfaceGroupOuterActions.mu Y v := fun u v => by
    simp only [SurfaceGroupOuterActions.mu, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [s, e, e, mul_comm, sub_self]
end
def adJ (p : ℕ) [Fact p.Prime] (ε : ℝ) (h : 0 ≤ ε) : Ideal ℤ_[p] where
  carrier := {a | ‖a‖ ≤ ε}
  add_mem' ha hb := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simpa using h
  smul_mem' c a ha := by
    rw [smul_eq_mul, Set.mem_setOf_eq, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.norm_le_one).trans ha
end ProPGrothendieck.SO.C
