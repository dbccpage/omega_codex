import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.Mean
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.StrongApproximation

noncomputable section
namespace ArtinSoluble.C.Zeta.HeckeSeries₂
open NumberField IsDedekindDomain WithZero
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] (v : Pl K) {V : Set (Pl K)}

theorem exists_nat_small {γ : ℤᵐ⁰} (h : γ ≠ 0) : ∃ n : ℕ, 0 < n ∧ v.valuation K (n : K) < γ := by
  obtain ⟨n, a, b⟩ := exists_nat_lt v
  obtain ⟨k, hk⟩ := exists_pow_lt₀ b (Units.mk0 γ h)
  exact ⟨n ^ k, by positivity, by simpa using hk⟩

theorem approx' (hV : V.Finite) (γ : V → ℤᵐ⁰) (h : ∀ v, γ v ≠ 0) (x : V → K) :
    ∃ t : K, (∀ v : V, v.1.valuation K (t - x v) < γ v) ∧ ∀ v ∉ V, v.valuation K t ≤ 1 := by
  have := hV.fintype
  choose n a b using fun v : V => exists_nat_small v.1 (h v)
  obtain ⟨t, c, d⟩ := approx hV (c := (∏ v, n v : ℕ)) (Nat.cast_ne_zero.2 (Finset.prod_pos fun v _ => a v).ne') x
  exact ⟨t, fun v => ((c v).trans (val_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ v)))).trans_lt (b v),
    fun v h => (d v h).trans (val_nat _ _)⟩

theorem exists_part (hV : V.Finite) (a : K) : ∃ t : K, (∀ v ∈ V, v.valuation K (t - a) ≤ 1) ∧ ∀ v ∉ V, v.valuation K t ≤ 1 := by
  simpa using approx hV one_ne_zero fun _ => a

theorem psi_eq {t a : K} (h : ∀ v ∈ V, v.valuation K (t - a) ≤ 1) (h' : ∀ v ∉ V, v.valuation K t ≤ 1) :
    psi V a = Complex.exp (2 * Real.pi * Complex.I * Algebra.trace ℚ K t) := by
  have s := Classical.epsilon_spec (p := fun t : K => Near V 1 t a ∧ Near Vᶜ 1 t 0) ⟨t, by simpa [Near] using ⟨h, h'⟩⟩
  unfold psi
  generalize Classical.epsilon (α := K) _ = u at *
  simp only [Near, Nat.cast_one, map_one, sub_zero] at s
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (u - t) fun v => by
    by_cases m : v ∈ V
    · simpa using Valuation.map_sub_le _ (s.1 v m) (h v m)
    · exact Valuation.map_sub_le _ (s.2 v m) (h' v m)
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨Algebra.trace ℤ _ z, ?_⟩
  rw [show u = t + (z : K) by linear_combination -hz, map_add, ← Algebra.coe_trace_int]
  push_cast; ring

theorem psi_add (hV : V.Finite) (a b : K) : psi V (a + b) = psi V a * psi V b := by
  obtain ⟨t, h, h'⟩ := exists_part hV a
  obtain ⟨u, k, k'⟩ := exists_part hV b
  rw [psi_eq h h', psi_eq k k', psi_eq (t := t + u) (fun v m => ?_) fun v m => Valuation.map_add_le _ (h' v m) (k' v m)]
  · simp [mul_add, Complex.exp_add]
  · rw [add_sub_add_comm]; exact Valuation.map_add_le _ (h v m) (k v m)

theorem psi_eq_one {a : K} (h : ∀ v ∈ V, v.valuation K a ≤ 1) : psi V a = 1 := by
  simpa using psi_eq (V := V) (a := a) (t := 0) (by simpa using h) (by simp)

@[simp] theorem norm_psi (a : K) : ‖psi V a‖ = 1 := by simp [psi, Complex.norm_exp]

theorem psi_prod (s : Finset (Pl K)) (a : K) : psi (s : Set (Pl K)) a = ∏ v ∈ s, psi {v} a := by
  classical
  choose t h h' using fun v : Pl K => exists_part (Set.finite_singleton v) a
  rw [psi_eq (t := ∑ v ∈ s, t v) (fun v m => ?_) fun v m => Valuation.map_sum_le _ fun w k => h' w v (by rintro rfl; exact m k)]
  · simp [fun v => psi_eq (h v) (h' v), Finset.mul_sum, Complex.exp_sum]
  · rw [← Finset.sum_erase_add _ _ m, add_sub_assoc]
    exact Valuation.map_add_le _ (Valuation.map_sum_le _ fun w k => h' w v (Finset.ne_of_mem_erase k).symm) (h v v rfl)

theorem exists_psi_ne : ∃ b : K, psi {v} b ≠ 1 := by
  by_contra! H
  obtain ⟨d, d0, hd⟩ := (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)).isFractional
  have d0 : (d : K) ≠ 0 := by simpa using d0
  obtain ⟨x, hx⟩ := v.valuation_surjective K (exp 1)
  obtain ⟨t, h, h'⟩ := exists_part (Set.finite_singleton v) (x / d)
  obtain ⟨z, hz⟩ := hd t <| (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (one_ne_zero' (FractionalIdeal (𝓞 K)⁰ K))).2 fun o ho => by
    obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ho
    have := H (t * o)
    rw [psi_eq (t := t * o) (by simp) fun w m => by rw [map_mul]; exact mul_le_one' (h' w m) (val_int _ _)] at this
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 this
    rw [mul_comm, mul_left_inj' Complex.two_pi_I_ne_zero] at hn
    exact ⟨n, show (n : ℚ) = Algebra.trace ℚ K (t * o) by exact_mod_cast hn.symm⟩
  have : v.valuation K x ≤ 1 := by
    rw [show x = z - d * (t - x / d) by rw [show (z : K) = d * t from hz]; field_simp; ring]
    exact Valuation.map_sub_le _ (val_int _ _) (by rw [map_mul]; exact mul_le_one' (val_int _ _) (h v rfl))
  rw [hx, ← exp_zero, exp_le_exp] at this
  omega

@[simp] theorem val_unit (y : UnitsAt {v}) : v.valuation K y.1 = 1 := y.2 v rfl

theorem val_inv_sub (a b : UnitsAt {v}) : v.valuation K ((a.1 : K)⁻¹ - (b.1 : K)⁻¹) = v.valuation K (a.1 - b.1) := by
  rw [inv_sub_inv (Units.ne_zero _) (Units.ne_zero _), map_div₀, Valuation.map_sub_swap]; simp

def cong (γ : ℤᵐ⁰) : Subgroup (UnitsAt {v}) where
  carrier := {y | v.valuation K (y.1 - 1) ≤ γ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    show v.valuation K (a.1 * b.1 - 1) ≤ γ
    rw [show (a.1 * b.1 - 1 : K) = (a.1 - 1) * b.1 + (b.1 - 1) by ring]
    exact Valuation.map_add_le _ (by simpa using ha) hb
  inv_mem' {a} ha := by simpa using (val_inv_sub v a 1).trans_le ha

theorem mem_cong {γ y} : y ∈ cong v γ ↔ v.valuation K (y.1 - 1) ≤ γ := .rfl

theorem cong_eq {γ} {a b : UnitsAt {v}} : (a : _ ⧸ cong v γ) = b ↔ v.valuation K (a.1 - b.1) ≤ γ := by
  rw [QuotientGroup.eq_iff_div_mem, mem_cong]
  simp [div_sub_one]

theorem finite_cong {γ} (h : γ ≠ 0) : Finite (_ ⧸ cong v γ) := by
  obtain ⟨n, n0, hn⟩ := exists_nat_small v h
  choose z hz using fun y : UnitsAt {v} => v.exists_valuation_sub_lt_of_integer (val_unit v y).le (Units.mk0 γ h)
  have := (Ideal.span {(n : 𝓞 K)}).finiteQuotientOfFreeOfNeBot (by simpa using n0.ne')
  refine .of_injective (fun c => Ideal.Quotient.mk (Ideal.span {(n : 𝓞 K)}) (z c.out)) fun a b e => ?_
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
  have hu : (z a.out : K) - z b.out = n * u := by simpa using congrArg (algebraMap _ K) hu
  rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, cong_eq,
    show (a.out.1 - b.out.1 : K) = n * u - (z a.out - a.out.1) + (z b.out - b.out.1) by linear_combination hu]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ (hz _).le) (hz _).le
  rw [map_mul]; exact (mul_le_of_le_one_right' (val_int _ _)).trans hn.le

def gaussIntegrand (r : Kˣ → ℂ) (x : Kˣ) (y : UnitsAt {v}) : ℂ := r (x / y) * psi {v} (x / y.1)

def IsTrivialNearOne₂ (r : Kˣ →* ℂ) : Prop := ∃ γ ≠ 0, ∀ x : Kˣ, v.valuation K (x - 1) ≤ γ → v.valuation K x = 1 → r x = 1

variable {v} {r : Kˣ →* ℂ}

theorem IsTrivialNearOne₂.periods (h : IsTrivialNearOne₂ v r) (x : Kˣ) : ∃ γ ≠ 0, cong v γ ≤ periods (gaussIntegrand v r x) := by
  obtain ⟨γ, g0, h⟩ := h
  refine ⟨min γ (v.valuation K x)⁻¹, by simp [g0], fun u hu y => ?_⟩
  have a := le_min_iff.1 ((mem_cong v).1 (inv_mem hu))
  have e : (x / (y * u).1 : K) = x / y.1 + x / y.1 * (u⁻¹.1 - 1) := by push_cast; field_simp; ring
  rw [gaussIntegrand, gaussIntegrand, e, psi_add (Set.finite_singleton v), psi_eq_one (a := _ * _),
    show x / (y * u).1 = x / y.1 * u⁻¹.1 by simp [← div_eq_mul_inv, div_div], map_mul, h _ a.1 (val_unit _ _),
    mul_one, mul_one]
  rintro v rfl
  rw [map_mul]
  exact (mul_le_mul' le_rfl a.2).trans (by simp)

theorem IsTrivialNearOne₂.mean_congr (h : IsTrivialNearOne₂ v r) {x x' : Kˣ} (e : ord v x = ord v x') : mean (gaussIntegrand v r x) = mean (gaussIntegrand v r x') := by
  obtain ⟨u, rfl⟩ : ∃ u : UnitsAt {v}, x = x' * u :=
    ⟨⟨x'⁻¹ * x, QuotientGroup.eq.1 (mk_eq.2 (by simp [e]))⟩, by simp⟩
  obtain ⟨γ, g0, p⟩ := h.periods (x' * u)
  have := finite_cong v g0
  have k (y) : gaussIntegrand v r (x' * u) (y * u) = gaussIntegrand v r x' y := by simp [gaussIntegrand, mul_div_mul_right]
  simpa using mean_change p (f' := gaussIntegrand v r x') (fun w m y => by rw [← k, ← k, mul_right_comm, p m]) (· * u)
    (by simp) 1 (by simp [k])

theorem IsTrivialNearOne₂.mean_eq_zero (h : IsTrivialNearOne₂ v r) : ∃ N : ℤ, ∀ x : Kˣ, ord v x < N → mean (gaussIntegrand v r x) = 0 := by
  obtain ⟨b, hb⟩ := exists_psi_ne v
  have b0 : b ≠ 0 := by rintro rfl; exact hb (psi_eq_one (by simp))
  obtain ⟨δ, d0, hδ⟩ := id h
  refine ⟨ord v b + min 0 (log δ), fun x hx => ?_⟩
  obtain ⟨lt, le⟩ : v.valuation K (b / x) < 1 ∧ v.valuation K (b / x) ≤ δ := by
    rw [map_div₀, val_eq v b0, val_eq v x.ne_zero, ← exp_sub, ← exp_zero, ← exp_log d0, exp_lt_exp, exp_le_exp]; omega
  have ex (y : UnitsAt {v}) : ∃ u : UnitsAt {v}, (u.1 : K) = 1 + y.1 * (b / x) := by
    have := (v.valuation K).map_one_add_of_lt (x := y.1 * (b / x)) (by simpa using lt)
    exact ⟨⟨Units.mk0 (1 + y.1 * (b / x)) fun z => by simp [z] at this, by rintro _ rfl; exact this⟩, rfl⟩
  choose u hu using ex
  have inv (y) : (((y / u y).1 : Kˣ) : K)⁻¹ = (y.1 : K)⁻¹ + b / x := by
    push_cast; rw [inv_div, hu]; field_simp
  obtain ⟨γ, g0, p⟩ := h.periods x
  have := finite_cong v g0
  refine eq_zero_of_mul_eq_self_left hb (mean_change p p (fun y => y / u y) (fun a c e => ?_) _ fun y => ?_).symm
  · rw [cong_eq, ← val_inv_sub] at e ⊢
    rwa [inv, inv, add_sub_add_right_eq_sub] at e
  · have r1 := hδ (u y) (by simpa [hu] using le) (val_unit _ _)
    have : (x / (y / u y).1 : K) = x / y.1 + b := by rw [div_eq_mul_inv (x : K), inv]; field_simp
    rw [gaussIntegrand, gaussIntegrand, this, psi_add (Set.finite_singleton v)]
    simp [r1]; ring

variable (v r) in
def gauss (n : ℤ) : ℂ := vol {v} * mean (gaussIntegrand v r (ord_surj v n).choose)

theorem IsTrivialNearOne₂.gauss_ord (h : IsTrivialNearOne₂ v r) (x : Kˣ) : gauss v r (ord v x) = vol {v} * mean (gaussIntegrand v r x) := by
  rw [gauss, h.mean_congr (ord_surj v (ord v x)).choose_spec]

theorem IsTrivialNearOne₂.tsum_eq (h : IsTrivialNearOne₂ v r) : ∑' x : Kˣ ⧸ UnitsAt {v}, vol {v} * mean (gaussIntegrand v r x.out) = ∑' n, gauss v r n := by
  simp_rw [← h.gauss_ord]
  refine (Equiv.ofBijective (fun x : Kˣ ⧸ UnitsAt {v} => ord v x.out) ⟨fun a b e => ?_, fun n => ?_⟩).tsum_eq _
  · rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, mk_eq]; simpa using e
  · obtain ⟨x, rfl⟩ := ord_surj v n
    exact ⟨x, mk_eq.1 (QuotientGroup.out_eq' _) v rfl⟩

theorem IsTrivialNearOne₂.summable (h : IsTrivialNearOne₂ v r) {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ < 1) (n : ∀ x, ‖r x‖ = ρ ^ ord v x) : Summable (gauss v r) := by
  obtain ⟨N, hN⟩ := h.mean_eq_zero
  refine .of_nat_of_neg (.of_norm_bounded ((summable_geometric_of_lt_one r0 r1).mul_left ‖(vol {v} : ℂ)‖) fun k => ?_)
    (summable_of_ne_finset_zero (s := Finset.range (N.natAbs + 1)) fun k hk => ?_)
  · obtain ⟨x, hx : ord v x = k⟩ := ord_surj v k
    obtain ⟨γ, g0, p⟩ := h.periods x
    have := finite_cong v g0
    rw [← hx, h.gauss_ord, norm_mul]
    gcongr
    exact norm_mean_le p fun y => by simp [gaussIntegrand, n, hx, (ord_eq_zero v y.1.ne_zero).2 (val_unit v y)]
  · obtain ⟨x, hx : ord v x = -k⟩ := ord_surj v (-k)
    rw [← hx, h.gauss_ord, hN x (by rw [Finset.mem_range] at hk; omega), mul_zero]

theorem prod_gauss (s : Finset (Pl K)) (r : Pl K → Kˣ →* ℂ) (h : ∀ v, IsTrivialNearOne₂ v (r v)) (x : Kˣ) :
    ∏ v ∈ s, gauss v (r v) (ord v x) = vol (s : Set (Pl K)) *
      mean fun y : UnitsAt (s : Set (Pl K)) => (∏ v ∈ s, r v (x / y)) * psi (s : Set (Pl K)) (x / y.1) := by
  simp_rw [fun v => (h v).gauss_ord, Finset.prod_mul_distrib, psi_prod]
  congr 1
  · rw [← Complex.ofReal_prod]; simp only [vol, finprod_mem_singleton, finprod_mem_coe_finset]
  choose γ g0 p using fun v => (h v).periods x
  have le (v : s) : UnitsAt (s : Set (Pl K)) ≤ UnitsAt {v.1} := by rintro y m _ rfl; exact m _ v.2
  simp_rw [← Finset.prod_mul_distrib, ← s.prod_coe_sort]
  refine (mean_prod (fun v : s => Subgroup.inclusion (le v)) (fun v => cong v.1 (γ v)) (fun v => finite_cong _ (g0 _))
    (fun u => ?_) (fun v => gaussIntegrand v.1 (r v) x) fun v => p v).symm
  obtain ⟨t, ht, -⟩ := approx' s.finite_toSet (fun v => min (γ v) 1) (by simp [g0]) fun v => (u v).1
  have one (v : s) : v.1.valuation K t = 1 :=
    (Valuation.map_eq_of_sub_lt _ ((lt_min_iff.1 (ht v)).2.trans_eq (val_unit _ (u v)).symm)).trans (val_unit _ _)
  by_cases t0 : t = 0
  · exact ⟨1, fun v => absurd (one v) (by simp [t0])⟩
  · exact ⟨⟨Units.mk0 t t0, fun v m => one ⟨v, m⟩⟩, fun v => (cong_eq _).2 (lt_min_iff.1 (ht v)).1.le⟩

end ArtinSoluble.C.Zeta.HeckeSeries₂
