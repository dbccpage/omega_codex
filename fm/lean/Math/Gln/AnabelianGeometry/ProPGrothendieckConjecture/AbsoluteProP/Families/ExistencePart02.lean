import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
section
variable {R : Type} [CommRing R]

theorem e2_lin (a c π : R) (i : ℕ) : ∃ w, a * (a + π * c) ^ i = a ^ i * (a + i * π * c) + π ^ 2 * w := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨a ^ i * i * c ^ 2 + w * (a + π * c), ?_⟩
    rw [pow_succ, ← mul_assoc, hw]; push_cast; ring

theorem pow_mul_pow_sub_one_first_order_expansion (a c π : R) (i j : ℕ) : ∃ w, a * (a - 1) * ((a + π * c) ^ i * (a + π * c - 1) ^ j) =
    a ^ i * (a - 1) ^ j * (a * (a - 1) + π * c * (i * (a - 1) + j * a)) + π ^ 2 * w := by
  obtain ⟨w, hw⟩ := e2_lin a c π i
  obtain ⟨v, hv⟩ := e2_lin (a - 1) c π j
  refine ⟨a ^ i * (a - 1) ^ j * i * j * c ^ 2 + w * ((a - 1) ^ j * (a - 1 + j * π * c)) + a ^ i * (a + i * π * c) * v + π ^ 2 * w * v, ?_⟩
  have : a + π * c - 1 = a - 1 + π * c := by ring
  rw [this, mul_mul_mul_comm, hw, hv]; ring

theorem e2_key [IsDomain R] {p : ℕ} (pp : p.Prime) (hp : Prime (p : R)) {a c c' Z Y Z' Y' g : R} {i j : ℕ} (ha : ¬ (p : R) ∣ a) (ha1 : ¬ (p : R) ∣ a - 1)
    (hl : ¬ (p : R) ∣ i * (a - 1) + j * a) (hZ : ¬ (p : R) ∣ Z) (hY : ¬ (p : R) ∣ Y')
    (h : (p : R) ^ 2 ∣ Z ^ p * ((a + p * c) ^ i * (a + p * c - 1) ^ j) - Y ^ p * g)
    (h' : (p : R) ^ 2 ∣ Z' ^ p * ((a + p * c') ^ i * (a + p * c' - 1) ^ j) - Y' ^ p * g) : (p : R) ∣ c - c' := by
  obtain ⟨w, hw⟩ := pow_mul_pow_sub_one_first_order_expansion a c p i j
  obtain ⟨w', hw'⟩ := pow_mul_pow_sub_one_first_order_expansion a c' p i j
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  generalize (a + p * c) ^ i * (a + p * c - 1) ^ j = U at hw hs
  generalize (a + p * c') ^ i * (a + p * c' - 1) ^ j = U' at hw' hs'
  generalize (i : R) * (a - 1) + j * a = l at hw hw' hl
  have hE : ¬ (p : R) ∣ a ^ i * (a - 1) ^ j := fun h =>
    (hp.dvd_or_dvd h).elim (fun h => ha (hp.dvd_of_dvd_pow h)) fun h => ha1 (hp.dvd_of_dvd_pow h)
  have hD : ¬ (p : R) ∣ a * (a - 1) := fun h => (hp.dvd_or_dvd h).elim ha ha1
  generalize a ^ i * (a - 1) ^ j = E at hw hw' hE
  generalize a * (a - 1) = D at hw hw' hD
  have hA : ¬ (p : R) ∣ (Z * Y') ^ p := fun h => (hp.dvd_or_dvd (hp.dvd_of_dvd_pow h)).elim hZ hY
  have h1 : (Z * Y') ^ p * U - (Z' * Y) ^ p * U' = (p : R) ^ 2 * (Y' ^ p * s - Y ^ p * s') := by
    rw [mul_pow, mul_pow]; linear_combination Y' ^ p * hs - Y ^ p * hs'
  generalize Z * Y' = A at hA h1
  generalize Z' * Y = B at h1
  generalize Y' ^ p * s - Y ^ p * s' = t at h1
  have h2 : (p : R) ∣ (E * D) * (A ^ p - B ^ p) :=
    ⟨p * D * t - A ^ p * (E * c * l + p * w) + B ^ p * (E * c' * l + p * w'), by
      linear_combination D * h1 - A ^ p * hw + B ^ p * hw'⟩
  have h3 : (p : R) ∣ A ^ p - B ^ p :=
    (hp.dvd_or_dvd h2).resolve_left fun h => (hp.dvd_or_dvd h).elim hE hD
  have h4 : (p : R) ∣ A - B := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq pp (A - B) B
    obtain ⟨u, hu⟩ := h3
    rw [sub_add_cancel] at hr
    exact hp.dvd_of_dvd_pow (n := p) ⟨u - (A - B) * B * r, by linear_combination hu - hr⟩
  obtain ⟨u, hu⟩ := dvd_sub_pow_of_dvd_sub h4 1
  rw [pow_one] at hu
  have h5 : (p : R) ∣ (A ^ p * E * l) * (c - c') := by
    refine ⟨D * t - D * U' * u - A ^ p * (w - w'), mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination D * h1 - D * U' * hu - A ^ p * hw + A ^ p * hw'
  exact (hp.dvd_or_dvd h5).resolve_left fun h => (hp.dvd_or_dvd h).elim (fun h => (hp.dvd_or_dvd h).elim hA hE) hl

theorem e2_int {p : ℕ} (pp : p.Prime) {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) : ∃ ρ : Fin p, (p : ℤ) ^ 2 ∣ m - m ^ p * (1 + p * ((ρ : ℕ) : ℤ)) := by
  have hc : IsCoprime m p := ((Nat.prime_iff_prime_int.mp pp).irreducible.coprime_iff_not_dvd.mpr hm).symm
  obtain ⟨n, hn⟩ := Int.prime_dvd_pow_sub_one pp hc
  have h0 : (0 : ℤ) < p := by exact_mod_cast pp.pos
  have h1 := Int.emod_nonneg (-n) h0.ne'
  have h2 := Int.emod_lt_of_pos (-n) h0
  have h3 := Int.emod_add_mul_ediv (-n) p
  have h4 : m ^ p = m * m ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel pp.pos]
  refine ⟨⟨((-n) % p).toNat, by omega⟩, m * ((-n) / p) - m * n * ((-n) % p), ?_⟩
  simp only [Int.toNat_of_nonneg h1]
  rw [h4]
  linear_combination (-m * (1 + p * (-n % p))) * hn - m * p * h3

theorem e2_alg [IsDomain R] {p : ℕ} (pp : p.Prime) (hp : Prime (p : R)) (a b : R)
    (hi : ∀ s t u : ℤ, (p : R) ∣ s + t * a + u * b → (p : ℤ) ∣ s ∧ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ u) :
    ∃ x : R, ¬ (p : R) ∣ x ∧ ¬ (p : R) ∣ x - 1 ∧ ∀ (i j : ℕ) (y : R) (m : ℤ), (p : R) ^ 2 ∣ x ^ i * (x - 1) ^ j - y ^ p * m → p ∣ i ∧ p ∣ j := by
  have n1 : ¬ (p : ℤ) ∣ 1 := (Nat.prime_iff_prime_int.mp pp).not_dvd_one
  have ha : ¬ (p : R) ∣ a := fun h => n1 (hi 0 1 0 (by simpa using h)).2.1
  have ha1 : ¬ (p : R) ∣ a - 1 := fun h => n1 (hi (-1) 1 0 (by convert h using 1; push_cast; ring)).2.1
  have hx : ∀ c, ¬ (p : R) ∣ a + p * c := fun c h => ha ((dvd_add_left (dvd_mul_right _ _)).mp h)
  have hx1 : ∀ c, ¬ (p : R) ∣ a + p * c - 1 := fun c h => ha1 ((dvd_add_left (dvd_mul_right (p : R) c)).mp (by convert h using 1; ring))
  have hU : ∀ c (i j : ℕ), ¬ (p : R) ∣ (a + p * c) ^ i * (a + p * c - 1) ^ j := fun c i j h =>
    (hp.dvd_or_dvd h).elim (fun h => hx c (hp.dvd_of_dvd_pow h)) fun h => hx1 c (hp.dvd_of_dvd_pow h)
  by_contra H
  have H1 : ∀ c : R, ∃ v : Fin p × Fin p × Fin p, ¬ (p ∣ v.1 ∧ p ∣ v.2.1) ∧ ∃ Z Y : R, ¬ (p : R) ∣ Z ∧ ¬ (p : R) ∣ Y ∧
      (p : R) ^ 2 ∣ Z ^ p * ((a + p * c) ^ (v.1 : ℕ) * (a + p * c - 1) ^ (v.2.1 : ℕ)) - Y ^ p * (1 + p * (v.2.2 : ℕ)) := by
    intro c
    by_contra H2
    refine H ⟨a + p * c, hx c, hx1 c, fun i j y m h => ?_⟩
    by_contra H3
    have hym : ¬ (p : R) ∣ y ^ p * m := fun h' => hU c i j (by
      have := dvd_add ((dvd_pow_self _ two_ne_zero).trans h) h'
      rwa [sub_add_cancel] at this)
    have hm : ¬ (p : R) ∣ m := fun h' => hym (h'.mul_left _)
    have hy : ¬ (p : R) ∣ y := fun h' => hym ((dvd_pow h' pp.ne_zero).mul_right _)
    obtain ⟨ρ, n, hn⟩ := e2_int pp (m := m) fun h' => hm (by simpa using map_dvd (Int.castRingHom R) h')
    have hn' := congrArg (Int.cast : ℤ → R) hn
    push_cast at hn'
    refine H2 ⟨⟨⟨i % p, Nat.mod_lt _ pp.pos⟩, ⟨j % p, Nat.mod_lt _ pp.pos⟩, ρ⟩, by simpa [Nat.dvd_mod_iff] using H3,
      (a + p * c) ^ (i / p) * (a + p * c - 1) ^ (j / p), y * m, hU _ _ _, fun h => (hp.dvd_or_dvd h).elim hy hm, ?_⟩
    obtain ⟨s, hs⟩ := h
    refine ⟨s + y ^ p * n, ?_⟩
    simp only
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.div_add_mod', Nat.div_add_mod', mul_pow]
    linear_combination hs + y ^ p * hn'
  choose f hf Z Y hZ hY hh using H1
  let e : Fin p × Fin p × Fin p → R := fun v => (v.1 : ℕ) + (v.2.1 : ℕ) * a + (v.2.2 : ℕ) * b
  have fe : ∀ s t : Fin p, (p : ℤ) ∣ ((s : ℕ) : ℤ) - (t : ℕ) → s = t := fun s t h => by
    have h1 := s.2
    have h2 := t.2
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    ext; omega
  have inj : Function.Injective (f ∘ e) := by
    intro v v' hv
    have hv : f (e v) = f (e v') := hv
    have hl : ¬ (p : R) ∣ ((f (e v)).1 : ℕ) * (a - 1) + ((f (e v)).2.1 : ℕ) * a := fun h => by
      obtain ⟨h1, h2, -⟩ := hi (-((f (e v)).1 : ℕ)) (((f (e v)).1 : ℕ) + ((f (e v)).2.1 : ℕ)) 0 (by convert h using 1; push_cast; ring)
      rw [dvd_neg] at h1
      rw [dvd_add_right h1] at h2
      exact hf _ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have h' := hh (e v')
    rw [← hv] at h'
    have := e2_key pp hp ha ha1 hl (hZ _) (hY _) (hh (e v)) h'
    obtain ⟨h1, h2, h3⟩ := hi ((v.1 : ℕ) - (v'.1 : ℕ)) ((v.2.1 : ℕ) - (v'.2.1 : ℕ)) ((v.2.2 : ℕ) - (v'.2.2 : ℕ)) (by convert this using 1; simp only [e]; push_cast; ring)
    exact Prod.ext (fe _ _ h1) (Prod.ext (fe _ _ h2) (fe _ _ h3))
  obtain ⟨v, hv⟩ := Finite.injective_iff_surjective.mp inj (⟨0, pp.pos⟩, ⟨0, pp.pos⟩, ⟨0, pp.pos⟩)
  have hv : f (e v) = _ := hv
  exact hf (e v) (by rw [hv]; simp)
end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K]

theorem e2_far [FiniteDimensional ℚ_[p] K] (h : ∀ z : K, ‖z‖ < 1 → ‖z‖ ≤ ‖(p : K)‖) (V : Submodule ℚ_[p] K) (hV : V ≠ ⊤) :
    ∃ b : K, ‖b‖ ≤ 1 ∧ ∀ v ∈ V, ∀ u : ℤ, ‖v + u * b‖ < 1 → (p : ℤ) ∣ u ∧ ‖v‖ < 1 := by
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have hq : ‖(p : K)‖ = ‖(p : ℚ_[p])‖ := by rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  have q1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have q0 : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [hq] at h
  obtain ⟨r, hr, hr1⟩ := exists_between q1
  obtain ⟨x, hx, hxy⟩ := riesz_lemma (F := V) V.closed_of_finiteDimensional (by by_contra H; push Not at H; exact hV (eq_top_iff.mpr fun x _ => H x)) hr1
  have hx0 : x ≠ 0 := fun e => hx (e ▸ V.zero_mem)
  obtain ⟨d, hd, h1, h2, -⟩ := rescale_to_shell (c := (p : ℚ_[p])⁻¹) (by rw [norm_inv]; exact (one_lt_inv₀ q0).mpr q1) one_pos hx0
  rw [norm_inv, one_div, inv_inv] at h2
  have h3 : ‖((p : ℚ_[p])⁻¹ * d) • x‖ = 1 := by
    rw [mul_smul, norm_smul, le_antisymm (h _ h1) h2, norm_inv, inv_mul_cancel₀ q0.ne']
  have hc : (p : ℚ_[p])⁻¹ * d ≠ 0 := mul_ne_zero (inv_ne_zero (norm_pos_iff.mp q0)) hd
  generalize (p : ℚ_[p])⁻¹ * d = c at h3 hc
  refine ⟨c • x, h3.le, fun v hv u hu => ?_⟩
  have e1 : (u : K) * c • x = (u : ℚ_[p]) • c • x := by rw [Algebra.smul_def (u : ℚ_[p]), map_intCast]
  have h4 : ‖(u : ℚ_[p])‖ < 1 := by
    by_contra H
    have H : ‖(u : ℚ_[p])‖ = 1 := le_antisymm (Padic.norm_int_le_one u) (not_lt.mp H)
    have u0 : (u : ℚ_[p]) ≠ 0 := fun e => by simp [e] at H
    have h5 := hxy (-((u * c)⁻¹ • v)) (V.neg_mem (V.smul_mem _ hv))
    have e2 : v + u * c • x = (u * c) • (x - -((u * c)⁻¹ • v)) := by
      rw [e1, sub_neg_eq_add, smul_add, smul_inv_smul₀ (mul_ne_zero u0 hc), mul_smul, add_comm]
    have h6 := h _ hu
    rw [e2, norm_smul, norm_mul, H, one_mul] at h6
    rw [norm_smul] at h3
    have := mul_le_mul_of_nonneg_left h5 (norm_nonneg c)
    rw [mul_left_comm, h3] at this
    linarith
  refine ⟨Padic.norm_intCast_lt_one_iff.mp h4, ?_⟩
  have h7 : ‖-((u : K) * c • x)‖ < 1 := by rw [norm_neg, e1, norm_smul, h3, mul_one]; exact h4
  have := IsUltrametricDist.norm_add_le_max (v + u * c • x) (-((u : K) * c • x))
  rw [add_neg_cancel_right] at this
  exact this.trans_lt (max_lt hu h7)
end

theorem e2_holds : E2 := by
  intro p _ K _ _ _ _ _ h3 hz
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have pp : p.Prime := Fact.out
  have h : ∀ z : K, ‖z‖ < 1 → ‖z‖ ≤ ‖(p : K)‖ := fun z h1 => not_lt.mp fun h2 => hz ⟨z, h2, h1⟩
  have hq : ‖(p : K)‖ = ‖(p : ℚ_[p])‖ := by rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  have q1 : ‖(p : K)‖ < 1 := hq ▸ Padic.norm_p_lt_one
  have q0 : 0 < ‖(p : K)‖ := hq ▸ norm_pos_iff.mpr (Nat.cast_ne_zero.mpr pp.ne_zero)
  have ne : ∀ a : K, Submodule.span ℚ_[p] (Set.range ![1, a]) ≠ ⊤ := fun a e => by
    have := finrank_le_of_span_eq_top e
    simp at this; omega
  have mem : ∀ (a : K) (s t : ℤ), (s : K) + t * a ∈ Submodule.span ℚ_[p] (Set.range ![1, a]) := fun a s t => by
    rw [← zsmul_eq_mul, ← zsmul_one]
    refine add_mem (zsmul_mem (Submodule.subset_span ?_) _) (zsmul_mem (Submodule.subset_span ?_) _)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  obtain ⟨a, ha, ha'⟩ := e2_far h _ (ne 0)
  obtain ⟨b, hb, hb'⟩ := e2_far h _ (ne a)
  let O : Subring K :=
    { carrier := {z | ‖z‖ ≤ 1}
      mul_mem' := fun {x y} hx hy => by
        show ‖x * y‖ ≤ 1
        rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
      one_mem' := norm_one.le
      add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simpa using hx }
  have hO : ∀ z : O, ‖(z : K)‖ ≤ 1 := fun z => z.2
  have hd : ∀ z : O, (p : O) ∣ z ↔ ‖(z : K)‖ < 1 := fun z => by
    constructor
    · rintro ⟨w, rfl⟩
      push_cast
      rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left q0.le q1 (hO w)
    · intro h1
      refine ⟨⟨z / p, ?_⟩, Subtype.ext ?_⟩
      · show ‖(z : K) / p‖ ≤ 1
        rw [norm_div]; exact (div_le_one q0).mpr (h _ h1)
      · push_cast
        rw [mul_div_cancel₀ _ (norm_pos_iff.mp q0)]
  have hn : ∀ z : O, ¬ (p : O) ∣ z → ‖(z : K)‖ = 1 := fun z hz => le_antisymm (hO z) (not_lt.mp fun h1 => hz ((hd z).mpr h1))
  have hp : Prime (p : O) := by
    refine ⟨fun e => norm_pos_iff.mp q0 (by simpa using congrArg O.subtype e), fun u => ?_, fun x y hxy => ?_⟩
    · have := (hd 1).mp u.dvd
      simp at this
    · by_contra H
      rw [not_or] at H
      have := (hd _).mp hxy
      rw [Subring.coe_mul, norm_mul, hn _ H.1, hn _ H.2] at this
      simp at this
  obtain ⟨x, hx, hx1, hxx⟩ := e2_alg pp hp ⟨a, ha⟩ ⟨b, hb⟩ fun s t u hstu => by
    rw [hd] at hstu
    push_cast at hstu
    obtain ⟨h1, h2⟩ := hb' _ (mem a s t) u hstu
    obtain ⟨h4, h5⟩ := ha' s (by simpa using mem 0 s 0) t h2
    rw [← map_intCast (algebraMap ℚ_[p] K), norm_algebraMap'] at h5
    exact ⟨Padic.norm_intCast_lt_one_iff.mp h5, h4, h1⟩
  have n0 := hn _ hx
  have n1 : ‖(x : K) - 1‖ = 1 := by simpa using hn _ hx1
  refine ⟨x, n0, n1, fun i j y r hr e => ?_⟩
  have hy : ‖y‖ ≤ 1 := by
    have := congrArg norm e
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, n0, n1, norm_algebraMap', hr, one_pow, one_pow, mul_one, mul_one] at this
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) pp.ne_zero).mp this.ge
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec 2 (⟨r, hr.le⟩ : ℤ_[p]))
  generalize PadicInt.appr (⟨r, hr.le⟩ : ℤ_[p]) 2 = m at hs
  have hs' : (s : ℚ_[p]) * p ^ 2 = r - m := by exact_mod_cast congrArg Subtype.val hs
  have hs2 := congrArg (algebraMap ℚ_[p] K) hs'
  rw [map_mul, map_pow, map_natCast, map_sub, map_natCast] at hs2
  have hs3 : ‖algebraMap ℚ_[p] K s‖ ≤ 1 := by rw [norm_algebraMap']; exact s.2
  refine hxx i j ⟨y, hy⟩ m ⟨⟨y, hy⟩ ^ p * ⟨algebraMap ℚ_[p] K s, hs3⟩, Subtype.ext ?_⟩
  push_cast
  linear_combination e - y ^ p * hs2
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
