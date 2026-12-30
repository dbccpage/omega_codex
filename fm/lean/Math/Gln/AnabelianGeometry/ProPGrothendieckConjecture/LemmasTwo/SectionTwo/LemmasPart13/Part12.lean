import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part13

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Filter Topology
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {I : Subgroup (padicAbsGaloisGroup p)}
theorem galois_ratio_pow_eq_one {m : ℕ} {w : PadicAlgCl p} {c : ℚ} (h : w ^ p ^ m = c) (w0 : w ≠ 0) (σ : padicAbsGaloisGroup p) : (σ w / w) ^ p ^ m = 1 := by
  rw [div_pow, ← map_pow, h, map_ratCast, div_self]
  rw [← h]
  exact pow_ne_zero _ w0
def kuE (I : Subgroup (padicAbsGaloisGroup p)) (fx : ∀ σ ∈ I, ∀ m w, w ^ p ^ m = 1 → σ w = w) {m : ℕ} {w : PadicAlgCl p} {c : ℚ} (h : w ^ p ^ m = c) (w0 : w ≠ 0) : I →* PadicAlgCl p where
  toFun σ := σ.1 w / w
  map_one' := div_self w0
  map_mul' σ τ := by
    have e := fx σ.1 σ.2 m _ (galois_ratio_pow_eq_one h w0 τ.1)
    have s0 : σ.1 w ≠ 0 := by simpa using w0
    rw [map_div₀, div_eq_div_iff s0 w0] at e
    show σ.1 (τ.1 w) / w = _
    rw [div_mul_div_comm, div_eq_div_iff w0 (mul_ne_zero w0 w0)]
    linear_combination w * e
theorem kuE_eq_pow_of_mem_ker {t : I →* Multiplicative ℤ_[p]} (H : ∀ σ ∈ t.ker, ∀ (m : ℕ) (w : PadicAlgCl p) (c : ℚ), w ^ p ^ m = c → σ.1 w = w) (fx : ∀ σ ∈ I, ∀ m w, w ^ p ^ m = 1 → σ w = w)
    {m : ℕ} {w : PadicAlgCl p} {c : ℚ} (h : w ^ p ^ m = c) (w0 : w ≠ 0) {σ σ' ρ : I} {n : ℕ} (k : σ' * (σ ^ n * ρ ^ p ^ m)⁻¹ ∈ t.ker) : kuE I fx h w0 σ' = kuE I fx h w0 σ ^ n := by
  have e1 : kuE I fx h w0 (σ' * (σ ^ n * ρ ^ p ^ m)⁻¹) = 1 := by
    show (σ' * (σ ^ n * ρ ^ p ^ m)⁻¹).1 w / w = 1
    rw [H _ k m w c h, div_self w0]
  have e2 : kuE I fx h w0 ρ ^ p ^ m = 1 := galois_ratio_pow_eq_one h w0 ρ.1
  have e3 : kuE I fx h w0 σ ≠ 0 := div_ne_zero (by simpa using w0) w0
  rw [map_mul, map_inv, map_mul, map_pow, map_pow, e2, mul_one] at e1
  exact (mul_inv_eq_one₀ (pow_ne_zero _ e3)).1 e1
theorem twoKummerClasses_holds : TwoKummerClasses := by
  intro p _ U I t _ hI ct
  by_contra hc
  have H : ∀ σ ∈ t.ker, ∀ (m : ℕ) (w : PadicAlgCl p) (c : ℚ), w ^ p ^ m = c → σ.1 w = w := fun σ hσ m w c h => by_contra fun ne => hc ⟨σ, hσ, m, w, c, h, ne⟩
  have hp : p.Prime := Fact.out
  have cl := isClosed_inertia_fixing_roots_of_unity hI
  have fx : ∀ σ ∈ I, ∀ m w, w ^ p ^ m = 1 → σ w = w := fun σ hσ => ((hI σ).1 hσ).2.2
  obtain ⟨L, _, hL⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) (U : Set (padicAbsGaloisGroup p))).1 U.mem_nhds_one
  obtain ⟨n, ξ, hξ, τ, hτ, hne⟩ := AbsoluteGenusZero.exists_rootOfUnity_moved_by_inertia L
  obtain ⟨ρ, r1, rp, gap⟩ := AbsoluteGenusZero.exists_norm_gap_fixed_by_inertia L
  have q0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have a0 : ((p + 1 : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero p)
  have cq : ∀ k : ℕ, (k : PadicAlgCl p) = ((k : ℚ) : PadicAlgCl p) := fun k => (Rat.cast_natCast k).symm
  obtain ⟨σ₁, j, w₀, hw₀, mv⟩ : ∃ (σ₁ : I) (j : ℕ) (w₀ : PadicAlgCl p), w₀ ^ p ^ j = ((p + 1 : ℕ) : PadicAlgCl p) ∧ σ₁.1 w₀ ≠ w₀ := by
    by_contra no
    have no' : ∀ σ ∈ I, ∀ (j : ℕ) (w : PadicAlgCl p), w ^ p ^ j = ((p + 1 : ℕ) : PadicAlgCl p) → σ w = w :=
      fun σ hσ j w h => by_contra fun ne => no ⟨⟨σ, hσ⟩, j, w, h, ne⟩
    have fo : IsOfFinOrder (((p + 1 : ℕ) : PadicAlgCl p) ^ p ^ n) := AbsoluteGenusZero.isOfFinOrder_of_inertia_fixed_divisible L (pow_ne_zero _ a0) fun k => by
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((p + 1 : ℕ) : PadicAlgCl p) (pow_pos hp.pos (max k n))
      obtain ⟨y, hy, e⟩ := exists_inertia_fixed_root_bounded_pow L hξ hτ hne (le_max_right k n) hs a0 (fun σ => map_natCast σ _) fun σ hσ => no' _ (restrictScalars_mem_inertia_fixing_roots hI hL σ hσ) _ s hs
      exact ⟨_, le_max_left k n, y, hy, e⟩
    obtain ⟨N, N0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (fo.of_pow (pow_ne_zero _ hp.ne_zero))
    have e' : (p + 1) ^ N = 1 := by exact_mod_cast e
    exact absurd e' (Nat.one_lt_pow N0.ne' (by have := hp.pos; omega)).ne'
  obtain ⟨r, hr⟩ : ∃ r, ‖(p : PadicAlgCl p)‖ = r := ⟨_, rfl⟩
  have rpos : 0 < r := hr ▸ norm_pos_iff.2 q0
  have rlt : r < 1 := hr ▸ AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂
  have r0 : 0 ≤ ρ := (norm_nonneg _).trans rp
  obtain ⟨m, hmn, hmj, hm⟩ : ∃ m, n ≤ m ∧ j ≤ m ∧ ρ ^ p ^ m < r ^ p ^ (j + n) := by
    have T : Tendsto (fun m : ℕ => ρ ^ p ^ m) atTop (𝓝 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).comp (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)
    obtain ⟨m, h⟩ := ((eventually_ge_atTop n).and ((eventually_ge_atTop j).and (T.eventually_lt_const (pow_pos rpos _)))).exists
    exact ⟨m, h.1, h.2.1, h.2.2⟩
  obtain ⟨w₁, h₁⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (pow_pos hp.pos m)
  obtain ⟨w₂, h₂⟩ := IsAlgClosed.exists_pow_nat_eq ((p + 1 : ℕ) : PadicAlgCl p) (pow_pos hp.pos m)
  have z₁ : w₁ ≠ 0 := fun o => q0 (by rw [← h₁, o, zero_pow (pow_ne_zero _ hp.ne_zero)])
  have z₂ : w₂ ≠ 0 := fun o => a0 (by rw [← h₂, o, zero_pow (pow_ne_zero _ hp.ne_zero)])
  have h₁' := h₁.trans (cq p)
  have h₂' := h₂.trans (cq (p + 1))
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ m)
  obtain ⟨E₁, hE₁⟩ : ∃ E, E = kuE I fx h₁' z₁ := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E, E = kuE I fx h₂' z₂ := ⟨_, rfl⟩
  have v₁ : ∀ σ : I, E₁ σ = σ.1 w₁ / w₁ := fun σ => by rw [hE₁]; rfl
  have v₂ : ∀ σ : I, E₂ σ = σ.1 w₂ / w₂ := fun σ => by rw [hE₂]; rfl
  have u₁ : ∀ σ, E₁ σ ^ p ^ m = 1 := fun σ => by rw [v₁]; exact galois_ratio_pow_eq_one h₁' z₁ σ.1
  have u₂ : ∀ σ, E₂ σ ^ p ^ m = 1 := fun σ => by rw [v₂]; exact galois_ratio_pow_eq_one h₂' z₂ σ.1
  obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one (u₁ σ₁)
  obtain ⟨b, -, hb⟩ := hζ.eq_pow_of_pow_eq_one (u₂ σ₁)
  have rel : ∀ σ : I, E₁ σ ^ b = E₂ σ ^ a := fun σ => by
    rcases ValuationRing.dvd_total (t σ₁).toAdd (t σ).toAdd with d | d
    · obtain ⟨k, ρ', hk⟩ := exists_mul_inv_pow_mem_ker_of_dvd cl ct σ₁ σ m d
      rw [show E₁ σ = E₁ σ₁ ^ k from hE₁ ▸ kuE_eq_pow_of_mem_ker H fx h₁' z₁ hk, show E₂ σ = E₂ σ₁ ^ k from hE₂ ▸ kuE_eq_pow_of_mem_ker H fx h₂' z₂ hk, ← ha, ← hb]
      ring
    · obtain ⟨k, ρ', hk⟩ := exists_mul_inv_pow_mem_ker_of_dvd cl ct σ σ₁ m d
      have e₁ : E₁ σ₁ = E₁ σ ^ k := hE₁ ▸ kuE_eq_pow_of_mem_ker H fx h₁' z₁ hk
      have e₂ : E₂ σ₁ = E₂ σ ^ k := hE₂ ▸ kuE_eq_pow_of_mem_ker H fx h₂' z₂ hk
      obtain ⟨a', -, ha'⟩ := hζ.eq_pow_of_pow_eq_one (u₁ σ)
      obtain ⟨b', -, hb'⟩ := hζ.eq_pow_of_pow_eq_one (u₂ σ)
      rw [← ha, ← ha'] at e₁
      rw [← hb, ← hb'] at e₂
      rw [← ha', ← hb']
      calc (ζ ^ a') ^ b = (ζ ^ b) ^ a' := by ring
        _ = ((ζ ^ a') ^ k) ^ b' := by rw [e₂]; ring
        _ = (ζ ^ b') ^ a := by rw [← e₁]; ring
  have nb : ¬ p ^ j ∣ b := fun ⟨b', hb'⟩ => mv (by
    have e : E₂ σ₁ ^ p ^ (m - j) = 1 := by
      rw [← hb, hb', ← pow_mul, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hmj, pow_mul, hζ.pow_eq_one, one_pow]
    have f : σ₁.1 (w₂ ^ p ^ (m - j)) = w₂ ^ p ^ (m - j) := by
      rw [v₂, div_pow, div_eq_one_iff_eq (pow_ne_zero _ z₂)] at e
      rw [map_pow, e]
    have g : (w₀ / w₂ ^ p ^ (m - j)) ^ p ^ j = 1 := by
      rw [div_pow, hw₀, ← pow_mul, ← pow_add, Nat.sub_add_cancel hmj, h₂, div_self a0]
    have q := fx σ₁.1 σ₁.2 j _ g
    rw [map_div₀, f, div_left_inj' (pow_ne_zero _ z₂)] at q
    exact q)
  have fy : ∀ σ ∈ I, σ (w₁ ^ b / w₂ ^ a) = w₁ ^ b / w₂ ^ a := fun σ hσ => by
    have q := rel ⟨σ, hσ⟩
    rw [v₁, v₂, div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ z₁) (pow_ne_zero _ z₂)] at q
    have s2 : σ w₂ ≠ 0 := by simpa using z₂
    rw [map_div₀, map_pow, map_pow, div_eq_div_iff (pow_ne_zero _ s2) (pow_ne_zero _ z₂)]
    linear_combination q
  have hx : (w₁ ^ b / w₂ ^ a) ^ p ^ m = (p : PadicAlgCl p) ^ b / ((p + 1 : ℕ) : PadicAlgCl p) ^ a := by
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm b, mul_comm a, pow_mul, pow_mul, h₁, h₂]
  obtain ⟨z, hz, ez⟩ := exists_inertia_fixed_root_bounded_pow L hξ hτ hne hmn hx (div_ne_zero (pow_ne_zero _ q0) (pow_ne_zero _ a0)) (fun σ => by rw [map_div₀, map_pow, map_pow, map_natCast, map_natCast])
    fun σ hσ => fy _ (restrictScalars_mem_inertia_fixing_roots hI hL σ hσ)
  have n1 : ‖((p + 1 : ℕ) : PadicAlgCl p)‖ = 1 := AbsoluteGenusZero.padicAlgCl_norm_natCast_eq_one fun h => hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_refl p)).1 h))
  have nz : ‖z‖ ^ p ^ m = r ^ (b * p ^ n) := by
    rw [← norm_pow, ez, norm_pow, norm_div, norm_pow, norm_pow, n1, one_pow, div_one, hr, ← pow_mul]
  have hg := Int.gcd_eq_gcd_ab ((b * p ^ n : ℕ) : ℤ) ((p ^ m : ℕ) : ℤ)
  obtain ⟨v, -, hv⟩ := (Nat.dvd_prime_pow hp).1 (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right ((b * p ^ n : ℕ) : ℤ) ((p ^ m : ℕ) : ℤ)))
  have vl : v ≤ j + n := by
    by_contra o
    have d1 : p ^ (j + n) ∣ b * p ^ n := (pow_dvd_pow p (not_le.1 o).le).trans (hv ▸ Int.natCast_dvd_natCast.1 (Int.gcd_dvd_left _ _))
    rw [pow_add] at d1
    exact nb (Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos n) d1)
  rw [hv] at hg
  generalize Int.gcdA _ _ = x at hg
  generalize Int.gcdB _ _ = y at hg
  have fe : ∀ σ ∈ AbsoluteGenusZero.InertiaFixingSet L ∅, σ (z ^ x * (p : PadicAlgCl p) ^ y) = z ^ x * (p : PadicAlgCl p) ^ y := fun σ hσ => by
    rw [map_mul, map_zpow₀, map_zpow₀, hz σ hσ, map_natCast]
  have A1 : (‖z‖ ^ x) ^ p ^ m = r ^ (((b * p ^ n : ℕ) : ℤ) * x) := by
    rw [← zpow_natCast (‖z‖ ^ x), ← zpow_mul, mul_comm x, zpow_mul, zpow_natCast, nz, zpow_mul, zpow_natCast]
  have A2 : (r ^ y) ^ p ^ m = r ^ (((p ^ m : ℕ) : ℤ) * y) := by
    rw [← zpow_natCast (r ^ y), ← zpow_mul, mul_comm]
  have ne : ‖z ^ x * (p : PadicAlgCl p) ^ y‖ ^ p ^ m = r ^ p ^ v := by
    rw [norm_mul, norm_zpow, norm_zpow, hr, mul_pow, A1, A2, ← zpow_add₀ rpos.ne', ← hg, zpow_natCast]
  have e1 : ‖z ^ x * (p : PadicAlgCl p) ^ y‖ < 1 :=
    lt_of_pow_lt_pow_left₀ (p ^ m) zero_le_one (by rw [ne, one_pow]; exact pow_lt_one₀ rpos.le rlt (pow_ne_zero _ hp.ne_zero))
  have e2 := gap _ fe e1
  have e3 : r ^ p ^ v ≤ ρ ^ p ^ m := ne ▸ pow_le_pow_left₀ (norm_nonneg _) e2 _
  have e4 : r ^ p ^ (j + n) ≤ r ^ p ^ v := pow_le_pow_of_le_one rpos.le rlt.le (Nat.pow_le_pow_right hp.pos vl)
  linarith
end ProPGrothendieck.MotivicMarkedExtensions.G
