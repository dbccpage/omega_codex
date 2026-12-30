import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.HermitianMatricesLocalRing

open scoped WithZeroTopology
open WithZero

namespace DefiniteUnitaryGroup

theorem fin_norm {F : Type} [Field F] [Finite F] (σ : F →+* F) (hσ : ∀ x, σ (σ x) = x) {a : F}
    (ha : σ a ≠ a) {u : F} (hu : u ≠ 0) (hu' : σ u = u) : ∃ x, σ x * x = u := by
  let s : Fˣ →* Fˣ := Units.map σ.toMonoidHom
  let φ : Fˣ →* Fˣ := s * MonoidHom.id _
  let ψ : Fˣ →* Fˣ := s⁻¹ * MonoidHom.id _
  have hφ : ∀ x, (φ x : F) = σ x * x := fun x => rfl
  have hψ : ∀ x, (ψ x : F) = (σ x)⁻¹ * x := fun x => by simp [ψ, s]
  have h1 : φ.range ≤ ψ.ker := by
    rintro _ ⟨x, rfl⟩
    refine Units.ext ?_
    rw [hψ, hφ, map_mul, hσ, mul_comm x.1]
    exact inv_mul_cancel₀ (by simp)
  have h2 : φ.ker ≤ ψ.range := fun x hx => by
    have hx' : σ x * x = 1 := congrArg Units.val hx
    by_cases h : 1 + x.1 = 0
    · have h0 : σ a - a ≠ 0 := sub_ne_zero.2 ha
      refine ⟨Units.mk0 _ h0, Units.ext ?_⟩
      rw [hψ, Units.val_mk0, map_sub, hσ, ← neg_sub, ← neg_eq_of_add_eq_zero_right h, inv_neg, neg_mul,
        inv_mul_cancel₀ h0]
    · refine ⟨Units.mk0 _ h, Units.ext ?_⟩
      rw [hψ, Units.val_mk0, inv_mul_eq_iff_eq_mul₀ ((map_ne_zero σ).2 h), map_add, map_one, add_mul,
        hx', one_mul, add_comm]
  have c1 := φ.ker.card_mul_index
  have c2 := ψ.ker.card_mul_index
  rw [Subgroup.index_ker] at c1 c2
  have c3 := Subgroup.card_le_of_le h2
  have c4 : Nat.card ψ.ker ≤ Nat.card φ.range := by
    have p : 0 < Nat.card ψ.range := Nat.card_pos
    nlinarith
  have e := Subgroup.eq_of_le_of_card_ge h1 c4
  have : Units.mk0 u hu ∈ ψ.ker := Units.ext (by rw [hψ, Units.val_mk0, hu']; exact inv_mul_cancel₀ hu)
  obtain ⟨x, hx⟩ := e ▸ this
  exact ⟨x, congrArg Units.val hx⟩

theorem dvd_pow_of {R : Type} [CommRing R] (s : R →+* R) {p : R} (hp : s p = p) {q : ℕ}
    (hq : p ∣ q) (h1 : ∀ x, p ∣ x ^ q - x) (h2 : ∀ x, p ∣ s x - x) (r : ℕ) :
    ∀ x, p ^ (r + 1) ∣ s x - x := by
  induction r with
  | zero => simpa using h2
  | succ r ih =>
    intro x
    obtain ⟨z, hz⟩ := h1 x
    have h3 := sq_dvd_add_pow_sub_sub (s x - x) x q
    have h4 : s x ^ q - s x = p * s z := by rw [← hp, ← map_mul, ← hz, map_sub, map_pow]
    have e : s x - x = ((x + (s x - x)) ^ q - x ^ (q - 1) * (s x - x) * q - x ^ q) +
        x ^ (q - 1) * ((s x - x) * q) - (s z - z) * p := by
      rw [add_sub_cancel]; linear_combination hz - h4
    rw [e, pow_succ]
    refine dvd_sub (dvd_add (Dvd.dvd.trans ?_ h3) ((mul_dvd_mul (ih x) hq).mul_left _))
      (mul_dvd_mul (ih z) dvd_rfl)
    rw [sq]; exact mul_dvd_mul (ih x) (h2 x)

variable {k : Type} [Field k] [StarRing k] [Valued k ℤᵐ⁰]

theorem le_of_lt_one {γ : ℤᵐ⁰} (h : γ < 1) : γ ≤ exp (-1 : ℤ) := by
  by_cases h0 : γ = 0
  · simp [h0]
  rw [← exp_log h0, ← exp_zero, exp_lt_exp] at h
  rw [← exp_log h0, exp_le_exp]; omega

variable (hv : ∀ x : k, Valued.v (star x) = Valued.v x) {p : k} (hp : star p = p)
  (hp' : Valued.v p = exp (-1 : ℤ))
  (hf : Finite (IsLocalRing.ResidueField (Valued.v : Valuation k ℤᵐ⁰).valuationSubring))

omit [StarRing k] in
theorem res_zero (x : (Valued.v : Valuation k ℤᵐ⁰).valuationSubring) :
    IsLocalRing.residue _ x = 0 ↔ Valued.v x.1 < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

include hv hp hp' hf in
theorem res_ne {a : k} (ha : Valued.v a ≤ 1) (ha' : star a ≠ a) :
    ∃ b : k, Valued.v b ≤ 1 ∧ Valued.v (star b - b) = 1 := by
  by_contra! H
  let _ := valuationSubringStarRing hv
  let O := (Valued.v : Valuation k ℤᵐ⁰).valuationSubring
  let p₀ : O := ⟨p, hp'.le.trans (by rw [← exp_zero, exp_le_exp]; omega)⟩
  have hd : ∀ x : O, IsLocalRing.residue _ x = 0 → p₀ ∣ x := fun x hx =>
    (Valuation.valuationSubring.integers _).dvd_of_le
      ((le_of_lt_one ((res_zero x).1 hx)).trans hp'.ge)
  have := Fintype.ofFinite (IsLocalRing.ResidueField O)
  have key := fun r => dvd_pow_of (starRingEnd O) (p := p₀) (Subtype.ext hp)
    (q := Fintype.card (IsLocalRing.ResidueField O)) (hd _ (by simp [Nat.cast_card_eq_zero]))
    (fun x => hd _ (by rw [map_sub, map_pow, FiniteField.pow_card, sub_self]))
    (fun x => hd _ ((res_zero _).2 (lt_of_le_of_ne (starRingEnd O x - x).2 (H x x.2)))) r ⟨a, ha⟩
  have h0 : Valued.v (star a - a) ≠ 0 := by simpa [sub_eq_zero] using ha'
  have h1 := (Valuation.valuationSubring.integers _).le_of_dvd (key (log (Valued.v (star a - a))).natAbs)
  change Valued.v (star a - a) ≤ Valued.v (p ^ _) at h1
  rw [map_pow, hp', ← exp_nsmul, ← exp_log h0, exp_le_exp, log_exp] at h1
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Int.natCast_natAbs] at h1
  have := neg_abs_le (log (Valued.v (star a - a)))
  omega

theorem exists_beta {b : k} (hb : Valued.v b ≤ 1) (hb' : Valued.v (star b - b) = 1) :
    ∃ β : k, β + star β = 1 ∧ Valued.v β ≤ 1 := by
  have h0 : star b - b ≠ 0 := by rintro h; simp [h] at hb'
  refine ⟨-b / (star b - b), ?_, by simpa [hb'] using hb⟩
  rw [star_div₀, star_sub, star_star, star_neg, ← neg_sub (star b) b, neg_div_neg_eq]
  field_simp; ring

include hv hf in
theorem norm_onto (hc : IsCompact {x : k | Valued.v x ≤ 1}) (hcv : Continuous (Valued.v : k → ℤᵐ⁰))
    (hcs : Continuous (star : k → k)) {b : k} (hb : Valued.v b ≤ 1) (hb' : Valued.v (star b - b) = 1)
    (u : k) (hu : star u = u) (hu' : Valued.v u = 1) : ∃ t, star t * t = u := by
  obtain ⟨β, hβ, hβ'⟩ := exists_beta hb hb'
  let _ := valuationSubringStarRing hv
  let O := (Valued.v : Valuation k ℤᵐ⁰).valuationSubring
  have : IsLocalHom (starRingEnd O) := ⟨fun x hx => star_star x ▸ hx.star⟩
  obtain ⟨x₀, hx₀⟩ := fin_norm (IsLocalRing.ResidueField.map (starRingEnd O))
    (fun x => by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      simp [IsLocalRing.ResidueField.map_residue])
    (a := IsLocalRing.residue O ⟨b, hb⟩) (by
      rw [IsLocalRing.ResidueField.map_residue, Ne, ← sub_eq_zero, ← map_sub, res_zero]
      exact hb'.not_lt)
    (u := IsLocalRing.residue O ⟨u, hu'.le⟩) (by rw [Ne, res_zero]; exact hu'.not_lt)
    (congrArg (IsLocalRing.residue O) (Subtype.ext hu))
  obtain ⟨x₀, rfl⟩ := IsLocalRing.residue_surjective x₀
  rw [IsLocalRing.ResidueField.map_residue, ← map_mul, ← sub_eq_zero, ← map_sub, res_zero] at hx₀
  obtain ⟨x, hx, hm⟩ := hc.exists_isMinOn ⟨0, by simp⟩
    (f := fun x => Valued.v (star x * x - u)) (hcv.comp (by fun_prop)).continuousOn
  have h1 : Valued.v (star x * x - u) < 1 := lt_of_le_of_lt (hm x₀.2) hx₀
  refine ⟨x, ?_⟩
  by_contra h0
  set N := star x * x with hN
  have hNs : star N = N := by simp [hN, mul_comm]
  have hN1 : Valued.v N = 1 := by
    rw [← sub_add_cancel N u, Valuation.map_add_eq_of_lt_right _ (hu' ▸ h1), hu']
  have hN0 : N ≠ 0 := by rintro h; simp [h] at hN1
  set η := (u - N) / N with hη
  have hηs : star η = η := by rw [hη, star_div₀, star_sub, hu, hNs]
  have hηv : Valued.v η = Valued.v (N - u) := by
    rw [hη, map_div₀, hN1, div_one, Valuation.map_sub_swap]
  have h2 := hm (a := x * (1 + β * η)) (by
    rw [Set.mem_ofPred_eq, map_mul]
    refine mul_le_one' hx (Valuation.map_add_le _ (by simp) ?_)
    rw [map_mul, hηv]; exact mul_le_one' hβ' h1.le)
  have e : star (x * (1 + β * η)) * (x * (1 + β * η)) - u = N * (star β * β) * η * η := by
    have : N * η = u - N := by rw [hη]; field_simp
    simp only [star_mul, star_add, star_one, hηs]
    linear_combination (1 + β * η) * (1 + star β * η) * (-hN) + this + N * η * hβ
  simp only [Set.mem_ofPred_eq] at h2
  rw [e, map_mul _ _ η, map_mul _ _ η, map_mul _ N, map_mul _ _ β, hv, ← hN, hN1, one_mul, hηv] at h2
  have h3 : Valued.v (N - u) ≠ 0 := by simpa [sub_eq_zero] using h0
  rw [le_mul_iff_one_le_left (zero_lt_iff.2 h3)] at h2
  exact (mul_lt_one_of_nonneg_of_lt_one_right (mul_le_one' hβ' hβ') zero_le h1).not_ge h2

include hp hp' in
theorem fixed_val (x : k) (hx : x ≠ 0) : ∃ r : ℤ, star (p ^ r) = p ^ r ∧ Valued.v (p ^ r) = Valued.v x :=
  ⟨-log (Valued.v x), by rw [star_zpow₀, hp], by
    rw [map_zpow₀, hp', ← exp_zsmul]; simp [exp_log ((Valuation.ne_zero_iff Valued.v).2 hx)]⟩

include hp hp' in
theorem norm_or (hN : ∀ u : k, star u = u → Valued.v u = 1 → ∃ t, star t * t = u) (u : k)
    (hu : star u = u) (h0 : u ≠ 0) : ∃ t, star t * u * t = 1 ∨ star t * u * t = p := by
  obtain ⟨r, h1, h2⟩ := fixed_val hp hp' u h0
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp'; exact exp_ne_zero hp'.symm
  obtain ⟨t, ht⟩ := hN (p ^ r / u) (by rw [star_div₀, h1, hu])
    (by rw [map_div₀, h2, div_self ((map_ne_zero _).2 h0)])
  have e : ∀ m : ℤ, star (t * p ^ m) * u * (t * p ^ m) = p ^ (r + m + m) := fun m => by
    rw [star_mul, star_zpow₀, hp, zpow_add₀ hp0, zpow_add₀ hp0, ← div_mul_cancel₀ (p ^ r) h0, ← ht]
    ring
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' r
  · exact ⟨_, Or.inl (by rw [e (-m), show r + -m + -m = 0 by omega, zpow_zero])⟩
  · exact ⟨_, Or.inr (by rw [e (-m), show r + -m + -m = 1 by omega, zpow_one])⟩

end DefiniteUnitaryGroup
