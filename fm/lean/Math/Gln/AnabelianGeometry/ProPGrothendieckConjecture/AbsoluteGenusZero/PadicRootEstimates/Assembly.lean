import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.Defs

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical

section
variable {p : ℕ} [Fact p.Prime]

private theorem padicAlgCl_norm_intCast_lt_one_iff (m : ℤ) : ‖(m : PadicAlgCl p)‖ < 1 ↔ (p : ℤ) ∣ m := by
  have h : (m : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (m : ℚ_[p]) := by simp
  rw [h, ← Padic.norm_intCast_lt_one_iff]
  have := PadicAlgCl.norm_extends p (m : ℚ_[p])
  rw [show ‖algebraMap ℚ_[p] (PadicAlgCl p) (m : ℚ_[p])‖ = ‖(m : ℚ_[p])‖ from this]

private theorem padicAlgCl_norm_algEquiv (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : PadicAlgCl p) :
    ‖σ x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv (σ.restrictScalars ℚ_[p]) x).symm

private theorem symm_trans_mem_in_of_subset (L : IntermediateField ℚ_[p] (PadicAlgCl p)) {A B : Set (PadicAlgCl p)} (hAB : B ⊆ A)
    {σ τ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p} (hσ : σ ∈ InertiaFixingSet L A) (hτ : τ ∈ InertiaFixingSet L A) : σ.symm.trans τ ∈ InertiaFixingSet L B := by
  refine ⟨fun a ha => ?_, fun x hx => ?_⟩
  · have h1 : σ.symm a = a := by rw [AlgEquiv.symm_apply_eq]; exact (hσ.1 a (hAB ha)).symm
    rw [AlgEquiv.trans_apply, h1, hτ.1 a (hAB ha)]
  · have hy : ‖σ.symm x‖ ≤ 1 := by rw [padicAlgCl_norm_algEquiv]; exact hx
    have h1 := hσ.2 _ hy
    have h2 := hτ.2 _ hy
    rw [AlgEquiv.apply_symm_apply] at h1
    have : (σ.symm.trans τ) x - x = (τ (σ.symm x) - σ.symm x) + -(x - σ.symm x) := by
      rw [AlgEquiv.trans_apply]; ring
    rw [this]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h2 ?_)
    rwa [norm_neg]

private theorem ne_zero_ne_one_exists_nat_norm_sub_lt_one (t : PadicAlgCl p) (t₀ : ℤ) (h : ‖t - t₀‖ < 1) (hd : ¬ (p : ℤ) ∣ t₀ * (t₀ - 1)) :
    t ≠ 0 ∧ t ≠ 1 ∧ ∃ a : ℕ, ¬ p ∣ a * (a + 1) ∧ ‖t - (a + 1)‖ < 1 := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨?_, ?_, ((t₀ - 1) % p).toNat, ?_, ?_⟩
  · rintro rfl
    rw [zero_sub, norm_neg, padicAlgCl_norm_intCast_lt_one_iff] at h
    exact hd (h.mul_right _)
  · rintro rfl
    rw [norm_sub_rev, show ((t₀ : PadicAlgCl p) - 1) = ((t₀ - 1 : ℤ) : PadicAlgCl p) by push_cast; rfl, padicAlgCl_norm_intCast_lt_one_iff] at h
    exact hd (h.mul_left _)
  · intro h1
    have h2 : (p : ℤ) ∣ ((t₀ - 1) % p) * ((t₀ - 1) % p + 1) := by
      have := Int.natCast_dvd_natCast.2 h1
      push_cast at this
      rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hp0)] at this
    apply hd
    have h3 : t₀ * (t₀ - 1) = ((t₀ - 1) % p) * ((t₀ - 1) % p + 1) + p * (((t₀ - 1) / p) * (t₀ + (t₀ - 1) % p)) := by
      have := Int.emod_def (t₀ - 1) p
      rw [this]; ring
    rw [h3]
    exact h2.add (dvd_mul_right _ _)
  · have h4 : ((((t₀ - 1) % p).toNat : ℕ) : PadicAlgCl p) = (((t₀ - 1) % p : ℤ) : PadicAlgCl p) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hp0)]
    have h5 : t - ((((t₀ - 1) % p).toNat : ℕ) + 1) = (t - t₀) + ((p * ((t₀ - 1) / p) : ℤ) : PadicAlgCl p) := by
      rw [h4, Int.emod_def]; push_cast; ring
    rw [h5]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h ((padicAlgCl_norm_intCast_lt_one_iff _).2 (dvd_mul_right _ _)))
end

theorem wd_of (hTC : TameInertiaSeparatesConjugates) (hNP : ZerosOnCircleAboutOne) (hRT : RatioDistanceFromOne) (hCH : RootOfUnityExponentChoice) (hCT : LogarithmicFormZeroCount) (hDT : PolesAndResidues) : SimpleZeroOrbit := by
  intro p _ L _ t t₀ hp2 htL hζ ht hd
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨ht0, ht1, a, ha, hta⟩ := ne_zero_ne_one_exists_nat_norm_sub_lt_one t t₀ ht hd
  have hpi : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hpi0 : 0 < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.pos)
  have hf : Module.finrank ℚ_[p] L ≠ 0 := Module.finrank_pos.ne'
  obtain ⟨k, c, q, η, hc1, hck, hk2, hη, hl1, hlq, hδ, hηi, hcop⟩ :=
    hCH p (2 * (p - 2) * Module.finrank ℚ_[p] L) (max ‖t - (a + 1)‖ (p : ℝ)⁻¹) hp2
      (mul_ne_zero (by omega) hf) (max_lt hta hpi)
  obtain ⟨D, e, b, h0, h1, hT, hDe, hun, hneg, hsum, hcard, hU, hb, hb0, hS, hP⟩ :=
    hDT (PadicAlgCl p) p k c a t η hp hp2 hc1 hck hη ht0 ht1 (fun h => ha (h.mul_right _))
  have hn3 : 3 * p ≤ p ^ k := by
    calc 3 * p ≤ p ^ 2 := by nlinarith
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
  obtain ⟨Z, hZ, ⟨z₀, hz₀⟩, hZc⟩ := hCT (PadicAlgCl p) D (fun u => (e u : PadicAlgCl p)) (by omega)
    (fun u hu => Int.cast_ne_zero.2 (hDe u hu).1) (by exact_mod_cast hsum.ne')
  set N := p ^ k + p - 1 with hN
  set l := ‖η - 1‖ with hl
  obtain ⟨σ, hσ, hsep⟩ := hTC p L (D : Set (PadicAlgCl p)) N hζ (fun u hu => ⟨k, by
      rcases (hDe u hu).2 with h | h | h
      · rw [h]; exact pow_mem L.zero_mem _
      · rw [h]; exact htL
      · rw [h]; exact L.one_mem⟩)
    (Nat.Coprime.coprime_dvd_right ⟨2 * (p - 2), by ring⟩ hcop)
  have hl0 : 0 < l := by
    rcases (norm_nonneg (η - 1)).eq_or_lt with h | h
    · have h2 := (le_max_right _ _).trans hδ
      rw [hl, ← h, zero_pow (by omega)] at h2
      linarith
    · exact h
  have hρ : l ^ (2 * (p - 2)) < l ^ (p - 2) := pow_lt_pow_right_of_lt_one₀ hl0 hl1 (by omega)
  have hr : ‖z₀ - 1‖ ^ N = l ^ (p - 2) := by
    obtain ⟨hzD, hz⟩ := (hZ z₀).1 hz₀
    rw [hS z₀ hzD] at hz
    refine hNP p k a t η z₀ b hp2 ha hl1 (((le_max_right _ _).trans hδ).trans_lt hρ) (((le_max_left _ _).trans hδ).trans hρ.le) hb hb0
      (fun h => hzD (h ▸ h0)) (fun h => hzD (hT _ h)) (fun i hi h => hzD (h ▸ hU i hi)) ?_
    exact (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))
  set r := ‖z₀ - 1‖ with hrd
  have hr0 : 0 < r := by
    rcases (norm_nonneg (z₀ - 1)).eq_or_lt with h | h
    · rw [hrd, ← h, zero_pow (by omega)] at hr
      exact absurd hr (pow_pos hl0 _).ne
    · exact h
  have hr1 : r < 1 := by
    by_contra h
    have h2 := one_le_pow₀ (n := N) (not_lt.1 h)
    have h3 := pow_lt_one₀ hl0.le hl1 (n := p - 2) (by omega)
    linarith
  have hsl : ∀ (x : PadicAlgCl p) (m : ℕ), m ∣ 2 * p ^ k → ‖x‖ = r ^ m → ∀ i j, i ≠ j → ‖σ i x - σ j x‖ = r ^ m := by
    intro x m hm hx i j hij
    rw [← hx]
    refine hsep x (m * (p - 2)) q ?_ ?_ i j hij
    · refine Nat.Coprime.symm (Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right hm (Nat.Coprime.mul_right ?_ (Nat.Coprime.pow_right _ ?_))) ?_)
      · exact Nat.Coprime.coprime_dvd_right ⟨p * (p - 2) * Module.finrank ℚ_[p] L, by ring⟩ hcop
      · exact Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hcop
      · exact Nat.Coprime.coprime_dvd_right ⟨p * 2 * Module.finrank ℚ_[p] L, by ring⟩ hcop
    · rw [hx, ← hlq]
      calc (r ^ m) ^ (N * q) = (r ^ N) ^ (m * q) := by ring
        _ = _ := by rw [hr]; ring
  have hfix : ∀ i, ∀ u ∈ D, σ i u = u := fun i u hu => (hσ i).1 u (Or.inl hu)
  have hmem : ∀ i, σ i z₀ ∈ Z := by
    intro i
    obtain ⟨hzD, hz⟩ := (hZ z₀).1 hz₀
    refine (hZ _).2 ⟨fun h => hzD ?_, ?_⟩
    · rwa [(σ i).injective (hfix i _ h)] at h
    · have h2 := congrArg (σ i) hz
      rw [map_sum, map_zero] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [map_div₀, map_sub, map_intCast, hfix i u hu]
  have hinj : Function.Injective fun i => σ i z₀ := by
    intro i j hij
    by_contra h
    have h2 := hsl (z₀ - 1) 1 (one_dvd _) (by rw [pow_one]) i j h
    have h3 : σ i z₀ = σ j z₀ := hij
    rw [map_sub, map_sub, map_one, map_one, h3, sub_self, norm_zero, pow_one] at h2
    exact hr0.ne h2
  have hci : (Finset.univ.image fun i => σ i z₀).card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have him : (Finset.univ.image fun i => σ i z₀) = Z :=
    Finset.eq_of_subset_of_card_le (fun z hz => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact hmem i) (by omega)
  refine ⟨k, D, e, Z, h0, h1, hT, hDe, hun, hneg, hsum, by rw [← him, hci]; omega, hZ, ?_⟩
  intro z hz z' hz'
  rw [← him] at hz hz'
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz'
  refine ⟨⟨(σ i).symm.trans (σ j), symm_trans_mem_in_of_subset L ?_ (hσ i) (hσ j), by simp⟩, fun hfin => ?_⟩
  · refine Set.union_subset_union_right _ ?_
    rintro x ⟨m, hm⟩
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ m, pow_pos hp.pos m, hm⟩
  · by_contra hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    have hw : ∀ i, σ i z₀ - 1 = σ i (z₀ - 1) := fun i => by rw [map_sub, map_one]
    have hR := hRT p k a t (σ i z₀) (σ j z₀) r (Finset.range (p - 1)) (fun i => η ^ i) b hp2 ha hr1
      (by rw [hw, padicAlgCl_norm_algEquiv]) (by rw [hw, padicAlgCl_norm_algEquiv])
      (by rw [hw, hw, ← map_pow, ← map_pow]; exact hsl _ _ dvd_rfl (norm_pow _ _) i j hij)
      (((le_max_right _ _).trans hδ).trans_lt (by
        rw [mul_comm 2 (p - 2), pow_mul, ← hr, ← pow_mul]
        exact pow_lt_pow_right_of_lt_one₀ hr0 hr1 (by omega)))
      (((le_max_left _ _).trans hδ).trans_lt (hρ.trans (by
        rw [← hr]; exact pow_lt_pow_right_of_lt_one₀ hr0 hr1 (by omega))))
      (fun m _ => (hηi m).trans_lt (lt_of_pow_lt_pow_left₀ (p - 2) (pow_pos hr0 3).le (by
        rw [← hr, ← pow_mul]; exact pow_lt_pow_right_of_lt_one₀ hr0 hr1 (by omega)))) hb0
    rw [← hP] at hR
    have h2 := hsl _ _ dvd_rfl hR i j hij
    rw [map_sub, map_sub, map_one, map_one, (hσ i).1 _ (Or.inr hfin), (hσ j).1 _ (Or.inr hfin), sub_self, norm_zero] at h2
    exact (pow_pos hr0 _).ne h2
end ProPGrothendieck.AbsoluteGenusZero
