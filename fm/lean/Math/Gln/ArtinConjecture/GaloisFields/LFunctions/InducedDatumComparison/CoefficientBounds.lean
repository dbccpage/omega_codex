import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.SummableOffBadPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerRankinSelbergBounds
open ArtinGalois.Pair ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.FieldTowers ArtinGalois.InducedDatumApproximation DworkFamily.St ArtinGaloisProofs.e_adj

theorem card_primes_le {F : Type} [Field F] [NumberField F] (n : ℕ) (hn : 0 < n) (W : Finset (RamanujanSelberg.Pl F))
    (hW : ∀ w ∈ W, (n : 𝓞 F) ∈ w.asIdeal) : W.card ≤ Module.finrank ℤ (𝓞 F) * n := by
  have h1 : ∏ w ∈ W, w.asIdeal ∣ Ideal.span {(n : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime (fun w _ w' _ hne => ?_) fun w hw =>
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (hW w hw))
    have := w.isMaximal; have := w'.isMaximal
    exact Ideal.isCoprime_of_isMaximal (fun h => hne (HeightOneSpectrum.ext h))
  have h2 := map_dvd Ideal.absNorm h1
  rw [map_prod, Ideal.absNorm_span_singleton] at h2
  have hn' : ((n : 𝓞 F)) = algebraMap ℤ (𝓞 F) (n : ℤ) := by simp
  rw [hn', Algebra.norm_algebraMap] at h2
  set d := Module.finrank ℤ (𝓞 F)
  have h3 : 2 ^ W.card ≤ ∏ w ∈ W, Ideal.absNorm w.asIdeal :=
    Finset.pow_card_le_prod _ _ _ fun w _ => DirichletSeriesPositivity.two_le_norm F w
  have h4 : ∏ w ∈ W, Ideal.absNorm w.asIdeal ≤ n ^ d := by
    refine (Nat.le_of_dvd (by positivity) h2).trans (le_of_eq ?_)
    rw [Int.natAbs_pow]; simp
  have h5 : n ^ d ≤ 2 ^ (d * n) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (h3.trans (h4.trans h5))


section hd
variable {k : Fld} [NumberField k] [IsCMField k]

def nn (Tw : Tower k) (p : PS Tw) : ℕ := Ideal.absNorm p.1.1.asIdeal ^ p.2

theorem q_pow_nn (Tw : Tower k) (p : PS Tw) : RamanujanSelberg.q p.1.1 ^ p.2 = (nn Tw p : ℝ) := by
  simp [nn, RamanujanSelberg.q]

theorem finite_primePowers_le (Tw : Tower k) (Y : ℝ) : {p : PS Tw | 0 < p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 ≤ Y}.Finite := by
  have hinj : Function.Injective fun w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} => w.1.asIdeal := fun a b h =>
    Subtype.ext (HeightOneSpectrum.ext h)
  have hW : {w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} | Ideal.absNorm w.1.asIdeal ≤ ⌊Y⌋₊}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 k) ⌊Y⌋₊).preimage hinj.injOn
  refine (hW.prod (Set.finite_Iic ⌊Y⌋₊)).subset ?_
  rintro ⟨w, m⟩ ⟨hm, hle⟩
  simp only [Set.mem_prod, Set.mem_setOf_eq, Set.mem_Iic]
  rw [q_pow_nn] at hle
  have hle' : nn Tw (w, m) ≤ ⌊Y⌋₊ := Nat.le_floor hle
  have h2 := DirichletSeriesPositivity.two_le_norm k w.1
  simp only [nn] at hle'
  refine ⟨le_trans (Nat.le_self_pow hm.ne' _) hle', le_trans ?_ hle'⟩
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left h2 m)

def hc (Tw : Tower k) (Δ : Dat k) (Y : ℝ) (t t' : Tw.Dat) (n : ℕ) : ℂ :=
  if (n : ℝ) ≤ Y then coN Tw Δ t t' n else 0

theorem primePowers_eq_nat_eq_inter (Tw : Tower k) (Y : ℝ) (n : ℕ) (hn : (n : ℝ) ≤ Y) :
    {p : PS Tw | 0 < p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 = (n : ℝ)} =
      {p : PS Tw | 0 < p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 ≤ Y} ∩ {p | nn Tw p = n} := by
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, q_pow_nn, Nat.cast_inj]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hn⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩

theorem cpow_nn (Tw : Tower k) (p : PS Tw) (u : ℂ) :
    ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ (-(p.2 * u)) = ((nn Tw p : ℕ) : ℂ) ^ (-u) := by
  simp only [RamanujanSelberg.q, Complex.ofReal_natCast, nn]
  rw [show -((p.2 : ℂ) * u) = (p.2 : ℂ) * (-u) by ring, Complex.natCast_cpow_natCast_mul]
  push_cast; rfl

theorem differencePolynomial_eq_sum_range (Tw : Tower k) (Δ : Dat k) {Y : ℝ} (hY : 0 ≤ Y) (t t' : Tw.Dat) (u : ℂ) :
    hd Tw Δ Y t t' u = ∑ n ∈ Finset.range (⌊Y⌋₊ + 1), hc Tw Δ Y t t' n * (n : ℂ) ^ (-u) := by
  unfold hd
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_primePowers_le Tw Y)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := nn Tw) (t := Finset.range (⌊Y⌋₊ + 1))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hnY : (n : ℝ) ≤ Y := by
      have := Finset.mem_range.1 hn
      exact (Nat.cast_le.2 (Nat.lt_succ_iff.1 this)).trans (Nat.floor_le hY)
    have e1 : ∀ p ∈ (finite_primePowers_le Tw Y).toFinset.filter (fun p => nn Tw p = n),
        co Tw Δ t t' p.1 p.2 * ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ (-(p.2 * u)) = co Tw Δ t t' p.1 p.2 * (n : ℂ) ^ (-u) := by
      intro p hp
      rw [cpow_nn, (Finset.mem_filter.1 hp).2]
    rw [Finset.sum_congr rfl e1, ← Finset.sum_mul]
    congr 1
    simp only [hc, if_pos hnY, coN]
    rw [primePowers_eq_nat_eq_inter Tw Y n hnY, finsum_mem_eq_finite_toFinset_sum _ ((finite_primePowers_le Tw Y).inter_of_left _)]
    congr 1
    ext p
    simp
  · intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.le_floor ?_
    rw [← q_pow_nn]; exact hp.2

end hd

section hdb
variable {k : Fld} [NumberField k] [IsCMField k]

theorem co_bd (Tw : Tower k) (Δ : Dat k) (t t' : Tw.Dat) {N : ℕ} {Cb : ℝ} (hCb : 0 ≤ Cb)
    (ht : ∀ w, ∀ z ∈ t w, ‖z‖ = 1) (ht' : ∀ w, ∀ z ∈ t' w, ‖z‖ = 1) (hN : ∀ w, (t w).card = N)
    (hN' : ∀ w, (t' w).card = N) (hΔ : ∀ w m, 0 < m → ‖Δ w m‖ ≤ Cb * RamanujanSelberg.q w ^ ((m : ℝ) / 2))
    (w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}) (m : ℕ) (hm : 0 < m) : ‖co Tw Δ t t' w m‖ ≤ 2 * N * Cb := by
  have hq := qpos w.1
  have hps : ‖ps (t w) m - ps (t' w) m‖ ≤ 2 * N := by
    refine (norm_sub_le _ _).trans ?_
    have h1 := (ps_le (ht w) m).trans (le_of_eq (by rw [hN]))
    have h2 := (ps_le (ht' w) m).trans (le_of_eq (by rw [hN']))
    linarith
  unfold co
  rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hQ : 0 < RamanujanSelberg.q w.1 ^ ((m : ℝ) / 2) := by positivity
  rw [div_le_iff₀ (by positivity)]
  calc ‖Δ w.1 m‖ * ‖ps (t w) m - ps (t' w) m‖ ≤ Cb * RamanujanSelberg.q w.1 ^ ((m : ℝ) / 2) * (2 * N) :=
        mul_le_mul (hΔ w.1 m hm) hps (norm_nonneg _) (by positivity)
    _ ≤ 2 * N * Cb * (m * RamanujanSelberg.q w.1 ^ ((m : ℝ) / 2)) := by
        have : (0 : ℝ) ≤ 2 * N * Cb * RamanujanSelberg.q w.1 ^ ((m : ℝ) / 2) := by positivity
        nlinarith

theorem finite_primePowers_eq_nat (Tw : Tower k) (n : ℕ) : {p : PS Tw | 0 < p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 = (n : ℝ)}.Finite :=
  (finite_primePowers_le Tw n).subset fun p hp => ⟨hp.1, le_of_eq hp.2⟩

theorem card_primePowers_eq_nat_le (Tw : Tower k) (n : ℕ) :
    (finite_primePowers_eq_nat Tw n).toFinset.card ≤ Module.finrank ℤ (𝓞 k) * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.mul_zero, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    have h1 := pow_pos (qpos p.1.1) p.2
    have h2 : RamanujanSelberg.q p.1.1 ^ p.2 = 0 := by rw [hp.2]; simp
    linarith
  · set s := (finite_primePowers_eq_nat Tw n).toFinset
    have hinj : Set.InjOn (fun p : PS Tw => p.1.1) s := by
      intro p hp p' hp' h
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hp hp'
      have h' : p.1.1 = p'.1.1 := h
      have h1 : p.1 = p'.1 := Subtype.ext h'
      have h2 : RamanujanSelberg.q p.1.1 ^ p.2 = RamanujanSelberg.q p.1.1 ^ p'.2 := by rw [hp.2, h', hp'.2]
      have h3 : p.2 = p'.2 := (pow_right_injective₀ (qpos p.1.1) (one_lt_residueCard₁₈ p.1.1).ne') h2
      exact Prod.ext h1 h3
    rw [← Finset.card_image_of_injOn hinj]
    refine card_primes_le n hn _ fun w hw => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hw
    rw [Set.Finite.mem_toFinset] at hp
    have h1 : nn Tw p = n := by exact_mod_cast (q_pow_nn Tw p).symm.trans hp.2
    rw [← h1, nn, Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) _ hp.1

theorem hc_bd (Tw : Tower k) (Δ : Dat k) (Y : ℝ) (t t' : Tw.Dat) {N : ℕ} {Cb : ℝ} (hCb : 0 ≤ Cb)
    (ht : ∀ w, ∀ z ∈ t w, ‖z‖ = 1) (ht' : ∀ w, ∀ z ∈ t' w, ‖z‖ = 1) (hN : ∀ w, (t w).card = N)
    (hN' : ∀ w, (t' w).card = N) (hΔ : ∀ w m, 0 < m → ‖Δ w m‖ ≤ Cb * RamanujanSelberg.q w ^ ((m : ℝ) / 2)) (n : ℕ) :
    ‖hc Tw Δ Y t t' n‖ ≤ (2 * N * Cb * Module.finrank ℤ (𝓞 k)) * n := by
  unfold hc
  split_ifs
  · unfold coN
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_primePowers_eq_nat Tw n)]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ (finite_primePowers_eq_nat Tw n).toFinset, ‖co Tw Δ t t' p.1 p.2‖
        ≤ ∑ _p ∈ (finite_primePowers_eq_nat Tw n).toFinset, 2 * N * Cb := Finset.sum_le_sum fun p hp =>
          co_bd Tw Δ t t' hCb ht ht' hN hN' hΔ p.1 p.2 ((Set.Finite.mem_toFinset _).1 hp).1
      _ = (finite_primePowers_eq_nat Tw n).toFinset.card * (2 * N * Cb) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Module.finrank ℤ (𝓞 k) * n : ℕ) * (2 * N * Cb) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_primePowers_eq_nat_le Tw n) (by positivity)
      _ = _ := by push_cast; ring
  · simp only [norm_zero]; positivity

theorem hc_small (Tw : Tower k) (Δ : Dat k) (Y : ℝ) (t t' : Tw.Dat) (n : ℕ) (hn : n ≤ 1) :
    hc Tw Δ Y t t' n = 0 := by
  unfold hc coN
  split_ifs
  · rw [finsum_mem_eq_finite_toFinset_sum _ (finite_primePowers_eq_nat Tw n)]
    refine Finset.sum_eq_zero fun p hp => ?_
    exfalso
    rw [Set.Finite.mem_toFinset] at hp
    have h1 := one_lt_pow₀ (one_lt_residueCard₁₈ p.1.1) hp.1.ne'
    have h2 : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    linarith [hp.2]
  · rfl

end hdb

end ArtinGaloisProofs.TowerRankinSelbergBounds
