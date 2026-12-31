import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.FiniteOrderTranslations.TranslationAndTruncation

namespace AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} {q : ℕ}
  {χ : Fin q → AddChar (Fin h → ℤ_[p]) CC} {τ : Fin q → PS m CC →ₗ[CC] PS m CC}
  {T0 : AddSubgroup (Fin h → ℤ_[p])} {Ξ : Finset (Fin h → ℤ_[p])}

theorem exists_sum_firstBracket_eq_sum_representatives (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hΞ : ∀ a, ∃! ξ, ξ ∈ Ξ ∧ a - ξ ∈ T0)
    (hT : ∀ c ∈ T0, IsRestricted r (firstBracket β c)) {ι : Type} (T : Finset ι) (b : ι → Fin h → ℤ_[p])
    (k : ι → PS m CC) (hk : ∀ a ∈ T, IsRestricted r (k a)) :
    ∃ H : (Fin h → ℤ_[p]) → PS m CC, (∀ c, IsRestricted r (H c)) ∧
      ∑ a ∈ T, firstBracket β (b a) * k a = ∑ c ∈ Ξ, firstBracket β c * H c := by
  classical
  choose π hπ _ using hΞ
  refine ⟨fun c => ∑ a ∈ T with π (b a) = c, firstBracket β (b a - c) * k a, fun c => ?_, ?_⟩
  · refine (restrictedSeriesSubmodule CC r).sum_mem fun a ha => ?_
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.mp ha
    exact isRestricted.mul r (hT _ (hπ _).2) (hk a h1)
  · rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => π (b a)) (t := Ξ) fun a _ => (hπ _).1]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, ← firstBracket_add hβ, add_sub_cancel]

theorem isRestricted_of_X_pow_mul (hr : ∀ i, 0 < r i) (n : ℕ) : ∀ {g : PS m CC}, IsRestricted r (X 0 ^ n * g) →
    IsRestricted r g := by
  induction n with
  | zero => intro g hg; simpa using hg
  | succ n ih =>
    intro g hg
    rw [pow_succ, mul_assoc] at hg
    obtain ⟨K, -, hK⟩ := Le_of_restr (ih hg)
    exact (Le_of_X_mul hr 0 (K := K / r 0) (by rwa [div_mul_cancel₀ _ (hr 0).ne'])).1

theorem sum_firstBracket_mul_mem_holomorphic (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hr : ∀ i, 0 ≤ r i) (s : Finset (Fin h → ℤ_[p]))
    (k : (Fin h → ℤ_[p]) → PS m CC) (hk : ∀ c ∈ s, IsRestricted r (k c)) :
    ∑ c ∈ s, firstBracket β c * k c ∈ HolomorphicFunctions β r :=
  (thickLeafHolomorphicSubring β r hr hβ).sum_mem fun c hc => by
    obtain ⟨K, -, hK⟩ := Le_of_restr (hk c hc)
    exact ⟨K, HLe_ex _ hK⟩

theorem translation_sum_firstBracket_mul (hτ : ∀ t, isCharacterTranslation β r (coordinateAddChar 0 (χ t)) (τ t)) (t : Fin q) (k : (Fin h → ℤ_[p]) → PS m CC)
    (hk : ∀ c, IsRestricted r (k c)) :
    τ t (∑ c ∈ Ξ, firstBracket β c * k c) = ∑ c ∈ Ξ, firstBracket β c * (C (χ t c) * k c) := by
  rw [characterTranslation_sum (hτ t) Ξ (fun c => Pi.single 0 c) k fun c _ => hk c]
  simp [coordinateAddChar_apply]

theorem exists_eq_X_pow_mul_of_translates_dvd₂ (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hr : ∀ i, 0 < r i)
    (hΞ : ∀ a, ∃! ξ, ξ ∈ Ξ ∧ a - ξ ∈ T0) (hq : q ≠ 0) (h1 : ∀ t a, a ∈ T0 → χ t a = 1)
    (h2 : ∀ a, a ∉ T0 → ∑ t, χ t a = 0) (hτ : ∀ t, isCharacterTranslation β r (coordinateAddChar 0 (χ t)) (τ t))
    (H : (Fin h → ℤ_[p]) → PS m CC) (hH : ∀ c, IsRestricted r (H c)) (n : ℕ)
    (hd : ∀ t, X 0 ^ n ∣ τ t (∑ c ∈ Ξ, firstBracket β c * H c)) :
    ∃ y ∈ HolomorphicFunctions β r, ∑ c ∈ Ξ, firstBracket β c * H c = X 0 ^ n * y := by
  have key : ∀ c ∈ Ξ, ∃ k, H c = X 0 ^ n * k := fun c hc => by
    have e : ∑ t, C (χ t (-c)) * τ t (∑ c ∈ Ξ, firstBracket β c * H c) = C (q : CC) * (firstBracket β c * H c) := by
      simp only [translation_sum_firstBracket_mul hτ _ H hH, Finset.mul_sum]
      rw [Finset.sum_comm]
      have e1 : ∀ d, ∑ t, C (χ t (-c)) * (firstBracket β d * (C (χ t d) * H d)) =
          C (∑ t, χ t (d - c)) * (firstBracket β d * H d) := fun d => by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by
          rw [sub_eq_add_neg, AddChar.map_add_eq_mul, map_mul]; ring
      simp only [e1]
      rw [Finset.sum_eq_single c (fun d hd hdc => by
        rw [h2 _ fun hm => hdc ((hΞ d).unique ⟨hd, by simp⟩ ⟨hc, hm⟩)]; simp) (fun h0 => absurd hc h0)]
      simp
    have h3 : X 0 ^ n ∣ C (q : CC) * (firstBracket β c * H c) := e ▸ Finset.dvd_sum fun t _ => (hd t).mul_left _
    have h4 := h3.mul_left (C (q : CC)⁻¹ * firstBracket β (-c))
    rwa [mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq), map_one, one_mul, ← mul_assoc,
      firstBracket_neg_mul_self hβ, one_mul] at h4
  choose! k hk using key
  refine ⟨_, sum_firstBracket_mul_mem_holomorphic hβ (fun i => (hr i).le) Ξ k fun c hc => isRestricted_of_X_pow_mul hr n (hk c hc ▸ hH c), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c hc => by rw [hk c hc]; ring

theorem exists_holomorphic_prescribed_jets (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hr : ∀ i, 0 ≤ r i) (hne : Ξ.Nonempty)
    (h3 : ∀ t t', t ≠ t' → ∑ c ∈ Ξ, χ t c * χ t' (-c) = 0) (hτ : ∀ t, isCharacterTranslation β r (coordinateAddChar 0 (χ t)) (τ t))
    (c : Fin q → PS m CC) (n : ℤ) (i : ℕ) : ∃ y ∈ HolomorphicFunctions β r, ∀ t, memTruncationIdeal n i (τ t y - c t) := by
  let Y : (Fin h → ℤ_[p]) → PS m CC := fun d => firstBracket β (-d) * ∑ t, C ((Ξ.card : CC)⁻¹ * χ t (-d)) * c t
  let P : (Fin h → ℤ_[p]) → PS m CC := fun d => termsWithExponentsIn (fun I => dg I < i ∧ I 0 < n.toNat) (Y d)
  have hP : ∀ d, IsRestricted r (P d) := fun d => isRestricted_of_bounded_support n.toNat i fun I hI => by
    by_contra h0
    exact hI (by rw [coeff_termsWithExponentsIn, if_neg h0])
  have hV : ∀ d, memTruncationIdeal n i (P d - Y d) := fun d I h1 h2 => by
    rw [map_sub, coeff_termsWithExponentsIn, if_pos ⟨h1, by omega⟩, sub_self]
  refine ⟨_, sum_firstBracket_mul_mem_holomorphic hβ hr Ξ P fun d _ => hP d, fun t => ?_⟩
  have e : ∑ d ∈ Ξ, firstBracket β d * (C (χ t d) * Y d) = c t := by
    have e1 : ∀ d, firstBracket β d * (C (χ t d) * Y d) =
        ∑ t', C ((Ξ.card : CC)⁻¹) * (C (χ t d * χ t' (-d)) * c t') := fun d => by
      simp only [Y]
      rw [mul_left_comm, ← mul_assoc (firstBracket β d), mul_comm (firstBracket β d), firstBracket_neg_mul_self hβ, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t' _ => by rw [map_mul, map_mul]; ring
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
    rw [Finset.sum_eq_single t (fun t' _ ht => by rw [h3 t t' ht.symm]; simp) (fun h0 => absurd (Finset.mem_univ _) h0)]
    simp only [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hne.card_pos.ne'), map_one, one_mul]
  rw [translation_sum_firstBracket_mul hτ t P hP, ← e, ← Finset.sum_sub_distrib]
  refine memTruncationIdeal_sum _ _ fun d _ => ?_
  rw [← mul_sub, ← mul_sub]
  exact memTruncationIdeal_mul_left _ (memTruncationIdeal_mul_left _ (hV d))
end
end AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations
