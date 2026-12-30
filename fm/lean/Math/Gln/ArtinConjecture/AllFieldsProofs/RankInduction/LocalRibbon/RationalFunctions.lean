import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.AnalyticRingDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RibbonLocalGluing
open ArtinAllFields.EF

section Rat
variable {B R : Type} [CommRing B] [CommRing R] {Y : Ideal R} {K : Ideal B} {f : B →+* R} {Φ : R → R → Prop}

theorem isRat_exists (hΦ : IsRat Y Φ) : ∃ a, ∃ b ∉ Y, Φ a b := by
  obtain ⟨a, b, hb, h⟩ := hΦ
  exact ⟨a, b, hb, (h a b).2 (by simp)⟩

theorem isRat_of (hY : Y.IsPrime) (hΦ : IsRat Y Φ) {a₀ b₀ c d : R} (h : Φ a₀ b₀) (hb₀ : b₀ ∉ Y)
    (e : a₀ * c - b₀ * d ∈ Y) : Φ d c := by
  obtain ⟨a, b, hb, hab⟩ := hΦ
  have h1 := (hab _ _).1 h
  refine (hab _ _).2 ((hY.mem_or_mem ?_).resolve_left hb₀)
  have e' : b₀ * (d * b - a * c) = c * (a₀ * b - a * b₀) - b * (a₀ * c - b₀ * d) := by ring
  rw [e']
  exact Y.sub_mem (Y.mul_mem_left _ h1) (Y.mul_mem_left _ e)

theorem rep_sub_mem (hY : Y.IsPrime) (hΦ : IsRat Y Φ) (hK : Y.comap f = K) {x y x' y' : B}
    (h : Φ (f x) (f y)) (h' : Φ (f x') (f y')) : x * y' - x' * y ∈ K := by
  obtain ⟨a, b, hb, hab⟩ := hΦ
  have h1 := (hab _ _).1 h
  have h2 := (hab _ _).1 h'
  rw [← hK, Ideal.mem_comap]
  refine (hY.mem_or_mem ?_).resolve_left hb
  have e : b * f (x * y' - x' * y) = f y' * (f x * b - a * f y) - f y * (f x' * b - a * f y') := by
    simp only [map_sub, map_mul]; ring
  rw [e]
  exact Y.sub_mem (Y.mul_mem_left _ h1) (Y.mul_mem_left _ h2)

theorem rep_of_sub_mem (hY : Y.IsPrime) (hΦ : IsRat Y Φ) (hK : Y.comap f = K) {x y x' y' : B}
    (h' : Φ (f x') (f y')) (hy' : y' ∉ K) (e : x * y' - x' * y ∈ K) : Φ (f x) (f y) := by
  have hy'' : f y' ∉ Y := fun m => hy' (hK ▸ Ideal.mem_comap.2 m)
  refine isRat_of hY hΦ h' hy'' ?_
  have : f (x * y' - x' * y) ∈ Y := by rw [← Ideal.mem_comap, hK]; exact e
  have e' : f x' * f y - f y' * f x = -f (x * y' - x' * y) := by simp only [map_sub, map_mul]; ring
  rw [e']
  exact Y.neg_mem this
end Rat

section Deriv
variable {R : Type} [CommRing R]

theorem deriv_pow {Y : Ideal R} (d : R →+ R ⧸ Y) (hd : ∀ a b, d (a * b) = Ideal.Quotient.mk Y a * d b + Ideal.Quotient.mk Y b * d a)
    (t : R) (e : ℕ) : d (t ^ (e + 1)) = ((e + 1 : ℕ) : R ⧸ Y) * Ideal.Quotient.mk Y t ^ e * d t := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', hd, ih, map_pow]
    push_cast; ring

theorem mem_of_forall_pow {Y Z : Ideal R} [hY : Y.IsPrime] [hZ : Z.IsPrime] (hYZ : Y ≤ Z)
    [IsNoetherianRing (R ⧸ Y)] {t P : R} (ht : t ∈ Z)
    (h : ∀ e : ℕ, ∃ s ∉ Z, ∃ x, s * P - t ^ e * x ∈ Y) : P ∈ Y := by
  set mk := Ideal.Quotient.mk Y
  set Z' := Z.map mk
  have hk : RingHom.ker mk ≤ Z := by rw [Ideal.mk_ker]; exact hYZ
  have hZ' : Z'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hk
  have memZ : ∀ r, mk r ∈ Z' ↔ r ∈ Z := fun r => Ideal.mem_quotient_iff_mem hYZ
  let A := Localization.AtPrime Z'
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing Z'.primeCompl A inferInstance
  have hm : IsLocalRing.maximalIdeal A ≠ ⊤ := Ideal.IsMaximal.ne_top inferInstance
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal A) hm
  have hT : algebraMap (R ⧸ Y) A (mk t) ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff A Z']
    exact (memZ t).2 ht
  have hP : algebraMap (R ⧸ Y) A (mk P) = 0 := by
    rw [← Ideal.mem_bot, ← hbot, Ideal.mem_iInf]
    intro e
    obtain ⟨s, hs, x, hx⟩ := h e
    have hsu : IsUnit (algebraMap (R ⧸ Y) A (mk s)) :=
      IsLocalization.map_units A (⟨mk s, fun m => hs ((memZ s).1 m)⟩ : Z'.primeCompl)
    have e1 : mk s * mk P = mk t ^ e * mk x := by
      rw [← map_mul, ← map_pow, ← map_mul, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hx
    have e2 : algebraMap (R ⧸ Y) A (mk P) = hsu.unit⁻¹ * (algebraMap (R ⧸ Y) A (mk t) ^ e * algebraMap (R ⧸ Y) A (mk x)) := by
      rw [← map_pow, ← map_mul, ← e1, map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
    rw [e2]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hT e))
  have h0 : mk P = 0 := (IsLocalization.to_map_eq_zero_iff A (Ideal.primeCompl_le_nonZeroDivisors Z')).1 hP
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

theorem mem_of_deriv {Y Z : Ideal R} [hY : Y.IsPrime] [hZ : Z.IsPrime] (hYZ : Y ≤ Z) [IsNoetherianRing (R ⧸ Y)]
    {t u : R} (ht : t ∈ Z) (htY : t ∉ Y) (hsat : ∀ z ∈ Z, ∃ s ∉ Z, ∃ r, s * z - t * r ∈ Y)
    (hn : ∀ e : ℕ, ((e + 1 : ℕ) : R) ∉ Z) (d : R →+ R ⧸ Y)
    (hd : ∀ a b, d (a * b) = Ideal.Quotient.mk Y a * d b + Ideal.Quotient.mk Y b * d a)
    (hdY : ∀ a ∈ Y, d a = 0) (hdt : d t = Ideal.Quotient.mk Y u) (hu : u ∉ Z) {P Q : R} (hP : P ∈ Z) (hQ : Q ∉ Z)
    (hPQ : Ideal.Quotient.mk Y Q * d P = Ideal.Quotient.mk Y P * d Q) : P ∈ Y := by
  classical
  by_contra hPY
  have hex : ∃ e : ℕ, ¬ ∃ s ∉ Z, ∃ x, s * P - t ^ e * x ∈ Y := by
    by_contra hall
    push_neg at hall
    exact hPY (mem_of_forall_pow hYZ ht fun e => by
      obtain ⟨s, hs, x, hx⟩ := hall e
      exact ⟨s, hs, x, hx⟩)
  have one_notMem_placeIdeal : (1 : R) ∉ Z := fun h => hZ.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hE0 : ∃ s ∉ Z, ∃ x, s * P - t ^ 0 * x ∈ Y := ⟨1, one_notMem_placeIdeal, P, by simp⟩
  have hpos : Nat.find hex ≠ 0 := fun h => Nat.find_spec hex (h ▸ hE0)
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hEe : ∃ s ∉ Z, ∃ x, s * P - t ^ e * x ∈ Y := not_not.1 (Nat.find_min hex (by omega))
  have hne : ¬ ∃ s ∉ Z, ∃ x, s * P - t ^ (e + 1) * x ∈ Y := by
    have := Nat.find_spec hex
    rw [he] at this
    exact this
  obtain ⟨s, hs, x, hx⟩ := hEe
  have hxZ : x ∉ Z := by
    intro hxZ
    obtain ⟨s', hs', r, hr⟩ := hsat x hxZ
    refine hne ⟨s' * s, fun m => (hZ.mem_or_mem m).elim hs' hs, r, ?_⟩
    have : s' * s * P - t ^ (e + 1) * r = s' * (s * P - t ^ e * x) + t ^ e * (s' * x - t * r) := by ring
    rw [this]
    exact Y.add_mem (Y.mul_mem_left _ hx) (Y.mul_mem_left _ hr)
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := by
    rcases e with _ | e'
    · exfalso
      apply hxZ
      have : x = s * P - (s * P - t ^ 0 * x) := by ring
      rw [this]
      exact Z.sub_mem (Z.mul_mem_left _ hP) (hYZ hx)
    · exact ⟨e', rfl⟩
  set mk := Ideal.Quotient.mk Y
  have e3 : mk s * mk P = mk t ^ (e' + 1) * mk x := by
    rw [← map_mul, ← map_pow, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  have e1 : mk s * d P + mk P * d s = mk t ^ (e' + 1) * d x + mk x * (((e' + 1 : ℕ) : R ⧸ Y) * mk t ^ e' * mk u) := by
    have h0 : d (s * P) = d (t ^ (e' + 1) * x) := by
      have := hdY _ hx
      rw [map_sub, sub_eq_zero] at this
      exact this
    rw [hd, hd, deriv_pow d hd, hdt, map_pow] at h0
    linear_combination h0
  have key : mk t ^ e' * (mk t * (mk x * (mk s * d Q + mk Q * d s) - mk s * mk Q * d x) -
      mk s * mk Q * mk x * ((e' + 1 : ℕ) : R ⧸ Y) * mk u) = 0 := by
    linear_combination (mk s * mk Q) * e1 - (mk s * mk s) * hPQ - (mk s * d Q + mk Q * d s) * e3
  have htn : mk t ≠ 0 := fun h => htY (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have key2 := (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ htn)
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (mk x * (mk s * d Q + mk Q * d s) - mk s * mk Q * d x)
  have hmem : t * w - s * Q * x * ((e' + 1 : ℕ) : R) * u ∈ Y := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_sub, map_mul, map_natCast]
    rw [hw]
    linear_combination key2
  have hm : s * Q * x * ((e' + 1 : ℕ) : R) * u ∈ Z := by
    have := Z.sub_mem (Z.mul_mem_right w ht) (hYZ hmem)
    simpa using this
  rcases hZ.mem_or_mem hm with h | h
  · rcases hZ.mem_or_mem h with h | h
    · rcases hZ.mem_or_mem h with h | h
      · rcases hZ.mem_or_mem h with h | h
        · exact hs h
        · exact hQ h
      · exact hxZ h
    · exact hn e' h
  · exact hu h

end Deriv
end ArtinAllFieldsProofs.RibbonLocalGluing
