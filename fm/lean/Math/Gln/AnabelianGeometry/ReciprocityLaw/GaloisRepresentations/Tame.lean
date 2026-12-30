import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Frobenius

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
open NumberField Filter Topology

namespace Tame

section valuation
variable {K F Γ : Type} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]

def ActsByPower (ν : Valuation F Γ) (σ : F ≃ₐ[K] F) (q : ℕ) : Prop :=
  ∀ x, ν x ≤ 1 → ν (σ x - x ^ q) < 1

def IsWild (ν : Valuation F Γ) (σ : F ≃ₐ[K] F) : Prop := ∀ x ≠ 0, ν (σ x - x) < ν x

variable {ν : Valuation F Γ} {σ τ φ : F ≃ₐ[K] F} {q : ℕ}

theorem IsWild.pow (h : IsWild ν σ) (n : ℕ) : IsWild ν (σ ^ n) := by
  intro x hx
  induction n with
  | zero => simpa using ν.pos_iff.2 hx
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ← sub_add_sub_cancel _ ((σ ^ n) x)]
    exact ν.map_add_lt ((h _ ((map_ne_zero _).2 hx)).trans_eq (ν.map_eq_of_sub_lt ih)) ih

theorem IsWild.apply_eq (h : IsWild ν σ) {n : ℕ} (hn : ν n = 1) {x : F} (hx : (σ ^ n) x = x) :
    σ x = x := by
  by_contra hne
  have hy := sub_ne_zero.2 hne
  have key (m : ℕ) : ν ((σ ^ m) x - x - m * (σ x - x)) < ν (σ x - x) := by
    induction m with
    | zero => simpa using ν.pos_iff.2 hy
    | succ m ih =>
      refine lt_of_eq_of_lt (congrArg ν ?_) (ν.map_add_lt (h.pow m _ hy) ih)
      rw [pow_succ, AlgEquiv.mul_apply, map_sub, Nat.cast_succ]
      ring
  simpa [hx, hn] using key n

theorem IsWild.exists_pow_apply_eq (h : IsWild ν σ) (hq : ∀ n : ℕ, n.Coprime q → ν n = 1) {n : ℕ}
    (hn : 0 < n) {x : F} (hx : (σ ^ n) x = x) : ∃ k, (σ ^ q ^ k) x = x := by
  induction n using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    by_cases hc : n.Coprime q
    · exact ⟨0, by simpa using h.apply_eq (hq n hc) hx⟩
    obtain ⟨p, hp, ⟨m, rfl⟩, r, hr⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    obtain ⟨k, hk⟩ := ih m (lt_mul_left hm hp.one_lt) (h.pow q) hm (by
      rw [← pow_mul, hr, mul_right_comm, pow_mul]
      exact (MulAction.stabilizer (F ≃ₐ[K] F) x).pow_mem hx r)
    exact ⟨k + 1, by rwa [pow_succ', pow_mul]⟩

theorem ActsByPower.mono (h : ActsByPower ν σ q) {x y : F} (hxy : ν x ≤ ν y) :
    ν (σ x) ≤ ν (σ y) := by
  obtain rfl | hy := eq_or_ne y 0
  · simpa using hxy
  have h₁ : ν (x / y) ≤ 1 := by rwa [map_div₀, div_le_one₀ (ν.pos_iff.2 hy)]
  have h₂ := ν.map_add_le (h _ h₁).le ((ν.map_pow _ q).trans_le (pow_le_one' h₁ q))
  rwa [sub_add_cancel, map_div₀, map_div₀, div_le_one₀ (ν.pos_iff.2 ((map_ne_zero _).2 hy))] at h₂

variable [IsGalois K F]

theorem exists_period (σ : F ≃ₐ[K] F) (x : F) : ∃ n, 0 < n ∧ (σ ^ n) x = x := by
  have := Subgroup.quotient_finite_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := K) x)
  obtain ⟨n, hn, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (MulAction.stabilizer (F ≃ₐ[K] F) x).index_ne_zero_of_finite σ
  exact ⟨n, hn, h⟩

theorem ActsByPower.valuation_eq (h : ActsByPower ν σ q) (x : F) : ν (σ x) = ν x := by
  obtain ⟨n, hn, hx⟩ := exists_period σ x
  have key (m : ℕ) {a b : F} (hab : ν a ≤ ν b) : ν ((σ ^ m) a) ≤ ν ((σ ^ m) b) := by
    induction m with
    | zero => exact hab
    | succ m ih => simpa only [pow_succ', AlgEquiv.mul_apply] using h.mono ih
  obtain hle | hle := le_total (ν (σ x)) (ν x)
  · have : Antitone fun m : ℕ => ν ((σ ^ m) x) := antitone_nat_of_succ_le fun m => by
      simpa only [pow_succ, AlgEquiv.mul_apply] using key m hle
    exact hle.antisymm (by simpa only [hx, pow_one] using this (show 1 ≤ n from hn))
  · have : Monotone fun m : ℕ => ν ((σ ^ m) x) := monotone_nat_of_le_succ fun m => by
      simpa only [pow_succ, AlgEquiv.mul_apply] using key m hle
    exact hle.antisymm' (by simpa only [hx, pow_one] using this (show 1 ≤ n from hn))

theorem ActsByPower.valuation_sub_lt (h : ActsByPower ν σ q) {y z : F} (hy : y ≠ 0)
    (hz : ν z = ν y) : ν (σ z - (z / y) ^ q * σ y) < ν y := by
  have e : σ z - (z / y) ^ q * σ y = (σ (z / y) - (z / y) ^ q) * σ y := by
    rw [sub_mul, ← map_mul, div_mul_cancel₀ _ hy]
  rw [e, map_mul, h.valuation_eq]
  exact mul_lt_of_lt_one_left (ν.pos_iff.2 hy) (h _ (by
    rw [map_div₀, hz, div_self (ν.ne_zero_iff.2 hy)]))

theorem ActsByPower.valuation_pow_sub_lt (h : ActsByPower ν τ 1) (n : ℕ) {y z : F} (hy : y ≠ 0)
    (hz : ν z = ν y) : ν ((τ ^ n) z) = ν y ∧ ν ((τ ^ n) z - (τ y / y) ^ n * z) < ν y := by
  induction n with
  | zero => exact ⟨hz, by simpa using ν.pos_iff.2 hy⟩
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply]
    have h₁ : ν (τ y / y * ((τ ^ n) z - (τ y / y) ^ n * z)) < ν y := by
      rw [map_mul, map_div₀, h.valuation_eq, div_self (ν.ne_zero_iff.2 hy), one_mul]
      exact ih.2
    exact ⟨(h.valuation_eq _).trans ih.1,
      lt_of_eq_of_lt (congrArg ν (by ring)) (ν.map_add_lt (h.valuation_sub_lt hy ih.1) h₁)⟩

theorem isWild_conj_mul_inv_pow (hφ : ActsByPower ν φ q) (hτ : ActsByPower ν τ 1) :
    IsWild ν (φ * τ * φ⁻¹ * (τ ^ q)⁻¹) := by
  intro x hx
  obtain ⟨y, rfl⟩ := (τ ^ q * φ).surjective x
  have hy : y ≠ 0 := (map_ne_zero _).1 hx
  obtain ⟨h₁, h₂⟩ := hτ.valuation_pow_sub_lt q hy (hφ.valuation_eq y)
  have e : φ * τ * φ⁻¹ * (τ ^ q)⁻¹ * (τ ^ q * φ) = φ * τ := by group
  rw [← AlgEquiv.mul_apply, e, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h₁]
  simpa only [sub_sub_sub_cancel_right] using
    ν.map_sub_lt (hφ.valuation_sub_lt hy (hτ.valuation_eq y)) h₂

theorem IsWild.tendsto (h : IsWild ν σ) (hq : ∀ n : ℕ, n.Coprime q → ν n = 1) :
    Tendsto (fun k : ℕ => σ ^ q ^ k) atTop (𝓝 1) := by
  have key (x : F) : ∀ᶠ k : ℕ in atTop, (σ ^ q ^ k) x = x := by
    obtain ⟨n, hn, hx⟩ := exists_period σ x
    obtain ⟨k, hk⟩ := h.exists_pow_apply_eq hq hn hx
    filter_upwards [eventually_ge_atTop k] with j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [pow_add, pow_mul]
    exact (MulAction.stabilizer (F ≃ₐ[K] F) x).pow_mem hk _
  refine tendsto_def.2 fun s hs => ?_
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff K F s).1 hs
  filter_upwards [eventually_all.2 fun i => key (Module.finBasis K E i)] with k hk
  have : (σ ^ q ^ k).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap :=
    (Module.finBasis K E).ext hk
  exact hE fun x => LinearMap.congr_fun this x

end valuation

section integers
open IntermediateField
variable {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (𝔓 : Ideal (𝓞 F)) [𝔓.IsPrime]

theorem exists_mul_eq_or_mul_eq (x : F) :
    ∃ a s : 𝓞 F, s ∉ 𝔓 ∧ (x * s = a ∨ x * a = s) := by
  have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : NumberField ℚ⟮x⟯ := .of_module_finite ℚ _
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (𝔓.under (𝓞 ℚ⟮x⟯)) Ideal.IsPrime.ne_top'
  obtain ⟨a, s, h⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq
    ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField _)⟩
    (AdjoinSimple.gen ℚ x)
  exact ⟨algebraMap _ _ a, algebraMap _ _ s.1, fun hs => s.2 (hle hs),
    h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

def valuationSubring : ValuationSubring F where
  carrier := {x | ∃ a s : 𝓞 F, s ∉ 𝔓 ∧ x * s = a}
  zero_mem' := ⟨0, 1, 𝔓.primeCompl.one_mem, by simp⟩
  one_mem' := ⟨1, 1, 𝔓.primeCompl.one_mem, by simp⟩
  neg_mem' := fun ⟨a, s, hs, h⟩ => ⟨-a, s, hs, by simp [h]⟩
  mul_mem' := fun ⟨a, s, hs, h⟩ ⟨b, t, ht, k⟩ => ⟨a * b, s * t, 𝔓.primeCompl.mul_mem hs ht, by
    simp only [map_mul, ← h, ← k]; ring⟩
  add_mem' := fun ⟨a, s, hs, h⟩ ⟨b, t, ht, k⟩ =>
    ⟨a * t + b * s, s * t, 𝔓.primeCompl.mul_mem hs ht, by
      simp only [map_mul, map_add, ← h, ← k]; ring⟩
  mem_or_inv_mem' x := by
    obtain rfl | hx := eq_or_ne x 0
    · exact .inl ⟨0, 1, 𝔓.primeCompl.one_mem, by simp⟩
    obtain ⟨a, s, hs, h | h⟩ := exists_mul_eq_or_mul_eq 𝔓 x
    · exact .inl ⟨a, s, hs, h⟩
    · exact .inr ⟨a, s, hs, by rw [← h, inv_mul_cancel_left₀ hx]⟩

theorem valuation_le_one (a : 𝓞 F) : (valuationSubring 𝔓).valuation a ≤ 1 :=
  ((valuationSubring 𝔓).valuation_le_one_iff _).2 ⟨a, 1, 𝔓.primeCompl.one_mem, by simp⟩

theorem valuation_lt_one_iff (a : 𝓞 F) : (valuationSubring 𝔓).valuation a < 1 ↔ a ∈ 𝔓 := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  have ha' : (a : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 ha
  rw [← not_le, Valuation.one_le_val_iff _ ha', ValuationSubring.valuation_le_one_iff, not_iff_comm]
  refine ⟨fun h => ⟨1, a, h, inv_mul_cancel₀ ha'⟩, fun ⟨b, s, hs, h⟩ hmem => hs ?_⟩
  obtain rfl : s = a * b := RingOfIntegers.ext ((inv_mul_eq_iff_eq_mul₀ ha').1 h)
  exact 𝔓.mul_mem_right _ hmem

theorem valuation_eq_one {a : 𝓞 F} (h : a ∉ 𝔓) : (valuationSubring 𝔓).valuation a = 1 :=
  (valuation_le_one 𝔓 a).eq_of_not_lt (mt (valuation_lt_one_iff 𝔓 a).1 h)

theorem valuation_natCast_eq_one {q : ℕ} (hq : (q : 𝓞 F) ∈ 𝔓) (n : ℕ) (hn : n.Coprime q) :
    (valuationSubring 𝔓).valuation n = 1 := by
  refine valuation_eq_one 𝔓 (a := n) fun h => 𝔓.primeCompl.one_mem ?_
  obtain ⟨a, b, e⟩ := hn.cast (R := 𝓞 F)
  exact e ▸ 𝔓.add_mem (𝔓.mul_mem_left a h) (𝔓.mul_mem_left b hq)

variable {K : Type} [Field K] [Algebra K F] {σ : F ≃ₐ[K] F}

theorem actsByPower {q : ℕ} (h : ∀ x, σ • x - x ^ q ∈ 𝔓) :
    ActsByPower (valuationSubring 𝔓).valuation σ q := by
  intro x hx
  obtain ⟨a, s, hs, e⟩ := ((valuationSubring 𝔓).valuation_le_one_iff x).1 hx
  have hsq : s ^ q ∉ 𝔓 := 𝔓.primeCompl.pow_mem hs q
  have hσ : σ • s ∉ 𝔓 := fun k => hsq ((𝔓.sub_mem_iff_right k).1 (h s))
  have key := (valuation_lt_one_iff 𝔓 _).2
    (𝔓.sub_mem (𝔓.mul_mem_left (s ^ q) (h a)) (𝔓.mul_mem_left (a ^ q) (h s)))
  refine lt_of_eq_of_lt ?_ key
  rw [← mul_one ((valuationSubring 𝔓).valuation (σ x - x ^ q)),
    ← valuation_eq_one 𝔓 (𝔓.primeCompl.mul_mem hσ hsq), ← map_mul]
  refine congrArg _ ?_
  change _ * (σ s * (s : F) ^ q) =
    (s : F) ^ q * (σ a - (a : F) ^ q) - (a : F) ^ q * (σ s - (s : F) ^ q)
  rw [← e, map_mul]
  ring

theorem IsWild.smul_sub_mem (h : IsWild (valuationSubring 𝔓).valuation σ) (x : 𝓞 F) :
    σ • x - x ∈ 𝔓 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  exact (valuation_lt_one_iff 𝔓 _).1
    ((h x (RingOfIntegers.coe_ne_zero_iff.2 hx)).trans_le (valuation_le_one 𝔓 x))

end integers
end Tame

theorem tameRelation : TameRelation := by
  rintro K _ _ v τ ⟨𝔓, h𝔓, hv, hτ⟩
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := .trans ℚ K _
  obtain ⟨φ, hφ⟩ := exists_frobenius_of_liesOver v 𝔓
  have h := Tame.isWild_conj_mul_inv_pow (Tame.actsByPower 𝔓 hφ)
    (Tame.actsByPower 𝔓 (σ := τ) (by simpa only [pow_one] using hτ))
  refine ⟨φ, ⟨𝔓, h𝔓, hv, hφ⟩, ⟨𝔓, h𝔓, hv, h.smul_sub_mem 𝔓⟩,
    h.tendsto (Tame.valuation_natCast_eq_one 𝔓 ?_)⟩
  simpa only [map_natCast] using (𝔓.mem_of_liesOver v.asIdeal _).1 v.asIdeal.absNorm_mem

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
