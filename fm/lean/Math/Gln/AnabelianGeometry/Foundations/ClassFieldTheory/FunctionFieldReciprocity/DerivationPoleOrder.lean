import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.IntegralDerivations
import Gln.AnabelianGeometry.Foundations.Curves.Residues.BoundedPoleProjection
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.PoleOrderOfDerivation
open HE HR FieldOfCover IntegralDerivations FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
theorem psi (p : ℕ) [Fact p.Prime] (E R : Type) [Field E] [CharP E p] [Field R] (ζ : R) (h : ζ ^ p = 1) :
    ∃ ψ : AddChar E R, ∀ n : ℕ, ψ n = ζ ^ n := by
  let : Algebra (ZMod p) E := ZMod.algebra E p
  obtain ⟨L, hL⟩ := (Algebra.linearMap (ZMod p) E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap (ZMod p) E).injective)
  refine ⟨(AddChar.zmodChar p h).compAddMonoidHom L.toAddMonoidHom, fun n => ?_⟩
  have : L n = n := by simpa using LinearMap.congr_fun hL (n : ZMod p)
  simp [this, AddChar.zmodChar_apply']
theorem root {K R : Type} [Field K] [Field R] (p : ℕ) [Fact p.Prime] [CharP K p] (L : GaloisDiscreteIntegralDerivations K) (et : GK K →* Rˣ)
    (ho : IsOpen (et.ker : Set (GK K))) (hp : ∀ g, et g ^ p = 1) (i : GK K) (hi : et i ≠ 1) :
    ∃ (φ : K) (y : Cl K), y ^ p - y = algebraMap K _ φ ∧ i y = y + 1 ∧ ∀ g, ∃ n : ℕ, g y = y + n ∧ et g = et i ^ n := by
  have pp : p.Prime := Fact.out
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  have : CharP (Module.End K (Cl K)) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  let T : Module.End K (Cl K) := i.toLinearMap - 1
  have hT : ∀ z, T z = i z - z := fun z => rfl
  have hF : ∀ z, z ∈ LL et.ker → T z ∈ LL et.ker := fun z hz =>
    sub_mem ((fx _).1 (fixedBy_apply_of_normalizes (fun u hu => by simpa [MonoidHom.mem_ker] using hu) ((fx _).2 hz))) hz
  have hF' : ∀ n z, z ∈ LL et.ker → (T ^ n) z ∈ LL et.ker := fun n z hz => by
    induction n with
    | zero => exact hz
    | succ n ih => rw [pow_succ']; exact hF _ ih
  have hpw : ∀ n z, ((i.toLinearMap : Module.End K (Cl K)) ^ n) z = (i ^ n) z := fun n z => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; rfl
  obtain ⟨z, hz, hz'⟩ : ∃ z, ProductFormulaTraceTheory.IsSeparableFixedBy et.ker z ∧ i z ≠ z := by
    by_contra hc
    push Not at hc
    exact hi ((L _ ho).1 i hc)
  have h0 : ∃ n, (T ^ (n + 1)) z = 0 := ⟨p - 1, by
    rw [Nat.sub_add_cancel pp.one_le, sub_pow_char_of_commute p (Commute.one_right _), one_pow, LinearMap.sub_apply, hpw,
      hz.2 _ (by rw [MonoidHom.mem_ker, map_pow, hp])]
    exact sub_self _⟩
  have h1 := Nat.find_spec h0
  have h2 : Nat.find h0 ≠ 0 := fun e => hz' (by rw [e, zero_add, pow_one, hT] at h1; exact sub_eq_zero.1 h1)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h2
  have h3 := Nat.find_min h0 (m := m) (by omega)
  rw [hm, Nat.succ_eq_add_one, pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hT, sub_eq_zero] at h1
  rw [pow_succ', Module.End.mul_apply] at h3
  have hw := hF' m z ((fx _).1 hz)
  generalize (T ^ m) z = w at h1 h3 hw
  have hy : w / T w ∈ LL et.ker := div_mem hw (hF _ hw)
  have e1 : i (w / T w) = w / T w + 1 := by
    rw [map_div₀, h1, div_add_one h3, hT]; congr 1; ring
  generalize w / T w = y at hy e1
  have e2 : ∀ n : ℕ, (i ^ n) y = y + n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, e1, map_natCast]; push_cast; ring
  have hζ : IsPrimitiveRoot (et i : R) p := by
    rw [IsPrimitiveRoot.coe_units_iff, ← orderOf_eq_prime (hp i) hi]; exact IsPrimitiveRoot.orderOf _
  have e3 : ∀ g, ∃ n : ℕ, g y = y + n ∧ et g = et i ^ n := fun g => by
    have : NeZero p := ⟨pp.ne_zero⟩
    obtain ⟨n, -, hn⟩ := hζ.eq_pow_of_pow_eq_one (ξ := (et g : R)) (by rw [← Units.val_pow_eq_pow_val, hp, Units.val_one])
    have e : et g = et i ^ n := Units.ext (by rw [← hn, Units.val_pow_eq_pow_val])
    refine ⟨n, ?_, e⟩
    have := ((fx _).2 hy).2 ((i ^ n)⁻¹ * g) (by simp [MonoidHom.mem_ker, e])
    rw [← e2, ← this, ← AlgEquiv.mul_apply (i ^ n), mul_inv_cancel_left, this]
  obtain ⟨φ, hφ⟩ := mem_range_algebraMap_of_fixedBy_top (y := y ^ p - y) ⟨((fx _).2 (sub_mem (pow_mem hy p) hy)).1, fun g _ => by
    obtain ⟨n, hn, -⟩ := e3 g
    have : (n : Cl K) ^ p = n := map_natCast (frobenius (Cl K) p) n
    rw [map_sub, map_pow, hn, add_pow_char, this]; ring⟩
  exact ⟨φ, y, hφ.symm, e1, e3⟩
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] [Finite ka] (p : ℕ) [Fact p.Prime] [CharP ka p]
theorem res (hB : FunctionFieldBasicProperties ka K) (x : B.HPlace ka K) (u : K) (hu : u ∈ x.1) : ∃ c ∈ x.1, Og x (u - c ^ p) 1 := by
  have pp : p.Prime := Fact.out
  obtain ⟨h1, h2⟩ := hB.2.2.2.2.2.2.1 x
  have := Fintype.ofFinite ka
  obtain ⟨s, -, hs⟩ := FiniteField.card ka p
  rw [Nat.card_eq_fintype_card (α := ka), hs, ← pow_mul] at h2
  change Nat.card (IsLocalRing.ResidueField x.1) = _ at h2
  have : Finite (IsLocalRing.ResidueField x.1) := Nat.finite_of_card_ne_zero (by rw [h2]; exact pow_ne_zero _ pp.ne_zero)
  have := Fintype.ofFinite (IsLocalRing.ResidueField x.1)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero s.ne_zero (by omega : x.deg ≠ 0))
  refine ⟨u ^ p ^ m, pow_mem hu _, BoundedPoleProjection.of_lt ?_⟩
  have : (⟨u, hu⟩ - ⟨u, hu⟩ ^ p ^ (m + 1) : x.1) ∈ IsLocalRing.maximalIdeal x.1 := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, ← Nat.succ_eq_add_one, ← hm, ← h2, Nat.card_eq_fintype_card,
      FiniteField.pow_card, sub_self]
  rw [ValuationSubring.valuation_lt_one_iff] at this
  rw [← pow_mul, ← pow_succ]
  simpa using this
theorem red (hB : FunctionFieldBasicProperties ka K) (x : B.HPlace ka K) (n : ℕ) : ∀ φ : K, Og x φ (-n) → ∃ b : K, φ + (b ^ p - b) ∈ x.1 ∨
    ∃ e : ℕ, ¬ p ∣ e ∧ Og x (φ + (b ^ p - b)) (-e) ∧ ¬ Og x (φ + (b ^ p - b)) (1 - e) := by
  have pp : p.Prime := Fact.out
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨t, ht⟩ := hB.1 x
  have t0 := BoundedPoleProjection.ne0 ht
  induction n with
  | zero => exact fun φ h => ⟨0, Or.inl (by simpa [pp.ne_zero] using BoundedPoleProjection.mem ⟨t, ht⟩ (by simpa using h))⟩
  | succ n ih =>
    intro φ h
    by_cases h1 : Og x φ (-n)
    · exact ih φ h1
    by_cases h2 : p ∣ n + 1
    swap
    · exact ⟨0, Or.inr ⟨n + 1, h2, by simpa [pp.ne_zero] using h, by simpa [pp.ne_zero] using h1⟩⟩
    obtain ⟨m, hm⟩ := h2
    obtain ⟨c, hc, hc'⟩ := res p hB x (φ * t ^ ((n + 1 : ℕ) : ℤ)) (BoundedPoleProjection.mem ⟨t, ht⟩ (by
      simpa only [neg_add_cancel] using BoundedPoleProjection.mul h (BoundedPoleProjection.pw ht ((n + 1 : ℕ) : ℤ))))
    have hmn : m ≤ n := by have := pp.two_le; nlinarith
    have a1 := BoundedPoleProjection.mono (BoundedPoleProjection.mul hc' (BoundedPoleProjection.pw ht (-((n + 1 : ℕ) : ℤ)))) (n := -n) (by omega)
    have a2 := BoundedPoleProjection.mono (BoundedPoleProjection.mul (BoundedPoleProjection.of_mem hc) (BoundedPoleProjection.pw ht (-(m : ℤ)))) (n := -n) (by omega)
    obtain ⟨b, hb⟩ := ih _ (BoundedPoleProjection.add a1 a2)
    refine ⟨b - c * t ^ (-(m : ℤ)), ?_⟩
    convert hb using 1
    all_goals
      have : φ + ((b - c * t ^ (-(m : ℤ))) ^ p - (b - c * t ^ (-(m : ℤ)))) =
          (φ * t ^ ((n + 1 : ℕ) : ℤ) - c ^ p) * t ^ (-((n + 1 : ℕ) : ℤ)) + c * t ^ (-(m : ℤ)) + (b ^ p - b) := by
        rw [sub_pow_char, hm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_pow, inv_pow, ← pow_mul, mul_comm m p]
        field_simp
        ring
      rw [this]
omit [Finite ka] in
theorem der {x : B.HPlace ka K} {t φ : K} (ht : B.IsUnif x t) {e : ℕ} (he : ¬ p ∣ e) (h : Og x φ (-e)) (h' : ¬ Og x φ (1 - e))
    (δ : Derivation ka K K) (h1 : δ t = 1) (h2 : ∀ a ∈ x.1, δ a ∈ x.1) : ¬ Og x (δ φ) (-e) := fun h3 => by
  have t0 := BoundedPoleProjection.ne0 ht
  have e0 : (e : ka) ≠ 0 := fun z => he ((CharP.cast_eq_zero_iff ka p e).1 z)
  have e1 : (e : K) ≠ 0 := by rw [← map_natCast (algebraMap ka K)]; exact (map_ne_zero _).2 e0
  have a0 := BoundedPoleProjection.of_mem (h2 (φ * t ^ (e : ℤ)) (BoundedPoleProjection.mem ⟨t, ht⟩ (by
      simpa only [neg_add_cancel] using BoundedPoleProjection.mul h (BoundedPoleProjection.pw ht (e : ℤ)))))
  have a1 := BoundedPoleProjection.sub a0 (by simpa only [neg_add_cancel] using BoundedPoleProjection.mul h3 (BoundedPoleProjection.pw ht (e : ℤ)))
  have a2 := BoundedPoleProjection.mul (BoundedPoleProjection.of_mem (x.2.1 (e : ka)⁻¹)) (BoundedPoleProjection.mul a1 (BoundedPoleProjection.pw ht (1 - (e : ℤ))))
  apply h'
  convert a2 using 1
  · rw [Derivation.leibniz, Derivation.leibniz_zpow, h1, map_inv₀, map_natCast, zpow_sub₀ t0, zpow_sub₀ t0]
    simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_natCast, zpow_natCast, zpow_one]
    field_simp
    ring
  · ring
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.PoleOrderOfDerivation
