import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Statement
import Mathlib.RingTheory.ZMod.UnitsCyclic

noncomputable section

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem b_isUnit {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a - 1) : IsUnit a := by
  rw [PadicInt.isUnit_iff]
  obtain ⟨t, ht⟩ := ha
  have e : a = 1 + (p : ℤ_[p]) * t := by linear_combination ht
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have h1 : ‖(p : ℤ_[p]) * t‖ < ‖(1 : ℤ_[p])‖ := by
    rw [norm_mul, PadicInt.norm_p, norm_one]
    calc (p : ℝ)⁻¹ * ‖t‖ ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one t) (by positivity)
      _ < 1 := by rw [mul_one]; exact hp1
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne', max_eq_left h1.le, norm_one]

theorem b_cast_one (k : ℕ) (x : ℤ) :
    ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
      (1 + (p : ZMod (p ^ (k + 1))) * (x : ZMod (p ^ (k + 1)))) = 1 := by
  rw [map_add, map_one, map_mul, map_natCast, map_intCast, ZMod.natCast_self, zero_mul, add_zero]

theorem b_toZMod (k : ℕ) (a t : ℤ_[p]) (h : a = 1 + (p : ℤ_[p]) * t) :
    PadicInt.toZModPow (k + 1) a =
      1 + (p : ZMod (p ^ (k + 1))) * (((t.appr (k + 1) : ℕ) : ℤ) : ZMod (p ^ (k + 1))) := by
  rw [h, map_add, map_one, map_mul, map_natCast, Int.cast_natCast]
  rfl

theorem b_gen (hp3 : 3 ≤ p) (g : ℤ_[p]) (hg : (p : ℤ_[p]) ^ 2 ∣ g - (1 + p)) (a : ℤ_[p])
    (ha : (p : ℤ_[p]) ∣ a - 1) (m : ℕ) : ∃ n : ℕ, (p : ℤ_[p]) ^ m ∣ a - g ^ n := by
  rcases m with _ | k
  · exact ⟨0, by simp⟩
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨t, ht⟩ := hg
  obtain ⟨s, hs⟩ := ha
  have hg1 : (p : ℤ_[p]) ∣ g - 1 := ⟨1 + p * t, by linear_combination ht⟩
  have hgu : IsUnit g := b_isUnit hg1
  have hau : IsUnit a := b_isUnit ⟨s, hs⟩
  set f := PadicInt.toZModPow (p := p) (k + 1) with hf
  set a' : ℤ := 1 + p * ((t.appr (k + 1) : ℕ) : ℤ) with ha'
  have hfg : f g = 1 + (p : ZMod (p ^ (k + 1))) * (a' : ZMod (p ^ (k + 1))) := by
    have e : g = 1 + (p : ℤ_[p]) * (1 + p * t) := by linear_combination ht
    rw [hf, b_toZMod k g (1 + p * t) e]
    have e2 : PadicInt.toZModPow (k + 1) (1 + (p : ℤ_[p]) * t) =
        (((1 + (p : ℤ_[p]) * t).appr (k + 1) : ℕ) : ZMod (p ^ (k + 1))) := rfl
    have e3 := b_toZMod k (1 + (p : ℤ_[p]) * t) t rfl
    rw [e2] at e3
    rw [Int.cast_natCast, e3, ha']
    push_cast
    ring
  have ha'p : ¬ (p : ℤ) ∣ a' := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := by
      have := dvd_sub h (dvd_mul_right (p : ℤ) ((t.appr (k + 1) : ℕ) : ℤ))
      rwa [ha', add_sub_cancel_right] at this
    have h2 := Int.eq_one_of_dvd_one (by positivity) h1
    have h3 : p = 1 := by exact_mod_cast h2
    exact hp.out.one_lt.ne' h3
  have hord : orderOf (f g) = p ^ k := by
    rw [hfg]; exact ZMod.orderOf_one_add_mul_prime hp.out (by omega) a' ha'p k
  set ug : (ZMod (p ^ (k + 1)))ˣ := (hgu.map f).unit with hug
  set ua : (ZMod (p ^ (k + 1)))ˣ := (hau.map f).unit with hua
  have hugv : (ug : ZMod (p ^ (k + 1))) = f g := IsUnit.unit_spec _
  have huav : (ua : ZMod (p ^ (k + 1))) = f a := IsUnit.unit_spec _
  have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
  set φ := ZMod.unitsMap hdvd with hφ
  have hugK : ug ∈ φ.ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [ZMod.unitsMap_val, hugv, hfg, Units.val_one]
    exact b_cast_one k a'
  have huaK : ua ∈ φ.ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [ZMod.unitsMap_val, huav, Units.val_one, hf,
      b_toZMod k a s (by linear_combination hs)]
    exact b_cast_one k _
  have hordu : orderOf ug = p ^ k := by rw [← orderOf_units, hugv, hord]
  have hcardK : Nat.card φ.ker = p ^ k := by
    have h1 := φ.ker.card_mul_index
    have c1 : Nat.card (ZMod p)ˣ = p - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
    have c2 : Nat.card (ZMod (p ^ (k + 1)))ˣ = p ^ k * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow hp.out (by omega), Nat.add_sub_cancel]
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 (ZMod.unitsMap_surjective hdvd),
      Subgroup.card_top, c1, c2] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.out.one_lt) h1
  have hle : Subgroup.zpowers ug ≤ φ.ker := Subgroup.zpowers_le.2 hugK
  have heq : Subgroup.zpowers ug = φ.ker :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, hordu, hcardK])
  have hmem : ua ∈ Subgroup.zpowers ug := heq ▸ huaK
  obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.2 hmem
  refine ⟨n, ?_⟩
  have h1 : f (a - g ^ n) = 0 := by
    have := congrArg (fun u : (ZMod (p ^ (k + 1)))ˣ => (u : ZMod (p ^ (k + 1)))) hn
    simp only [Units.val_pow_eq_pow_val, hugv, huav] at this
    rw [map_sub, map_pow, this, sub_self]
  have h2 : a - g ^ n ∈ RingHom.ker f := h1
  rw [hf, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h2
  exact h2

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
