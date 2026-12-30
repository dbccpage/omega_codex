import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel

open Finset

noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

theorem ne_zero_of_pow_eq_of_ne_zero {u z : K} (hu : u ≠ 0) {n : ℕ} (hn : 0 < n) (hz : z ^ n = u) :
    z ≠ 0 := by
  rintro rfl
  rw [zero_pow hn.ne'] at hz
  exact hu hz.symm

def unitsDivisibleByNat : DivisibleBy (Additive Kˣ) ℕ where
  div a n := if hn : n = 0 then 0 else
    Additive.ofMul (Units.mk0
      (Classical.choose (IsAlgClosed.exists_pow_nat_eq ((Additive.toMul a : Kˣ) : K)
        (Nat.pos_of_ne_zero hn)))
      (ne_zero_of_pow_eq_of_ne_zero (Units.ne_zero _) (Nat.pos_of_ne_zero hn)
        (Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq ((Additive.toMul a : Kˣ) : K)
          (Nat.pos_of_ne_zero hn)))))
  div_zero a := by simp
  div_cancel {n} a hn := by
    rw [dif_neg hn]
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_ofMul]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0]
    exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq ((Additive.toMul a : Kˣ) : K)
      (Nat.pos_of_ne_zero hn))

def unitsDivisibleByInt : DivisibleBy (Additive Kˣ) ℤ :=
  @AddGroup.divisibleByIntOfDivisibleByNat (Additive Kˣ) _ unitsDivisibleByNat

open Classical in
theorem exists_characters_sum_eq_ite_mem {V : Type} [AddCommGroup V] (W L : AddSubgroup V) (hWL : W ≤ L)
    (hfin : Finite (L ⧸ W.addSubgroupOf L)) (htor : ∀ v : V, ∃ k : ℕ, 0 < k ∧ k • v ∈ L) :
    ∃ (ι : Type) (_ : Fintype ι) (ζ : ι → V →+ Additive Kˣ),
      (Fintype.card ι : K) ≠ 0 ∧
      (∀ i, ∀ w ∈ W, ζ i w = 0) ∧
      (∀ i v, ∃ m : ℕ, 0 < m ∧ ((Additive.toMul (ζ i v) : Kˣ) : K) ^ m = 1) ∧
      (∀ c ∈ L, ∑ i, ((Additive.toMul (ζ i c) : Kˣ) : K) =
        if c ∈ W then (Fintype.card ι : K) else 0) := by
  classical
  let Q := Multiplicative (L ⧸ W.addSubgroupOf L)
  have : Finite Q := hfin
  haveI : Fintype Q := Fintype.ofFinite Q
  haveI : NeZero ((Monoid.exponent Q : ℕ) : K) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  haveI : Finite (Q →* Kˣ) := by
    apply Nat.finite_of_card_ne_zero
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q K]
    exact Nat.card_pos.ne'
  haveI : Fintype (Q →* Kˣ) := Fintype.ofFinite _
  let q : L → Q := fun a => Multiplicative.ofAdd (QuotientAddGroup.mk a)
  have hq0 : q 0 = 1 := by simp [q]
  have hqadd : ∀ a b, q (a + b) = q a * q b := by intro a b; simp [q]
  let g : (Q →* Kˣ) → (L →+ Additive Kˣ) := fun φ =>
    { toFun := fun a => Additive.ofMul (φ (q a))
      map_zero' := by rw [hq0, map_one, ofMul_one]
      map_add' := fun a b => by rw [hqadd, map_mul, ofMul_mul] }
  have hext : ∀ φ : Q →* Kˣ, ∃ e : V →+ Additive Kˣ, e.comp L.subtype = g φ := by
    intro φ
    let _ := (unitsDivisibleByInt : DivisibleBy (Additive Kˣ) ℤ)
    exact (Module.Baer.of_divisible (Additive Kˣ)).extension_property_addMonoidHom L.subtype
      Subtype.val_injective (g φ)
  choose ζ hζ using hext
  have hζL : ∀ φ (a : L), ζ φ a = Additive.ofMul (φ (q a)) := by
    intro φ a
    have := congrArg (fun e => e a) (hζ φ)
    simpa [g] using this
  have hqW : ∀ a : L, q a = 1 ↔ (a : V) ∈ W := by
    intro a
    show Multiplicative.ofAdd (QuotientAddGroup.mk a : L ⧸ W.addSubgroupOf L) = 1 ↔ _
    rw [ofAdd_eq_one, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  refine ⟨Q →* Kˣ, inferInstance, ζ, ?_, ?_, ?_, ?_⟩
  · exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  · intro φ w hw
    have := hζL φ ⟨w, hWL hw⟩
    rw [(hqW ⟨w, hWL hw⟩).2 hw, map_one, ofMul_one] at this
    exact this
  · intro φ v
    obtain ⟨k, hk, hkv⟩ := htor v
    refine ⟨k * Fintype.card Q, Nat.mul_pos hk Fintype.card_pos, ?_⟩
    have h1 : ζ φ (k • v) = Additive.ofMul (φ (q ⟨k • v, hkv⟩)) := hζL φ ⟨k • v, hkv⟩
    rw [map_nsmul] at h1
    have h2 : (Additive.toMul (ζ φ v)) ^ k = φ (q ⟨k • v, hkv⟩) := by
      rw [← toMul_nsmul, h1, toMul_ofMul]
    rw [pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, h2, ← map_pow,
      pow_card_eq_one, map_one, Units.val_one]
  · intro c hc
    have hval : ∀ φ : Q →* Kˣ, ((Additive.toMul (ζ φ c) : Kˣ) : K) = (φ (q ⟨c, hc⟩) : K) := by
      intro φ
      have h : ζ φ c = Additive.ofMul (φ (q ⟨c, hc⟩)) := hζL φ ⟨c, hc⟩
      rw [h, toMul_ofMul]
    simp only [hval]
    split_ifs with hcW
    · rw [(hqW ⟨c, hc⟩).2 hcW]
      simp
    · have hne : q ⟨c, hc⟩ ≠ 1 := fun h => hcW ((hqW ⟨c, hc⟩).1 h)
      obtain ⟨φ₀, hφ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q K hne
      set T := ∑ φ : Q →* Kˣ, (φ (q ⟨c, hc⟩) : K) with hT
      have hshift : T = (φ₀ (q ⟨c, hc⟩) : K) * T := by
        rw [hT, Finset.mul_sum]
        rw [← Equiv.sum_comp (Equiv.mulLeft φ₀)]
        refine Finset.sum_congr rfl fun φ _ => ?_
        simp [MonoidHom.mul_apply, Units.val_mul]
      have hne' : (φ₀ (q ⟨c, hc⟩) : K) ≠ 1 := fun h => hφ₀ (Units.ext (by simpa using h))
      have : (1 - (φ₀ (q ⟨c, hc⟩) : K)) * T = 0 := by rw [sub_mul, one_mul, ← hshift, sub_self]
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h).symm hne'
      · exact h

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel
