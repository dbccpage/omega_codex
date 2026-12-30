import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.Cyclotomic

noncomputable section

namespace PadicSections
namespace G

def ratFuncCyclotomicCharacter (l : ℕ) [Fact l.Prime] (F : Type) [Field F] : HE.GK (RatFunc F) →* ℤ_[l]ˣ :=
  (cyclotomicCharacter (HE.Cl (RatFunc F)) l).comp
    (MulSemiringAction.toRingAut (HE.GK (RatFunc F)) (HE.Cl (RatFunc F)))

theorem neZero_prime_ratFunc_of_ne_char (p l : ℕ) [Fact l.Prime] (F : Type) [Field F] [CharP F p] (hp : p.Prime)
    (hlp : l ≠ p) : NeZero (l : RatFunc F) := by
  have h0 : (l : F) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff F p l] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp (Fact.out)).mp h).symm
  refine ⟨?_⟩
  intro h
  apply h0
  have : algebraMap F (RatFunc F) (l : F) = 0 := by rw [map_natCast]; exact h
  exact (algebraMap F (RatFunc F)).injective (by rw [this, map_zero])

theorem toZModPow_ratFuncCyclotomicCharacter (p l : ℕ) [Fact l.Prime] (F : Type) [Field F] [CharP F p] (hp : p.Prime)
    (hlp : l ≠ p) (c k : ℕ) (g : HE.GK (RatFunc F)) (ζ : HE.Cl (RatFunc F))
    (hζ : IsPrimitiveRoot ζ (l ^ c)) (hg : g ζ = ζ ^ k) :
    PadicInt.toZModPow c (ratFuncCyclotomicCharacter l F g : ℤ_[l]) = k := by
  haveI := neZero_prime_ratFunc_of_ne_char p l F hp hlp
  haveI : NeZero (l ^ c) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have spec := cyclotomicCharacter.spec l (L := HE.Cl (RatFunc F)) (n := c)
    (MulSemiringAction.toRingAut (HE.GK (RatFunc F)) (HE.Cl (RatFunc F)) g) ζ hζ.pow_eq_one
  have hsp : (MulSemiringAction.toRingAut (HE.GK (RatFunc F)) (HE.Cl (RatFunc F)) g) ζ = g ζ := rfl
  rw [hsp, hg] at spec
  set a := PadicInt.toZModPow c (ratFuncCyclotomicCharacter l F g : ℤ_[l]) with ha
  have spec' : ζ ^ k = ζ ^ a.val := spec
  have e1 : ζ ^ (k % l ^ c) = ζ ^ a.val := by
    rw [← spec']
    conv_rhs => rw [← Nat.div_add_mod k (l ^ c), pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hv := hζ.pow_inj (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))) (ZMod.val_lt a) e1
  apply ZMod.val_injective
  rw [← hv, ZMod.val_natCast]

theorem ratFuncCyclotomicCharacter_eq_of_apply_eq_pow (p l : ℕ) [Fact l.Prime] (F : Type) [Field F] [CharP F p] (hp : p.Prime)
    (hlp : l ≠ p) (k : ℕ) (g : HE.GK (RatFunc F))
    (hg : ∀ (t : HE.Cl (RatFunc F)) (c : ℕ), t ^ (l ^ c) = 1 → g t = t ^ k) :
    (ratFuncCyclotomicCharacter l F g : ℤ_[l]) = k := by
  haveI := neZero_prime_ratFunc_of_ne_char p l F hp hlp
  apply PadicInt.ext_of_toZModPow.mp
  intro c
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl (RatFunc F)) (l ^ c)
  rw [toZModPow_ratFuncCyclotomicCharacter p l F hp hlp c k g ζ hζ (hg ζ c hζ.pow_eq_one), map_natCast]

theorem ratFuncCyclotomicCharacter_eq_one_add_pow_mul (p l : ℕ) [Fact l.Prime] (F : Type) [Field F] [CharP F p] (hp : p.Prime)
    (hlp : l ≠ p) (c : ℕ) (g : HE.GK (RatFunc F)) (ζ : HE.Cl (RatFunc F))
    (hζ : IsPrimitiveRoot ζ (l ^ c)) (hg : g ζ = ζ) :
    ∃ u : ℤ_[l], (ratFuncCyclotomicCharacter l F g : ℤ_[l]) = 1 + (l : ℤ_[l]) ^ c * u := by
  have h := toZModPow_ratFuncCyclotomicCharacter p l F hp hlp c 1 g ζ hζ (by rw [pow_one]; exact hg)
  have hk : (ratFuncCyclotomicCharacter l F g : ℤ_[l]) - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := l) c) := by
    rw [RingHom.mem_ker, map_sub, h, Nat.cast_one, map_one, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at hk
  obtain ⟨u, hu⟩ := hk
  exact ⟨u, by linear_combination -hu⟩

theorem isOpen_setOf_galois_apply_eq_ratFunc (F : Type) [Field F] (ζ : HE.Cl (RatFunc F)) :
    IsOpen {g : HE.GK (RatFunc F) | g ζ = ζ} := by
  let S : Subgroup (HE.GK (RatFunc F)) :=
    { carrier := {g | g ζ = ζ}
      mul_mem' := by
        intro a b ha hb
        show a (b ζ) = ζ
        rw [show b ζ = ζ from hb]; exact ha
      one_mem' := rfl
      inv_mem' := by
        intro a ha
        show a.symm ζ = ζ
        rw [AlgEquiv.symm_apply_eq]; exact (show a ζ = ζ from ha).symm }
  have hle : (IntermediateField.adjoin (RatFunc F) {ζ}).fixingSubgroup ≤ S := by
    intro g hg
    exact (mem_fixingSubgroup_iff _).1 hg ζ (IntermediateField.mem_adjoin_simple_self _ ζ)
  haveI := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := RatFunc F) ζ)
  exact Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen _)

theorem frobenius_apply_rootOfUnity_eq_pow_card (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (F : Type) [Field F] [CharP F p]
    (hlp : l ≠ p) (w : ValuationSubring (HE.Cl (RatFunc F))) (g : HE.GK (RatFunc F))
    (hg : HE.FrobAt g w) (t : HE.Cl (RatFunc F)) (c : ℕ) (ht : t ^ (l ^ c) = 1) :
    g t = t ^ Nat.card (IsLocalRing.ResidueField (HE.below w)) := by
  have hl : l.Prime := Fact.out
  exact frobenius_map_rootOfUnity_eq_pow_of_valuation_sub_pow_lt_one w (l ^ c) (pow_ne_zero _ hl.ne_zero)
    (by rw [Nat.cast_pow, map_pow, valuation_prime_natCast_eq_one p l hl hlp w, one_pow])
    ((g : HE.Cl (RatFunc F) ≃+* HE.Cl (RatFunc F)) : HE.Cl (RatFunc F) →+* HE.Cl (RatFunc F)) _
    (fun a ha => hg.2 a ha) t ht

theorem inertAt_apply_rootOfUnity_eq_pow_one (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (F : Type) [Field F] [CharP F p]
    (hlp : l ≠ p) (w : ValuationSubring (HE.Cl (RatFunc F))) (g : HE.GK (RatFunc F))
    (hg : HE.InertAt g w) (t : HE.Cl (RatFunc F)) (c : ℕ) (ht : t ^ (l ^ c) = 1) :
    g t = t ^ 1 := by
  have hl : l.Prime := Fact.out
  exact frobenius_map_rootOfUnity_eq_pow_of_valuation_sub_pow_lt_one w (l ^ c) (pow_ne_zero _ hl.ne_zero)
    (by rw [Nat.cast_pow, map_pow, valuation_prime_natCast_eq_one p l hl hlp w, one_pow])
    ((g : HE.Cl (RatFunc F) ≃+* HE.Cl (RatFunc F)) : HE.Cl (RatFunc F) →+* HE.Cl (RatFunc F)) 1
    (fun a ha => by rw [pow_one]; exact hg.2 a ha) t ht

end G
end PadicSections
