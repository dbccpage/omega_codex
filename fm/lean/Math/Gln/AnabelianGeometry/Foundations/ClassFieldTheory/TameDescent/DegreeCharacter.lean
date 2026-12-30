import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeOnConstants
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.TransportStatements
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem mem_valuationSubring_of_pow_eq_self₆ {F : Type} [Field F] (w : ValuationSubring F) {N : ℕ} (hN : 2 ≤ N)
    {c : F} (hc : c ^ N = c) : c ∈ w := by
  by_contra hcw
  rw [← w.valuation_le_one_iff, not_le] at hcw
  have := lt_self_pow₀ hcw (by omega : 1 < N)
  rw [← map_pow, hc] at this
  exact lt_irrefl _ this

theorem eq_zero_of_pow_eq_self_of_valuation_lt_one₂ {F : Type} [Field F] (w : ValuationSubring F) {N : ℕ} (hN : 2 ≤ N)
    {d : F} (hd : d ^ N = d) (hv : w.valuation d < 1) : d = 0 := by
  by_contra h0
  have h1 : d ^ (N - 1) = 1 := by
    have : d ^ (N - 1) * d = 1 * d := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N), hd, one_mul]
    exact mul_right_cancel₀ h0 this
  have h2 : w.valuation d ^ (N - 1) < 1 := pow_lt_one₀ zero_le hv (by omega)
  rw [← map_pow, h1, map_one] at h2
  exact lt_irrefl _ h2

theorem card_residueField_eq_card_pow_deg {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {p : ℕ}
    (hp : p.Prime) [CharP ka p] (hK : B.IsFunField ka K) (x : B.HPlace ka K) :
    Nat.card (IsLocalRing.ResidueField x.1) = Nat.card ka ^ x.deg := by
  have hd := place_deg_pos_of_isFunField hp hK x
  have : Module.Finite ka (x.ring ⧸ (x.max).comap x.ring.subtype) :=
    Module.finite_of_finrank_pos (by unfold B.HPlace.deg at hd; omega)
  let _ := PlaceResidueAlgebra x
  rw [← Nat.card_congr (PlaceQuotientEquivResidue x).toEquiv]
  exact Module.natCard_eq_pow_finrank

def zmodPowCharacter (l : ℕ) [Fact l.Prime] {f : ℕ} [NeZero f] (ze : (PadicAlgCl l)ˣ) (hze : orderOf ze = f) :
    Multiplicative (ZMod f) →* (PadicAlgCl l)ˣ where
  toFun j := ze ^ (Multiplicative.toAdd j).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    have h := pow_mod_orderOf ze ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val)
    rw [hze] at h
    exact h

theorem existsDegreeCharacter_holds : ExistsDegreeCharacter := by
  intro l p _ hp ka K _ _ _ _ _ hK f hf ze hze
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero f := ⟨hf.ne'⟩
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap ka (HE.Cl K)).injective p
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨a, -, ha⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (a : ℕ) := by rw [Nat.card_eq_fintype_card, ha]
  have hq2 : 2 ≤ Nat.card ka := Finite.one_lt_card
  have hN : 2 ≤ p ^ ((a : ℕ) * f) := by
    rw [pow_mul, ← hq]
    calc 2 ≤ Nat.card ka := hq2
      _ = Nat.card ka ^ 1 := (pow_one _).symm
      _ ≤ Nat.card ka ^ f := Nat.pow_le_pow_right (by omega) hf
  have hqf : ∀ c : HE.Cl K, c ^ (Nat.card ka ^ f) = c → c ^ (p ^ ((a : ℕ) * f)) = c := by
    intro c hc; rw [pow_mul, ← hq]; exact hc
  let et0 := (zmodPowCharacter l ze hze).comp (galoisDegreeMod ka K hf)
  have hval : ∀ g, et0 g = ze ^ (Multiplicative.toAdd (galoisDegreeMod ka K hf g)).val := fun _ => rfl
  have hk1 : ∀ g, et0 g = 1 ↔ galoisDegreeMod ka K hf g = 1 := by
    intro g
    rw [hval, ← orderOf_dvd_iff_pow_eq_one, hze]
    constructor
    · intro h
      have h0 := Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)
      rw [ZMod.val_eq_zero] at h0
      rw [← ofAdd_toAdd (galoisDegreeMod ka K hf g), h0, ofAdd_zero]
    · intro h
      rw [h]
      simp
  have hk2 : ∀ g, galoisDegreeMod ka K hf g = 1 ↔
      ∀ c : HE.Cl K, c ^ (Nat.card ka ^ f) = c → g c = c := by
    intro g
    constructor
    · intro h c hc
      rw [apply_eq_pow_card_pow_galoisDegreeMod ka K hf g hc, h]
      simp
    · intro h
      rw [galoisDegreeMod_eq_ofAdd ka K hf g 0 (fun c hc => by rw [h c hc, pow_zero, pow_one]), Nat.cast_zero,
        ofAdd_zero]
  refine ⟨et0, fun g => (hk1 g).trans (hk2 g), ?_, ?_, ?_⟩
  · let S : Set (HE.Cl K) := {c | c ^ (Nat.card ka ^ f) = c}
    have hSE : S = ((absDegE ka (HE.Cl K) f : IntermediateField ka (HE.Cl K)) : Set (HE.Cl K)) := rfl
    have : Finite S := by rw [hSE]; exact absDegE_finite ka (HE.Cl K) hf
    have hI : ∀ x ∈ S, IsIntegral K x := fun x _ => Algebra.IsIntegral.isIntegral x
    have := IntermediateField.finiteDimensional_adjoin hI
    refine Subgroup.isOpen_mono ?_
      (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin K S))
    intro g hg
    rw [MonoidHom.mem_ker, hk1, hk2]
    intro c hc
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg c
      (IntermediateField.subset_adjoin _ _ hc)
  · intro w _ i hi
    rw [hk1, hk2]
    intro c hc
    have hc' := hqf c hc
    have hcw : c ∈ w := mem_valuationSubring_of_pow_eq_self₆ w hN hc'
    have hd : (i c - c) ^ (p ^ ((a : ℕ) * f)) = i c - c := by
      rw [sub_pow_char_pow, ← map_pow, hc']
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_self_of_valuation_lt_one₂ w hN hd (hi.2 c hcw))
  · rintro x g ⟨w, hw, hF⟩
    have hcard : Nat.card (IsLocalRing.ResidueField (HE.below w)) = Nat.card ka ^ x.deg := by
      rw [hw]; exact card_residueField_eq_card_pow_deg hp hK x
    have hgc : ∀ c : HE.Cl K, c ^ (Nat.card ka ^ f) = c → g c = c ^ (Nat.card ka ^ x.deg) := by
      intro c hc
      have hc' := hqf c hc
      have hcw : c ∈ w := mem_valuationSubring_of_pow_eq_self₆ w hN hc'
      have h3 := hF.2 c hcw
      rw [hcard] at h3
      have hd : (g c - c ^ (Nat.card ka ^ x.deg)) ^ (p ^ ((a : ℕ) * f)) =
          g c - c ^ (Nat.card ka ^ x.deg) := by
        rw [sub_pow_char_pow, ← map_pow, hc', ← pow_mul, mul_comm, pow_mul, hc']
      exact sub_eq_zero.1 (eq_zero_of_pow_eq_self_of_valuation_lt_one₂ w hN hd h3)
    rw [hval, galoisDegreeMod_eq_ofAdd ka K hf g x.deg hgc, toAdd_ofAdd, ZMod.val_natCast]
    have h := pow_mod_orderOf ze x.deg
    rw [hze] at h
    exact h

end FunctionFieldLFunctionRoots
end G
end PadicSections
