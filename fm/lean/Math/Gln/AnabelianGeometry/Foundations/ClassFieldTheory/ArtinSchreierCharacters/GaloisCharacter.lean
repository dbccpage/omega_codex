import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacters.Cocycle

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [CharP (HE.Cl K) p]

def artinSchreierCharacter {l : ℕ} [Fact l.Prime] (ζ : (PadicAlgCl l)ˣ) (hζ : orderOf ζ = p) (y : HE.Cl K)
    (hy : y ^ p - y ∈ (algebraMap K (HE.Cl K)).range) : HE.GK K →* (PadicAlgCl l)ˣ where
  toFun g := ζ ^ (artinSchreierExponent y hy g).val
  map_one' := by
    have : artinSchreierExponent y hy 1 = 0 := (artinSchreierExponent_zero y hy 1).2 rfl
    simp [this]
  map_mul' g h := by
    have key : ∀ n : ℕ, ζ ^ (n % p) = ζ ^ n := fun n => by rw [← hζ]; exact pow_mod_orderOf ζ n
    rw [artinSchreierExponent_mul, ZMod.val_add, key, pow_add]

variable {l : ℕ} [Fact l.Prime] (ζ : (PadicAlgCl l)ˣ) (hζ : orderOf ζ = p) (y : HE.Cl K)
  (hy : y ^ p - y ∈ (algebraMap K (HE.Cl K)).range)

theorem artinSchreierCharacter_eq_one_iff (g : HE.GK K) : artinSchreierCharacter ζ hζ y hy g = 1 ↔ g y = y := by
  rw [← artinSchreierExponent_zero y hy g]
  show ζ ^ (artinSchreierExponent y hy g).val = 1 ↔ _
  rw [← orderOf_dvd_iff_pow_eq_one, hζ, ← ZMod.val_eq_zero]
  constructor
  · intro h
    exact Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)
  · intro h; rw [h]; exact dvd_zero p

theorem artinSchreierCharacter_pow_char (g : HE.GK K) : artinSchreierCharacter ζ hζ y hy g ^ p = 1 := by
  show (ζ ^ (artinSchreierExponent y hy g).val) ^ p = 1
  have key2 : ζ ^ p = 1 := by rw [← hζ]; exact pow_orderOf_eq_one ζ
  rw [← pow_mul, mul_comm, pow_mul, key2, one_pow]

theorem isOpen_ker_artinSchreierCharacter (hint : IsIntegral K y) :
    IsOpen (((artinSchreierCharacter ζ hζ y hy).ker : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
  have : FiniteDimensional K (IntermediateField.adjoin K {y}) :=
    IntermediateField.adjoin.finiteDimensional hint
  refine Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin K {y}).fixingSubgroup) ?_
    (IntermediateField.fixingSubgroup_isOpen _)
  intro g hg
  rw [MonoidHom.mem_ker, artinSchreierCharacter_eq_one_iff]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg y
    (IntermediateField.mem_adjoin_simple_self K y)

theorem artinSchreierCharacter_eq_one_of_inertAt (hU : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ →
      ∃ b : K, y - algebraMap K (HE.Cl K) b ∈ w)
    (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) (i : HE.GK K) (hi : HE.InertAt i w) :
    artinSchreierCharacter ζ hζ y hy i = 1 := by
  rw [artinSchreierCharacter_eq_one_iff]
  obtain ⟨b, hb⟩ := hU w hw
  have h1 := hi.2 _ hb
  have e' : i (y - algebraMap K (HE.Cl K) b) = i y - algebraMap K (HE.Cl K) b := by
    rw [map_sub, AlgEquiv.commutes]
  rw [e'] at h1
  have e : i y - algebraMap K (HE.Cl K) b - (y - algebraMap K (HE.Cl K) b) = i y - y := by ring
  rw [e] at h1
  have hu := artinSchreier_galois_sub_pow_eq y hy i
  by_contra hne
  have hu0 : i y - y ≠ 0 := sub_ne_zero.2 hne
  have hv0 : 0 < w.valuation (i y - y) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hu0
  have := pow_lt_self_of_lt_one₀ hv0 h1 (Fact.out : p.Prime).one_lt
  rw [← map_pow, hu] at this
  exact lt_irrefl _ this

end FunctionFieldLFunctionRoots
end G
end PadicSections
