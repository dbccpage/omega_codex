import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation

theorem coprime_residueNorm_of_frobAt {K : Type} [Field K] [NumberField K] (l : ℕ) (u : ValuationSubring (HE.Cl K))
    (g : HE.GK K) (hl : l.Prime) (hF : HE.FrobAt g u) (hl0 : ((l : ℕ) : GenusZeroSpecialisation.ClosureResidueField u) ≠ 0) :
    Nat.Coprime l (GenusZeroNumberField.nrm u) := by
  set R := IsLocalRing.ResidueField (HE.below u)
  have hq0 : Nat.card R ≠ 0 := by
    intro h0
    have h := hF.2 0 u.zero_mem
    rw [h0, map_zero, pow_zero, zero_sub, Valuation.map_neg, map_one] at h
    exact lt_irrefl _ h
  have : Finite R := Nat.finite_of_card_ne_zero hq0
  have : Fintype R := Fintype.ofFinite R
  obtain ⟨n, hp, hn⟩ := FiniteField.card R (ringChar R)
  have hpR : ((ringChar R : ℕ) : R) = 0 := ringChar.Nat.cast_ringChar
  have hlu : IsUnit ((l : ℕ) : u) := by
    by_contra hnu
    apply hl0
    rw [← map_natCast (IsLocalRing.residue u) l]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hnu)
  obtain ⟨v, hv⟩ := hlu
  have hvl : (((v⁻¹ : uˣ) : u) : HE.Cl K) * ((l : ℕ) : HE.Cl K) = 1 := by
    have := congrArg (fun x : u => (x : HE.Cl K)) v.inv_mul
    simpa [hv] using this
  have hK0 : ((l : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have hinv : ((l : ℕ) : K)⁻¹ ∈ HE.below u := by
    change algebraMap K (HE.Cl K) ((l : ℕ) : K)⁻¹ ∈ u
    have hC0 : ((l : ℕ) : HE.Cl K) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    rw [map_inv₀, map_natCast, ← eq_inv_of_mul_eq_one_left hvl]
    exact ((v⁻¹ : uˣ) : u).2
  have hlb : IsUnit ((l : ℕ) : HE.below u) := by
    refine IsUnit.of_mul_eq_one ⟨((l : ℕ) : K)⁻¹, hinv⟩ ?_
    apply Subtype.ext
    simp [hK0]
  have hlR : ((l : ℕ) : R) ≠ 0 := by
    rw [← map_natCast (IsLocalRing.residue (HE.below u)) l]
    intro h0
    exact ((IsLocalRing.mem_maximalIdeal _).1 ((IsLocalRing.residue_eq_zero_iff _).1 h0)) hlb
  have hne : l ≠ ringChar R := by
    rintro rfl; exact hlR hpR
  have hc : Nat.Coprime l (ringChar R) := (Nat.coprime_primes hl hp).2 hne
  have hN : GenusZeroNumberField.nrm u = ringChar R ^ (n : ℕ) := by
    show Nat.card R = _
    rw [Nat.card_eq_fintype_card, hn]
  rw [hN]
  exact Nat.Coprime.pow_right _ hc

theorem compatibleRoots_pow_norm {K : Type} [Field K] [NumberField K] (l : ℕ) (u : ValuationSubring (HE.Cl K))
    (g : HE.GK K) (z : ℕ → GenusZeroSpecialisation.ClosureResidueField u) (hl : l.Prime) (hF : HE.FrobAt g u)
    (hl0 : ((l : ℕ) : GenusZeroSpecialisation.ClosureResidueField u) ≠ 0) (hz : twRoots (GenusZeroSpecialisation.ClosureResidueField u) l z) :
    twRoots (GenusZeroSpecialisation.ClosureResidueField u) l (fun m => z m ^ GenusZeroNumberField.nrm u) := by
  have hc := coprime_residueNorm_of_frobAt l u g hl hF hl0
  intro a
  refine ⟨(hz a).1.pow_of_coprime _ ?_, ?_⟩
  · exact (Nat.Coprime.pow_left a hc).symm
  · show (z (a + 1) ^ GenusZeroNumberField.nrm u) ^ l = z a ^ GenusZeroNumberField.nrm u
    rw [← (hz a).2, ← pow_mul, ← pow_mul, mul_comm]

end G
end PadicSections

end
