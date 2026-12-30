import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.ReducedTowers
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FiniteResidueField

noncomputable section

namespace PadicSections
namespace G

open Polynomial

namespace NumberFieldFrobeniusAtPlace

theorem below_ne {K : Type} [Field K] (s : ValuationSubring (HE.Cl K)) (hs : s ≠ ⊤) :
    HE.below s ≠ ⊤ := by
  intro htop
  apply hs
  rw [eq_top_iff]
  intro a _
  have hK : ∀ k : K, algebraMap K (HE.Cl K) k ∈ s := by
    intro k
    have : k ∈ HE.below s := by rw [htop]; trivial
    exact this
  let ψ : K →+* s := (algebraMap K (HE.Cl K)).codRestrict s hK
  have hcomp : (algebraMap s (HE.Cl K)).comp ψ = algebraMap K (HE.Cl K) := by ext; rfl
  obtain ⟨f, hfm, hf⟩ := Algebra.IsIntegral.isIntegral (R := K) a
  have hI : IsIntegral s a := ⟨f.map ψ, hfm.map ψ, by rw [eval₂_map, hcomp]; exact hf⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := s) (K := HE.Cl K)).1 hI
  rw [← hy]; exact y.2

end NumberFieldFrobeniusAtPlace

theorem frobeniusAtResidueChar_holds : FrobeniusAtResidueChar := by
  intro K _ _ p u hu hp hch
  haveI := ValuationSubringLocalisation.fin_res (HE.below u) (NumberFieldFrobeniusAtPlace.below_ne u hu)
  haveI : Fact p.Prime := ⟨hp⟩
  have hpu : (p : GenusZeroSpecialisation.ClosureResidueField u) = 0 := CharP.cast_eq_zero _ p
  rw [← map_natCast (IsLocalRing.residue u), IsLocalRing.residue_eq_zero_iff] at hpu
  haveI : CharP (IsLocalRing.ResidueField (HE.below u)) p :=
    (CharP.charP_iff_prime_eq_zero hp).2 (by
      rw [← map_natCast (IsLocalRing.residue (HE.below u)), IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hU
      apply (IsLocalRing.mem_maximalIdeal _).mp hpu
      obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hU
      refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap K (HE.Cl K) (w : K), w.2⟩, Subtype.ext ?_⟩
      have := congrArg (fun x : HE.below u => algebraMap K (HE.Cl K) (x : K)) hw
      simpa using this)
  letI : Fintype (IsLocalRing.ResidueField (HE.below u)) := Fintype.ofFinite _
  obtain ⟨d, -, hd⟩ := FiniteField.card (IsLocalRing.ResidueField (HE.below u)) p
  obtain ⟨g, hstab, hfr⟩ := exists_frobenius_algClosure_pow_card u 1
  refine ⟨g, d, d.pos, hstab, fun a ha => ?_⟩
  have h := hfr a ha
  rwa [pow_one, Nat.card_eq_fintype_card, hd] at h

end G
end PadicSections
