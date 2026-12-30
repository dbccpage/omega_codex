import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationIsomorphism.OfExistenceInjectivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.ConstantSubfield
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.PicardDivisible

noncomputable section

namespace PadicSections
namespace G
namespace HR

theorem closureConstants_kF {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p] :
    kF (K := K) p = ConstantSubfieldAlgClosed.kSub (F := K) p := by
  unfold kF
  have : HE.kSet (K := K) p = (ConstantSubfieldAlgClosed.kSub (F := K) p : Set (HE.Cl K)) := rfl
  rw [this, Subfield.closure_eq]

theorem reductionSectionInjective_of_reduces (hE : EveryDeckElementReduces) : ReductionSectionInjective := by
  intro p l n ka K _ _ _ _ _ E _ _ _ _ _ _ π c S PL D aU t i0 al RR pi O pt hC W r h5 g hgc hg
  have hy := hC.1
  have hL := hC.2.2.2.1
  have hN := hC.2.2.2.2.2.2
  obtain ⟨hp, hl, hpl, h3, -, -, -, -, -, -, hDen, -⟩ := hy
  obtain ⟨ht, hcW, hc, hker, hkeep, hin⟩ := h5
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hlne : ((l : ℕ) : HE.Cl K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (HE.Cl K) p]
    intro hd
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 hd)
  have hsurj : Function.Surjective g := by
    intro σ
    obtain ⟨τ, hτ⟩ := hE p l n ka K E π c S PL D aU t i0 al RR pi O pt hC W r
      ⟨ht, hcW, hc, hker, hkeep, hin⟩ σ
    exact ⟨τ, (isDeckReduction_left_unique hkeep hin hτ (hg τ)).symm⟩
  obtain ⟨u, hu, -⟩ := hDen.2.2 ⊤ isOpen_univ inferInstance 1 ∅ Set.finite_empty
  obtain ⟨d, -, hNu, -, alu, -⟩ := hL.1 u hu
  have hkF : kF (K := K) p = ConstantSubfieldAlgClosed.kSub (F := K) p := closureConstants_kF p
  have : IsAlgClosed (kF (K := K) p) := by rw [hkF]; infer_instance
  have hci : PadicSections.V.IsAlgebraicOverFiniteField (kF (K := K) p) := closureConstantField_isAlgebraicOverFiniteField (E := K) hp
  have hlne' : ((l : ℕ) : kF (K := K) p) ≠ 0 := by
    intro h0; apply hlne
    have := congrArg (fun x : kF (K := K) p => (x : HE.Cl K)) h0
    simpa using this
  exact (of_P4 kummerCharactersOfPuncturedLine_holds l n hl h3 (HE.Cl K) (kF (K := K) p) hlne hlne' hci
    (aBar O pt t) (aU u) hN hNu (MarkedLineGaloisGroup l (aStar n t)) ⟨alu.trans al.symm⟩ g hgc hsurj).1

end HR
end G
end PadicSections
