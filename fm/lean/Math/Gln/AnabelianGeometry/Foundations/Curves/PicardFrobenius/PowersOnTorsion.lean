import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.PowersOnFiniteSets
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ContinuityOnTorsion
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.Iterates
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.Periodicity
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ModelStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.FromFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.PicardDivisible

noncomputable section

namespace PadicSections
namespace G

open HE

theorem powerAgreesWithFrobeniusOnTorsion_holds : PowerAgreesWithFrobeniusOnTorsion := by
  intro p hp ka K _ _ _ _ _ hF L hL hK hT r hr hrp σ hσ q s hq hsc hso hs
  letI := SubfieldInclusionAlgebra hL
  obtain ⟨hkb, hLf⟩ := constantsClosedAndFunctionField_of_functionField functionFieldOverClosureConstants_holds p hp ka K hF L hL hK hT
  have : IsAlgClosed (ClosureConstantField (K := K) p) := hkb
  have : CharP (Cl K) p := charP_closure_of_charP_base (K := K) p ka
  have hKb : CharP (ClosureConstantField (K := K) p) p :=
    ((ClosureConstantField (K := K) p).subtype.charP_iff_charP p).2 inferInstance
  obtain ⟨M, hM1, hMS⟩ := pow_agrees_with_frobenius_pow_on_finsets autPeriodicOverBase_holds p hp ka K hF L hL hK hT σ s hσ hs q hq hsc
  refine ⟨M, hM1, fun c => ?_⟩
  have hrc0 : ((r ^ c : ℕ) : ClosureConstantField (K := K) p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ClosureConstantField (K := K) p) p]
    intro hd
    exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr.out).mp (hp.dvd_of_dvd_pow hd)).symm
  have hN1 : 1 ≤ r ^ c := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hr.out.ne_zero)
  have hfin : Finite (B.Pic0Tors (ClosureConstantField (K := K) p) L (r ^ c)) :=
    PadicSections.K.ClTorC_fin _ _ (Or.inr (closureConstantField_isAlgebraicOverFiniteField hp)) hLf _ hN1 hrc0
  obtain ⟨S, hSf, hSact⟩ := picardTorsionActionContinuous_holds _ _ hLf (r ^ c) hN1 hfin
  have hμ : {z : L | z ^ (r ^ c) = 1}.Finite := by
    classical
    apply (Polynomial.nthRoots (r ^ c) (1 : L)).toFinset.finite_toSet.subset
    intro z hz
    have hz' : z ^ (r ^ c) = 1 := hz
    simp [Polynomial.mem_nthRoots (by omega : 0 < r ^ c), hz']
  obtain ⟨n, hn⟩ := hMS (S ∪ {z : L | z ^ (r ^ c) = 1}) (hSf.union hμ)
  refine ⟨n, fun D hD => ?_, fun z hz => ?_⟩
  · exact (picardActionIterate_holds _ _ σ M D).trans (hSact _ _ (fun x hx => hn x (Or.inl hx)) D hD)
  · rw [← constantPreservingAut_pow_apply]
    exact hn z (Or.inr hz)

end G
end PadicSections

end
