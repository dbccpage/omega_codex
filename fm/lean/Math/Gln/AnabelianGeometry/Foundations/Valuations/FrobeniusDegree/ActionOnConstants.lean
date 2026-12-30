import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.PairsEqualDegree
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FrobeniusPowersCongruence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.Constants

noncomputable section

namespace PadicSections
namespace G

open HE

theorem constantsPower_deg {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [CharP (Cl E) p] (g : GK E)
    (n : ℕ) (hg : ∀ c ∈ kSet (K := E) p, g c = c ^ (p ^ n)) : CDegIs p g (ProfiniteInteger.ofNat n) := by
  intro k c hc hck
  rw [hg c hc]
  show c ^ (p ^ n) = c ^ (p ^ ((n : ZMod (k : ℕ)).val))
  rw [ZMod.val_natCast]
  exact FrobeniusPowersModEq.of_modEq (Nat.mod_mod n k).symm c hck

theorem partnerRaisesConstants_holds : PartnerRaisesConstants := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htk e1 MD hC hN1 hN2 hCo hN4 hK3
    m' b hm ph y hy s n hF c hc
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  have hdeg := constantsPower_deg ph n (fun c hc => ConstantsValuationRigidity.fr_const hF hc)
  have hy' := GeneratorPairDegreeEq.gen D e1 t _ _ hy (ProfiniteInteger.ofNat n) hdeg
  obtain ⟨k, hk, hck⟩ := hc
  have := hy' ⟨k, hk⟩ c ⟨k, hk, hck⟩ hck
  rw [this]
  show c ^ (p ^ ((n : ZMod k).val)) = c ^ (p ^ n)
  rw [ZMod.val_natCast]
  exact FrobeniusPowersModEq.of_modEq (Nat.mod_mod n k) c hck

end G
end PadicSections

end
