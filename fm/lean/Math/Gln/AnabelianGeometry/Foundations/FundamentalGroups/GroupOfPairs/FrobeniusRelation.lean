import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.FrobeniusOfTower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.CuspsAndInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConjugateStabilizers

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace HR

open B

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}

theorem towerPair_frobenius_relation (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) (hm : ∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x))
    (hF : ∀ g, FixesLineCoordinate l a (s g)) (hc : ∀ g (x : HE.Cl K), s g (cM l a x) = cM l a (g x)) {p : ℕ}
    {a' : Fin n → Option (kF (K := K) p)} (al' : MarkedLineGaloisGroup l a' ≃ₜ* MarkedLineGaloisGroup l a) (ph : MarkedLineTower l a' ≃+* MarkedLineTower l a') (g : HE.GK K)
    (hcomp : ∀ σ σ' : MarkedLineGaloisGroup l a', twIsConj ph σ σ' → ∀ x, (al' σ') (s g x) = s g ((al' σ) x)) :
    ∀ σ σ' : MarkedLineGaloisGroup l a', twIsConj ph σ σ' →
      (((al'.trans (deckEquivTowerPairKer l a)) σ' : (towerPairProj l a).ker) : TowerAutPairGroup l a) =
        towerPairSection s hm hF hc g * ((al'.trans (deckEquivTowerPairKer l a)) σ : TowerAutPairGroup l a) *
          (towerPairSection s hm hF hc g)⁻¹ := by
  intro σ σ' h
  apply Subtype.ext
  refine Prod.ext ?_ (RingEquiv.ext fun z => ?_)
  · show (1 : HE.GK K) = g * 1 * g⁻¹
    rw [mul_one, mul_inv_cancel]
  · show (al' σ') z = s g ((al' σ) ((s g).symm z))
    have := hcomp σ σ' h ((s g).symm z)
    rwa [RingEquiv.apply_symm_apply] at this

theorem one_le_of_degIs {p d : ℕ} (u : ValuationSubring (HE.Cl K)) (hd : HE.DegIs p u d) : 1 ≤ d := by
  by_contra h
  have h0 : d = 0 := by omega
  rw [HE.DegIs, h0, pow_zero] at hd
  obtain ⟨hs, -⟩ := Nat.card_eq_one_iff_unique.mp hd
  exact zero_ne_one (Subsingleton.elim (0 : IsLocalRing.ResidueField (HE.below u)) 1)

end HR
end G
end PadicSections
