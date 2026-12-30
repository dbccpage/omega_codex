import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.RamifiedExtension
import Gln.Reciprocity.RegularWeight.Families.WeightChange.DiscDensity
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CompanionTwistCharpoly
open PadicHodge
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem twist_crys {H : Subgroup (Γ p)} {V : LRep p n} (k : ℤ) (h : Crys H V) : Crys H (twL k V) :=
  ((PadicHodge.local_admissibility_laws p).twist n H V (twL k V) k (fun g _ => tateTwist_val k V g)).1 h

theorem twist_ht {H : Subgroup (Γ p)} {V : LRep p n} (k : ℤ) {γ : Γ p} {m : Fin n → ℤ}
    (h : HasHT H V γ (Finset.univ.val.map m)) : HasHT H (twL k V) γ (Finset.univ.val.map fun i => m i - k) := by
  have := hasHT_of_epsL_zpow_twist (PadicHodge.local_admissibility_laws p) k (fun g _ => tateTwist_val k V g) h
  rwa [Multiset.map_map] at this

theorem pow_inv_zpow (f : ℕ) (k : ℤ) : (((p : Qp p) ^ f)⁻¹) ^ k = (p : Qp p) ^ (-((f : ℤ) * k)) := by
  rw [inv_zpow, ← zpow_neg, ← zpow_natCast (p : Qp p) f, ← zpow_mul, mul_neg]

theorem frobeniusMatrix_cyclotomicTwist {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {V : LRep p n} (k : ℤ) {f : ℕ}
    {A : Matrix (Fin n) (Fin n) (Qp p)} (h : EichlerShimuraIwahori.HasFrobeniusMatrix H V f A) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H (twL k V) f ((p : Qp p) ^ (-((f : ℤ) * k)) • A) := by
  obtain ⟨hF, hv⟩ := PeriodModule.LimitUntwisting.cyc_pow (PhiModuleTheory.T.deRhamBasis_laws p) (PeriodModule.cycFAll p) ⊥ hH f k
  rw [← pow_inv_zpow f k]
  exact (EichlerShimuraIwahori.laws_holds p).tw n H V (twL k V) _ f A _ (fun g _ => by rw [hv g, tateTwist_val]) h hF

end ArtinAllFieldsProofs.CompanionTwistCharpoly
