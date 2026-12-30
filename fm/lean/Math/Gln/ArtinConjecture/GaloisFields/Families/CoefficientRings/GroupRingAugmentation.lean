import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.FiniteLevelAndLimit
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.UniversalProperty
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.DivisibilityByNorm
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.GroupRingCompleteness
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GroupRingAugmentation₂
open ArtinGalois.Fam
variable {B : Base} (D : Datum B) (c : Coef B) (n : ℕ)

theorem collapse (G : Type) [CommGroup G] [TopologicalSpace G] (A : Type) [CommRing A]
    (y : ArtinSoluble.Iwasawa.Level A (⊤ : OpenSubgroup G)) :
    MonoidAlgebra.liftNCRingHom (RingHom.id A) (1 : (G ⧸ (⊤ : OpenSubgroup G).toSubgroup) →* A)
      (fun _ _ => Commute.one_right _) y =
    ArtinSoluble.Iwasawa.evalLevel (RingHom.id A) (1 : G →* Aˣ) ⊤ (fun _ _ => rfl) y := by
  induction y using ArtinSoluble.Iwasawa.Level.induction with
  | single g b => rw [ArtinSoluble.Iwasawa.evalLevel_single]; simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

def rho : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) →+* c.O :=
  ((ArtinSoluble.Iwasawa.aug c.O (WeightGroup D)).toRingHom).comp
    (MonoidAlgebra.liftNCRingHom (RingHom.id _) (1 : DiamondGroupModPow D n →* WeightIwasawaAlgebra D c) fun _ _ => Commute.one_right _)

set_option maxHeartbeats 800000 in
theorem residueMap_eq_rho (y : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) : levelAlgebraAugmentation D c n y = rho D c n y :=
  (collapse (WeightGroup D) c.O _).trans (ArtinSoluble.Iwasawa.aug_eq ⊤ _).symm

theorem rho_single (d : DiamondGroupModPow D n) (a : WeightIwasawaAlgebra D c) :
    rho D c n (MonoidAlgebra.single d a) = ArtinSoluble.Iwasawa.aug c.O (WeightGroup D) a := by
  simp [rho]

theorem rho_algebraMap (a : WeightIwasawaAlgebra D c) :
    rho D c n (algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) a) = ArtinSoluble.Iwasawa.aug c.O (WeightGroup D) a :=
  rho_single D c n 1 a

set_option maxHeartbeats 800000 in
theorem open_iff (𝔞 : Ideal (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n))) :
    IsOpenLevelIdeal (D := D) (c := c) n 𝔞 ↔ (∃ k, (B.p : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) ^ k ∈ 𝔞) ∧
      ∃ k, RingHom.ker (rho D c n) ^ k ≤ 𝔞 := by
  have e : levelAlgebraAugmentation D c n = rho D c n := RingHom.ext (residueMap_eq_rho D c n)
  rw [← e]; rfl

end ArtinGaloisProofs.GroupRingAugmentation₂

namespace ArtinGalois.Fam
open ArtinGaloisProofs.GroupRingAugmentation₂

set_option maxHeartbeats 800000 in
theorem iwasawaCompleteForOpenIdeals_holds : IwasawaCompleteForOpenIdeals := by
  intro B D c n x hx
  have : NeZero (B.p ^ n) := ⟨pow_ne_zero _ B.fp.out.ne_zero⟩
  exact core (S := WeightIwasawaAlgebra D c) (Δ := DiamondGroupModPow D n) (p := B.p) (n := n) B.fp.out
    (fun d => Multiplicative.toAdd.injective (funext fun i => by simp))
    (ArtinSoluble.Iwasawa.pIdeal B.p c.O (WeightGroup D)) ArtinSoluble.Iwasawa.natCast_mem_pIdeal (rho D c n) (algebraMap c.O (WeightIwasawaAlgebra D c))
    (fun d => by rw [MonoidAlgebra.of_apply, rho_single, map_one])
    (fun s hs => by
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 ((ArtinSoluble.Iwasawa.mem_adicIdeal (p := B.p) _ s).1 hs)
      exact ⟨b, by rw [rho_algebraMap, hb]⟩)
    (fun a => by rw [rho_algebraMap, AlgHom.commutes]; rfl)
    (fun s => by rw [rho_algebraMap, ArtinSoluble.Iwasawa.mem_adicIdeal (p := B.p), map_sub, AlgHom.commutes]; simp)
    (IsOpenLevelIdeal (D := D) (c := c) n) (open_iff D c n) x hx

end ArtinGalois.Fam
