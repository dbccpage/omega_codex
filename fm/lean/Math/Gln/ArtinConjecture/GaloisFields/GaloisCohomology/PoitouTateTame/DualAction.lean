import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.TamePoitouTateDuality
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.RelaxedConditions
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.LocalConditions
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GlobalDuality.ClassicalLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinSoluble ArtinSoluble.PoitouTate₃
namespace ArtinGaloisProofs.TamePoitouTateOrthogonality

open Classical in
def ext1 {X : Type} [AddCommGroup X] (U : Subgroup GQ) (a : GQ → X →+ X) : GQ → X →+ X :=
  fun g => if g ∈ U then a g else AddMonoidHom.id X

def twistedDualAction (p : ℕ) [Fact p.Prime] (m : ℕ) {X : Type} [AddCommGroup X] (U : Subgroup GQ) (a : GQ → X →+ X) (g : GQ) :
    (X →+ ZMod (p ^ m)) →+ (X →+ ZMod (p ^ m)) :=
  AddMonoidHom.mk' (fun y => (AddMonoidHom.mulLeft (ArtinGalois.Newton.epm p m g)).comp (y.comp (ext1 U a g⁻¹)))
    fun y z => by ext x; simp [mul_add]

def pair (p m : ℕ) (X : Type) [AddCommGroup X] : X →+ (X →+ ZMod (p ^ m)) →+ ZMod (p ^ m) := AddMonoidHom.eval

theorem cyclotomicModPow_eq_toZModPow (p : ℕ) [Fact p.Prime] (m : ℕ) (g : GQ) :
    ArtinGalois.Newton.epm p m g = PadicInt.toZModPow m (ratCyclotomicCharacter p g : ℤ_[p]) := rfl

theorem cyclotomicModPow_mul (p : ℕ) [Fact p.Prime] (m : ℕ) (g h : GQ) :
    ArtinGalois.Newton.epm p m (g * h) = ArtinGalois.Newton.epm p m g * ArtinGalois.Newton.epm p m h := by
  rw [cyclotomicModPow_eq_toZModPow, cyclotomicModPow_eq_toZModPow, cyclotomicModPow_eq_toZModPow, map_mul, Units.val_mul, map_mul]

theorem cyclotomicMod_eq_one (p : ℕ) [Fact p.Prime] (m : ℕ) : ArtinGalois.Newton.epm p m 1 = 1 := by
  rw [cyclotomicModPow_eq_toZModPow, map_one, Units.val_one, map_one]

theorem ext1_of_mem {X : Type} [AddCommGroup X] {U : Subgroup GQ} {a : GQ → X →+ X} {g : GQ} (hg : g ∈ U) :
    ext1 U a g = a g := by simp [ext1, hg]

def chosenPlace {p m : ℕ} {F : Fld} {ι : Type} {Q : ArtinGalois.Newton.FrobeniusTameData ι} (hQ : Q.Ok p m F) (i : ι) : QPlace := ⟨Q.P i, (hQ.max i).1⟩

section LocalDualAction
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {F : Fld} {X : Type} [AddCommGroup X] {a : GQ → X →+ X}
  {ι : Type} {Q : ArtinGalois.Newton.FrobeniusTameData ι}

def TameLocalCocycles (hQ : Q.Ok p m F) (i : ι) (E : AddSubgroup X) : AddSubgroup (GQ → X) where
  carrier := {w | ArtinSoluble.PoitouTate₃.Z1 (ext1 (Gal F) a) ((chosenPlace hQ i).D ⊓ Gal F) w ∧ w (Q.τ i) ∈ E}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, by simpa using E.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨.zero, by simp⟩
  neg_mem' := fun ha => ⟨ha.1.neg, by simpa using E.neg_mem ha.2⟩

end LocalDualAction

end ArtinGaloisProofs.TamePoitouTateOrthogonality
