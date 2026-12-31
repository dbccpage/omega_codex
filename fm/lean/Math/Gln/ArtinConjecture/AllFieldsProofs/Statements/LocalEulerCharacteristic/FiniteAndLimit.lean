import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.FibreDescent
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Defs
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGalois.TateEulerCharacteristic
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def cyclotomicCharPadicInt₄ : Γ p →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (Qp p) p).comp (MulSemiringAction.toRingAut (Γ p) (Qp p))

def FinEuler : Prop :=
  ∀ ⦃M M' A : Type⦄ [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] {ρ : Γ p → M →+ M}
    {ρ' : Γ p → M' →+ M'} {B : M →+ M' →+ A} {H : Subgroup (Γ p)}, IsOpen (H : Set (Γ p)) →
    ArtinSoluble.PoitouTate₃.IsDual (cyclotomicCharPadicInt₄ p) H ρ ρ' B →
    ArtinSoluble.PoitouTate₃.numClasses ρ H {h | ArtinSoluble.PoitouTate₃.Z1 ρ H h} =
      Nat.card (ArtinSoluble.PoitouTate₃.H0 ρ H) * Nat.card (ArtinSoluble.PoitouTate₃.H0 ρ' H) * Nat.card M ^ H.index

def LimEuler : Prop := FinEuler p → @ArtinGalois.IwasawaControlTateDuality.TateEuler p _

end
end ArtinGalois.TateEulerCharacteristic

namespace ArtinGalois.TateEulerCharacteristic
def FinEulerC : Prop := ∀ (q : ℕ) [Fact q.Prime], FinEuler q
def LimEulerC : Prop := ∀ (q : ℕ) [Fact q.Prime], LimEuler q
def TateEulerOfLimitEuler : Prop := LimEulerC → ArtinGalois.PadicHodgeTateDualityStatements.TateEulerC
end ArtinGalois.TateEulerCharacteristic
