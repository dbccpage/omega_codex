import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.Defs
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGalois.TateSenFontaineInputs
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {U : Type} [AddCommGroup U] [Module (Qp p) U]
abbrev H1 (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) : Type := Z1 H ρ ⧸ (B1 H ρ).comap (Z1 H ρ).subtype
def galoisInvariantsSpan₂ (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) : Submodule (Qp p) U :=
  Submodule.span (Qp p) {u | ∀ g ∈ H, ρ g u = u}
def tateDualRep (ρ : Γ p → Module.End (Qp p) U) : Γ p → Module.End (Qp p) (Module.Dual (Qp p) U) :=
  twist (fun g => (ρ g⁻¹).dualMap) epsL
def cup (ρ : Γ p → Module.End (Qp p) U) (c : Γ p → U) (c' : Γ p → Module.Dual (Qp p) U) (g h : Γ p) : Qp p :=
  tateDualRep ρ g (c' h) (c g)
def IsContinuousTwoCoboundary₂ (H : Subgroup (Γ p)) (z : Γ p → Γ p → Qp p) : Prop :=
  ∃ w : Γ p → Qp p, ContinuousOn w H ∧ ∀ g ∈ H, ∀ h ∈ H, z g h = (epsL g : Qp p) * w h - w (g * h) + w g
end

def TateEulerCharacteristicDuality : Prop :=
  ∀ (f : ℕ) (H : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρ : Γ p → Module.End (Qp p) U), IsExt f H → IsRep H ρ →
    Module.finrank (Qp p) (H1 H ρ) = H.index * Module.finrank (Qp p) U + Module.finrank (Qp p) (galoisInvariantsSpan₂ H ρ) +
      Module.finrank (Qp p) (galoisInvariantsSpan₂ H (tateDualRep ρ)) ∧
    (∀ c ∈ Z1 H ρ, (∀ c' ∈ Z1 H (tateDualRep ρ), IsContinuousTwoCoboundary₂ H (cup ρ c c')) → c ∈ B1 H ρ) ∧
    (∀ c' ∈ Z1 H (tateDualRep ρ), (∀ c ∈ Z1 H ρ, IsContinuousTwoCoboundary₂ H (cup ρ c c')) → c' ∈ B1 H (tateDualRep ρ))

def TateWeightUnique : Prop :=
  ∀ (H : Subgroup (Γ p)) (l : Γ p → Qp p), IsOpen (H : Set (Γ p)) → IsHom H l → ∀ s : Γ p, ∃! a, HasWt l s a

def TateSenCharacters : Prop :=
  ∀ (H : Subgroup (Γ p)) (η : Γ p → (Qp p)ˣ) (s : Γ p), IsOpen (H : Set (Γ p)) → IsChar H η →
    ((∃ x : ℂ_[p], x ≠ 0 ∧ ∀ g ∈ H, ((s⁻¹ (η g : Qp p) : Qp p) : ℂ_[p]) * σC g x = x) ↔ wt η s = 0) ∧
    (wt η s ≠ 0 → ∀ c : Γ p → ℂ_[p], ContinuousOn c H →
      (∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + ((s⁻¹ (η a : Qp p) : Qp p) : ℂ_[p]) * σC a (c b)) →
        ∃ x : ℂ_[p], ∀ g ∈ H, c g = ((s⁻¹ (η g : Qp p) : Qp p) : ℂ_[p]) * σC g x - x)

def FundamentalExactSequenceAlgebraic : Prop :=
  (∀ x ∈ BcrisFrobeniusInvariants p, x ∈ Bplus p → ∃ (a : ℤ_[p]) (k : ℕ), (p : BdR p) ^ k * x = algebraMap ℤ_[p] (BdR p) a) ∧
    ∀ x : BdR p, ∃ b ∈ BcrisFrobeniusInvariants p, b - x ∈ Bplus p

def FontaineRegularityCharacters : Prop :=
  ∀ (H : Subgroup (Γ p)) (η : Γ p → (Qp p)ˣ), IsOpen (H : Set (Γ p)) → IsChar H η →
    HasBePeriod H (ofChar η) → IsCrys H (ofChar η)
end
end ArtinGalois.TateSenFontaineInputs
