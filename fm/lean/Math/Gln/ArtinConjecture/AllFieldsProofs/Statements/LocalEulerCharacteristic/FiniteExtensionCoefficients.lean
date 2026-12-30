import Gln.ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.FiniteAndLimit
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Descent.BaireFieldOfDefinition
set_option autoImplicit false

open ArtinSoluble.P PadicHodge

namespace ArtinGalois.TateEulerLimit
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Coeff
variable {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {V : Type} [AddCommGroup V] [Module F V]

def IsRepF (H : Subgroup (Γ p)) (ρ : Γ p → Module.End F V) : Prop :=
  ρ 1 = 1 ∧ (∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) ∧
    ∀ (φ : Module.Dual F V) (u : V), ContinuousOn (fun g => φ (ρ g u)) H

def Z1F (H : Subgroup (Γ p)) (ρ : Γ p → Module.End F V) : Submodule F (Γ p → V) where
  carrier := {c | (∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + ρ a (c b)) ∧
    ∀ φ : Module.Dual F V, ContinuousOn (fun g => φ (c g)) H}
  zero_mem' := ⟨by simp, fun φ => continuousOn_const (c := φ 0)⟩
  add_mem' h k := ⟨fun a ha b hb => by simp only [Pi.add_apply, h.1 a ha b hb, k.1 a ha b hb, map_add]; abel,
    fun φ => ((h.2 φ).add (k.2 φ)).congr fun g _ => by simp⟩
  smul_mem' r c h := ⟨fun a ha b hb => by simp [h.1 a ha b hb],
    fun φ => ((continuousOn_const (c := r)).mul (h.2 φ)).congr fun g _ => by simp⟩

def B1F (H : Subgroup (Γ p)) (ρ : Γ p → Module.End F V) : Submodule F (Γ p → V) where
  carrier := {c | ∃ u, ∀ g ∈ H, c g = ρ g u - u}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨u, h⟩ ⟨v, k⟩ => ⟨u + v, fun g hg => by simp only [Pi.add_apply, h g hg, k g hg, map_add]; abel⟩
  smul_mem' r _ := fun ⟨u, h⟩ => ⟨r • u, fun g hg => by simp [h g hg, smul_sub]⟩

abbrev H1F (H : Subgroup (Γ p)) (ρ : Γ p → Module.End F V) : Type :=
  Z1F H ρ ⧸ (B1F H ρ).comap (Z1F H ρ).subtype

def galoisInvariantsSpan (H : Subgroup (Γ p)) (ρ : Γ p → Module.End F V) : Submodule F V :=
  Submodule.span F {u | ∀ g ∈ H, ρ g u = u}

def twistedDualRepOverField (e : Γ p → F) (ρ : Γ p → Module.End F V) : Γ p → Module.End F (Module.Dual F V) :=
  fun g => e g • (ρ g⁻¹).dualMap
end Coeff

def cyclotomicCharInExtension (E : IntermediateField ℚ_[p] (Qp p)) (g : Γ p) : E :=
  algebraMap ℚ_[p] E (((cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])

def EulerE (E : IntermediateField ℚ_[p] (Qp p)) (H : Subgroup (Γ p)) (V : Type) [AddCommGroup V] [Module E V]
    (ρ : Γ p → Module.End E V) : Prop :=
  FiniteDimensional E (H1F H ρ) ∧ Module.finrank E (H1F H ρ) = H.index * Module.finrank E V + Module.finrank E (galoisInvariantsSpan H ρ) +
    Module.finrank E (galoisInvariantsSpan H (twistedDualRepOverField (cyclotomicCharInExtension E) ρ))

def IntBasis {E : IntermediateField ℚ_[p] (Qp p)} {V : Type} [AddCommGroup V] [Module E V] {m : ℕ}
    (H : Subgroup (Γ p)) (w : Fin m → V) (ρ : Γ p → Module.End E V) : Prop :=
  Function.Bijective (fun a : Fin m → ℚ_[p] => ∑ i, algebraMap ℚ_[p] E (a i) • w i) ∧
    ∀ g ∈ H, ∀ j, ∃ a : Fin m → ℤ_[p], ρ g (w j) = ∑ i, algebraMap ℚ_[p] E (a i : ℚ_[p]) • w i

variable (p)

def StableLatticeExists₃ : Prop :=
  ∀ (E : IntermediateField ℚ_[p] (Qp p)) (H : Subgroup (Γ p)) (V : Type) [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (ρ : Γ p → Module.End E V), FiniteDimensional ℚ_[p] E → IsOpen (H : Set (Γ p)) →
    IsRepF H ρ → ∃ (m : ℕ) (w : Fin m → V), IntBasis H w ρ

def LimLatE : Prop :=
  ArtinGalois.TateEulerCharacteristic.FinEuler p → ∀ (E : IntermediateField ℚ_[p] (Qp p)) (H : Subgroup (Γ p)) (V : Type) [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] (ρ : Γ p → Module.End E V) (m : ℕ) (w : Fin m → V),
    FiniteDimensional ℚ_[p] E → IsOpen (H : Set (Γ p)) → IsRepF H ρ → IntBasis H w ρ → EulerE E H V ρ

def DescRep : Prop :=
  ∀ (H : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U] (ρ : Γ p → Module.End (Qp p) U)
    (d : ℕ) (bs : Module.Basis (Fin d) (Qp p) U), IsOpen (H : Set (Γ p)) → IsRep H ρ →
    ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ArtinGalois.IwasawaControlTateDuality.RatRep H E bs ρ

def EulerCharacteristicBaseChange : Prop :=
  (∀ (E : IntermediateField ℚ_[p] (Qp p)) (H : Subgroup (Γ p)) (V : Type) [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (ρ : Γ p → Module.End E V), FiniteDimensional ℚ_[p] E → IsOpen (H : Set (Γ p)) →
    IsRepF H ρ → EulerE E H V ρ) →
  ∀ (H : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρ : Γ p → Module.End (Qp p) U) (d : ℕ) (bs : Module.Basis (Fin d) (Qp p) U)
    (E : IntermediateField ℚ_[p] (Qp p)), FiniteDimensional ℚ_[p] E → IsOpen (H : Set (Γ p)) → IsRep H ρ →
    ArtinGalois.IwasawaControlTateDuality.RatRep H E bs ρ →
    Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.H1 H ρ) = H.index * Module.finrank (Qp p) U +
      Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H ρ) + Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ))

structure IsBC {E : IntermediateField ℚ_[p] (Qp p)} {H : Subgroup (Γ p)} {V U : Type} [AddCommGroup V] [Module E V]
    [AddCommGroup U] [Module (Qp p) U] (ρE : Γ p → Module.End E V) (ρ : Γ p → Module.End (Qp p) U) (ι : V →+ U) :
    Prop where
  smul : ∀ (c : E) (v : V), ι (c • v) = (c : Qp p) • ι v
  basis : ∃ (n : ℕ) (b : Module.Basis (Fin n) E V), LinearIndependent (Qp p) (ι ∘ b) ∧
    Submodule.span (Qp p) (Set.range (ι ∘ b)) = ⊤
  comm : ∀ g ∈ H, ∀ v, ρ g (ι v) = ι (ρE g v)

def InvariantsBaseChangeDimension : Prop :=
  ∀ (E : IntermediateField ℚ_[p] (Qp p)) (H : Subgroup (Γ p)) (V U : Type) [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρE : Γ p → Module.End E V) (ρ : Γ p → Module.End (Qp p) U) (ι : V →+ U), FiniteDimensional ℚ_[p] E →
    IsOpen (H : Set (Γ p)) → IsRepF H ρE → IsRep H ρ → IsBC p (E := E) (H := H) ρE ρ ι →
    Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H ρ) = Module.finrank E (galoisInvariantsSpan H ρE) ∧
      Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ)) = Module.finrank E (galoisInvariantsSpan H (twistedDualRepOverField (cyclotomicCharInExtension E) ρE))

def BaseChangeContinuousH1 : Prop :=
  ∀ (E : IntermediateField ℚ_[p] (Qp p)) (H : Subgroup (Γ p)) (V U : Type) [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρE : Γ p → Module.End E V) (ρ : Γ p → Module.End (Qp p) U) (ι : V →+ U), FiniteDimensional ℚ_[p] E →
    IsOpen (H : Set (Γ p)) → IsRepF H ρE → IsRep H ρ → IsBC p (E := E) (H := H) ρE ρ ι →
    FiniteDimensional E (H1F H ρE) → Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.H1 H ρ) = Module.finrank E (H1F H ρE)

end
end ArtinGalois.TateEulerLimit

namespace ArtinGalois.TateEulerLimit
def StableLatticeAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], StableLatticeExists₃ q
def LatticeLimitEulerAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], LimLatE q
def DescRepC : Prop := ∀ (q : ℕ) [Fact q.Prime], DescRep q
def BaseChangeEulerAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], EulerCharacteristicBaseChange q
def BCInvC : Prop := ∀ (q : ℕ) [Fact q.Prime], InvariantsBaseChangeDimension q
def BaseChangeH1AllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], BaseChangeContinuousH1 q
end ArtinGalois.TateEulerLimit
