import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Types
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.StatementOrdinary
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.TaylorCoefficients
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs

noncomputable section
namespace ArtinSoluble.C
open Z
variable {p : ℕ} [Fact p.Prime] {B : Base p}

def decAt (B : Base p) (g : 𝔾 p) (s : PadicHodge.Γ p) : 𝔾 p := g⁻¹ * B.dec 1 s * g

namespace Typ
variable (t : Typ B) (K : LimitField p) (T : Set (Place p))

def Off : Type := {σ : 𝔾 p ⧸ K.toSubgroup // toAbsoluteGalois p σ.out ∉ t.Φ ∧ B.inducedPlace (toAbsoluteGalois p σ.out) ∈ t.conn}

instance : Fintype (t.Off K) := @Fintype.ofFinite _ Subtype.finite

structure IsEtale {ι : Type} (w : ι → Place p) : Prop where
  mem : ∀ i, w i ∈ T \ above p t.conn
  bij : ∀ v ∈ T \ above p t.conn, ∃! i, v ∈ (w i).prime K

structure Pres {r : ℕ} (w : Fin (r + 1) → Place p) where
  (α β : Type)
  [finα : Fintype α] [finβ : Fintype β] [decα : DecidableEq α]
  rows : α ⊕ Fin r ≃ β ⊕ t.Off K
  γ : α → K.toSubgroup
  c : β → α → ℤ_[p]
  x : β → ∀ i, ↥((w i).D ⊓ K.toSubgroup)
  gen : ∀ (n : ℕ) (f : K.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n))), UnrOut T f → (∀ a, f (γ a) = 1) →
    (∀ i, TrivOn f.toMonoidHom (w i).D) → f = 1
  rel : ∀ (n : ℕ) (b : α → ZMod (p ^ n)) (l : ∀ i, ↥((w i).D ⊓ K.toSubgroup) →ₜ* Multiplicative (ZMod (p ^ n))),
    (∃ f : K.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n)), UnrOut T f ∧ (∀ a, (f (γ a)).toAdd = b a) ∧
      ∀ i g, l i g = f ⟨g.1, g.2.2⟩) ↔ ∀ j, ∑ a, (c j a).toZModPow n * b a + ∑ i, (l i (x j i)).toAdd = 0
  sen : t.Off K → α → PadicAlgCl p
  wt : ∀ (σ : t.Off K) (l : Dir p (Cl K.toSubgroup T)),
    P.wtHom (fun s => (l (toCl _ T (Lines.inK _ (decAt B σ.1.out s)))).toAdd • (1 : PadicAlgCl p)) 1 =
      ∑ a, (l (toCl _ T (γ a))).toAdd • sen σ a

attribute [instance] Pres.finα Pres.finβ Pres.decα
variable {t K T}

def Pres.det {r : ℕ} {w : Fin (r + 1) → Place p} (P : t.Pres K T w) (l : Dir p (Cl K.toSubgroup T)) : PadicAlgCl p :=
  ((Matrix.fromBlocks (.of fun j a => P.c j a • 1)
    (.of fun j (i : Fin r) => (l (toCl _ T ⟨(P.x j i.succ).1, (P.x j i.succ).2.2⟩)).toAdd • 1)
    (.of P.sen) 0).submatrix P.rows id).det

end Typ
end ArtinSoluble.C
