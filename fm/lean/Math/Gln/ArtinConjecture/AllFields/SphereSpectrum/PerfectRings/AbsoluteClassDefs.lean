import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.FayIdentity.KroneckerCocycle
import Gln.ArtinConjecture.AllFields.Chains.Shuffle
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open ArtinSoluble.Z.K (Af Pl)
open Ch.Shuffle (cob₂)
variable {p g : ℕ} {E k J : Type} [Field E] [NumberField E] [Field k] [TopologicalSpace k] [DiscreteTopology k] [Fintype J] [DecidableEq J]
  (P : Set (Pl E)) (χ : Eˣ →* k)

def halves (y : J → Af E) (i : J) : half P := FayIdentity.hl P (y i)

variable (J) in
def absSite : Kron.Site (GL J E) (J → Af E) k where
  allowed _ := True
  dom := {y | halves P y ≠ 0 ∧ ∃ η : AddChar (J → half Pᶜ) k, Continuous η ∧ η (halves Pᶜ y) ≠ 1}
  supp _ := .univ
  sym := Set.range fun γ : GL J E => ((γ * ·), Kron.act P γ, χ γ.det)

variable {P}

def Misses (φ : (J → half P) × (J → half Pᶜ) → k) (S : Set (J → E)) : Prop :=
  ∀ y, φ y ≠ 0 → ∃ η : AddChar (J → half Pᶜ) k, Continuous η ∧ (∀ v ∈ S, ∀ b, η (line (half Pᶜ) v b) = 1) ∧ η y.2 ≠ 1

structure IsTop (D : Kernel p E (half P) (half Pᶜ) k) (F : ((J → half P) × (J → half Pᶜ) → k) → PseudoMeasureFunctions (half P) (half Pᶜ) k J) : Prop where
  add : ∀ φ ψ, IsSch φ → IsSch ψ → F (φ + ψ) = F φ + F ψ
  mem : ∀ φ, IsSch φ → F φ ∈ (D.arr J).R (.range (std E))
  polar : ∃ ρ, IsRes E ρ ∧ ρ 0 = 0 ∧ ∀ φ, IsSch φ → F φ - (fun x => ρ fun l => φ (x, l)) ∈ lower (D.arr J).ArrangementSubalgebra (std E)
  twist : ∀ η c φ, IsSch φ → (∀ i, Misses φ (std E '' {i}ᶜ)) → conj (PseudoMeasure.twist η c) id (F φ) = F fun y => η y.2 * φ y

structure IsPrim (D : Kernel p E (half P) (half Pᶜ) k) (o : Fin g ≃ J)
    (a : List (J → E) → List (GL J E) → ((J → half P) × (J → half Pᶜ) → k) → PseudoMeasure (J → half Pᶜ) k) : Prop where
  nil : ∀ t φ, IsSch φ → a t [] φ = 0
  add : ∀ t s φ ψ, IsSch φ → IsSch ψ → a t s (φ + ψ) = a t s φ + a t s ψ
  mem : ∀ t s φ, IsSch φ → a t s φ ∈ Lam (half Pᶜ) k {v | v ∈ t}
  eqv : ∀ (γ : GL J E) t s φ, IsSch φ → χ γ.det • a (List.map γ.val.mulVec t) (List.map (γ * ·) s)
    (fun y => φ (mat (half P) γ.val.transpose y.1, mat (half Pᶜ) γ⁻¹.val y.2)) = glPs γ (a t s φ)
  low : ∀ (t s : List _) φ, IsSch φ → (∀ l, φ (0, l) = 0) → 0 ∉ t → s ≠ [] → t.length + s.length = g + 1 → Misses φ {v | v ∈ t} → cob₂ (a · · φ) t s = 0
  top : ∃ (F : _) (ε : k), IsTop D F ∧ ε ≠ 0 ∧ ∀ φ, IsSch φ → (∀ l, φ (0, l) = 0) → cob₂ (a · · φ) (.ofFn fun i => std E (o i)) [1] = ε • F φ 0

end ArtinAllFields.SphereSpectrum.PerfectRings
