import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.LinesAssembly

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

noncomputable def DeckEigenspace {p : ℕ} [Fact p.Prime] {g : ℕ}
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p) (a : ℕ) :
    Submodule (PadicAlgCl p) (Fin g × Bool → PadicAlgCl p) :=
  Module.End.eigenspace (Matrix.toLin' (PadicAlgClMatrix Dt)) (ζ ^ a)

def DeckEigenspaceLevelDimension {p : ℕ} [Fact p.Prime] {g : ℕ} (q m m0 d : ℕ)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p) : Prop :=
  ∀ m', m0 ≤ m' → m' ≤ m →
    ∑ a ∈ (Finset.range (q ^ m)).filter (fun a => q ^ (m - m') ∣ a ∧ ¬ q ^ (m - m' + 1) ∣ a),
      Module.finrank (PadicAlgCl p) (DeckEigenspace Dt ζ a) = d * Nat.totient (q ^ m')

def DeckEigenspaceReduction {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m m0 : ℕ)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p)
    (P : Subgroup (AbsGaloisGroup k)) (d : ℕ) (κ : Fin d → (P →* (PadicAlgCl p)ˣ)) : Prop :=
  ∀ a, a < q ^ m → ¬ q ^ (m - m0 + 1) ∣ a →
    ∃ r : (Fin g × Bool → PadicAlgCl p) →ₗ[PadicAlgCl p] (Fin d → PadicAlgCl p),
      (∀ y, ∃ v ∈ DeckEigenspace Dt ζ a, r v = y) ∧
      ∀ (σ : P) (v : Fin g × Bool → PadicAlgCl p), v ∈ DeckEigenspace Dt ζ a →
        r (PadicAlgClMatrix (ρ σ) *ᵥ v) = fun i => ((κ i σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ a * r v i

def DeckEigenspaceLines : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m m0 : ℕ)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p)
    (P : Subgroup (AbsGaloisGroup k)) (d : ℕ) (κ : Fin d → (P →* (PadicAlgCl p)ˣ)),
    q.Prime → 1 ≤ m0 → m0 ≤ m → Dt ^ (q ^ m) = 1 → (∀ γ, Dt * ρ γ = ρ γ * Dt) →
    IsPrimitiveRoot ζ (q ^ m) → DeckEigenspaceLevelDimension q m m0 d Dt ζ → DeckEigenspaceReduction ρ q m m0 Dt ζ P d κ →
    ∃ w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p),
      (∀ (j : ZMod (q ^ m)) (i : Fin d), W_high q m m0 j →
        PadicAlgClMatrix Dt *ᵥ w j i = ζ ^ j.val • w j i) ∧
      (∀ (j : ZMod (q ^ m)) (i : Fin d), W_high q m m0 j → ∀ σ : P,
        PadicAlgClMatrix (ρ σ) *ᵥ w j i = ((κ i σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ j.val • w j i) ∧
      LinearIndependent (PadicAlgCl p)
        (fun x : {j : ZMod (q ^ m) // W_high q m m0 j} × Fin d => w x.1.1 x.2) ∧
      LinearIndependent (PadicAlgCl p)
        (fun x : {j : ZMod (q ^ m) // IsUnit j} × Fin d => w x.1.1 x.2) ∧
      (∀ j : ZMod (q ^ m), W_high q m m0 j → ∀ v, PadicAlgClMatrix Dt *ᵥ v = ζ ^ j.val • v →
        v ∈ Submodule.span (PadicAlgCl p) (Set.range (w j)))

end Y
end PadicSections
