import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EventuallyFullOrder
open ArtinSoluble ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] (D : Setting p) (n : ℕ)

structure IsTrivialisingSubgroupPair (M₁ M₂ : Subgroup (𝔾 p)) : Prop where
  le₁ : M₁ ≤ D.L.toSubgroup
  le₂ : M₂ ≤ M₁
  normal₁ : ∀ g ∈ D.F, ∀ h ∈ M₁, g * h * g⁻¹ ∈ M₁
  normal₂ : ∀ g ∈ D.F, ∀ h ∈ M₂, g * h * g⁻¹ ∈ M₂
  isOpen : IsOpen (M₂ : Set (𝔾 p))
  mu : ∀ g ∈ M₁, (p : ℤ_[p]) ∣ (eps p g : ℤ_[p]) - 1
  reps : ∀ m : ℕ, m ≤ 2 * (n + 1) ^ 2 → ∀ (κ : Type) [Field κ] [CharP κ p] (χ : 𝔾 p → Matrix (Fin m) (Fin m) κ),
    (∀ g ∈ D.L, ∀ h ∈ D.L, χ (g * h) = χ g * χ h) → IsLocallyConstant (fun g : D.L.toSubgroup => χ g) →
    (∀ g ∈ D.L, ∃ t : ℕ, χ g ^ p ^ t = 1) → (∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ D.L → χ g = 1) → ∀ g ∈ M₁, χ g = 1
  chars : ∀ ψ : 𝔾 p → ZMod p, (∀ g ∈ M₁, ∀ h ∈ M₁, ψ (g * h) = ψ g + ψ h) → IsLocallyConstant (fun g : M₁ => ψ g) →
    (∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ M₁ → ψ g = 0) → ∀ g ∈ M₂, ψ g = 0

def Fills (M₂ : Subgroup (𝔾 p)) (Z : Set (Place p)) : Prop :=
  ∀ g ∈ D.Γ, ∃ w ∈ Z, w.IsMoving ∧ w.D ≤ D.Γ ∧ w.I ≤ M₂ ∧ ∃ φ, w.IsFrobQ φ ∧ g⁻¹ * φ ∈ M₂

variable {n}

structure IsOrdSol {R : Type} [CommRing R] (Z : Set (Place p)) (𝒜 : Subalgebra R (Mat n R)) (𝔪 : Ideal R)
    (𝔠 : Place p → Ideal R) (J Jpol : Submodule R (Mat n R)) (c x : 𝔾 p → Mat n R) {σ : Type} (v : σ → Place p)
    (e : σ → Mat n R) : Prop where
  cont : IsCont R fun g : D.k.toSubgroup => x g
  res : ∀ g ∈ D.k, IsResiduallyTrivial (x g)
  mul : ∀ g ∈ D.k, ∀ h ∈ D.k, Cong J (x (g * h)) (x g * x h)
  pol : ∀ g ∈ D.k, Cong Jpol (x (complexConjugation p * g * complexConjugation p) * (x g).transpose) 1
  unr : ∀ w ∉ Z, ∀ g ∈ w.I, g ∈ D.k → Cong J (x g) 1
  chart : ∀ q : Marked p, q.w ∈ Z → q.IsOver D.k → ∃ e ∈ 𝔠 q.w • (Algebra.adjoin R {x q.φ}).toSubmodule, Cong J (x q.τ) (1 + e)
  mem : ∀ g ∈ D.k, x g * c g⁻¹ ∈ 𝒜
  memΓ : ∀ g ∈ D.Γ, x g ∈ 𝒜
  span : Submodule.span R (x '' D.Γ) ⊔ 𝔪 • 𝒜.toSubmodule = 𝒜.toSubmodule
  frame : ∀ i, ∀ g ∈ (v i).D, g ∈ D.k → Cong J (x g * (1 + e i)) ((1 + e i) * c g)
  frame' : ∀ i, ∀ g ∈ (complexConjugation p • v i).D, g ∈ D.k →
    Cong J (x g * ((1 + e i).transpose)⁻¹) (((1 + e i).transpose)⁻¹ * c g)

structure IsOrdSol2 {R : Type} [CommRing R] (Z : Set (Place p)) (𝒜 : Subalgebra R (Mat n R)) (𝔪 : Ideal R)
    (𝔠 : Place p → Ideal R) (J Jpol : Submodule R (Mat n R)) (c x : 𝔾 p → Mat n R) {σ : Type} (v : σ → Place p)
    (e f : σ → Mat n R) : Prop where
  cont : IsCont R fun g : D.k.toSubgroup => x g
  res : ∀ g ∈ D.k, IsResiduallyTrivial (x g)
  mul : ∀ g ∈ D.k, ∀ h ∈ D.k, Cong J (x (g * h)) (x g * x h)
  pol : ∀ g ∈ D.k, Cong Jpol (x (complexConjugation p * g * complexConjugation p) * (x g).transpose) 1
  unr : ∀ w ∉ Z, ∀ g ∈ w.I, g ∈ D.k → Cong J (x g) 1
  chart : ∀ q : Marked p, q.w ∈ Z → q.IsOver D.k → ∃ e ∈ 𝔠 q.w • (Algebra.adjoin R {x q.φ}).toSubmodule, Cong J (x q.τ) (1 + e)
  mem : ∀ g ∈ D.k, x g * c g⁻¹ ∈ 𝒜
  memΓ : ∀ g ∈ D.Γ, x g ∈ 𝒜
  span : Submodule.span R (x '' D.Γ) ⊔ 𝔪 • 𝒜.toSubmodule = 𝒜.toSubmodule
  frame : ∀ i, ∀ g ∈ (v i).D, g ∈ D.k → Cong J (x g * (1 + e i)) ((1 + e i) * c g)
  frame' : ∀ i, ∀ g ∈ (complexConjugation p • v i).D, g ∈ D.k → Cong J (x g * (1 + f i)) ((1 + f i) * c g)

variable {D}

theorem IsOrdSol.isPar {R : Type} [CommRing R] {Z : Set (Place p)} {𝒜 : Subalgebra R (Mat n R)} {𝔪 : Ideal R}
    {𝔠 : Place p → Ideal R} {J : Submodule R (Mat n R)} {c x : 𝔾 p → Mat n R} {σ : Type} {v : σ → Place p}
    {e : σ → Mat n R} (h : IsOrdSol D Z 𝒜 𝔪 𝔠 J J c x v e) : IsPar D Z 𝔠 J x :=
  ⟨h.cont, h.res, h.mul, h.pol, h.unr, h.chart⟩

end ArtinAllFieldsProofs.EventuallyFullOrder
