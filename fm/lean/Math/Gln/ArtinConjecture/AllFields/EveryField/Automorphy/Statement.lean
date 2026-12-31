import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.EigenvarietyDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CountDefs
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def Aut (D : Setting p) (x : D.K.G → Gal.Mat n (PadicAlgCl p)) : Prop :=
  ∀ (ι : PadicAlgCl p ≃+* ℂ) (K : DworkFamily.St.Fld) [NumberField K] (r : DworkFamily.St.Rep p (n + 1)), (∀ a, D.B.ι (ι a) = a) → D.K.K = .ofField p K →
    DworkFamily.St.IsRep K r → (∀ g, x g = r (toAbsoluteGalois p g)) → Pure ι K r → Matched ι K r

variable (Φ : ∀ D : Setting p, D.K.Lev → Sup₁ D)

def AutomorphyCriterion : Prop := ∀ (D : Setting p) (T T'), D.a = 1 → p < D.N → Guards D T T' → ∃ D', Further D T T' D' ∧
  ∃ A : D'.Cls, ∃ᶠ S in RankInduction₂.far A, ∀ (Y) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦], Pins D' Y 𝒦 →
    ∃ (E₀ : PField p) (U : Pins D' Y 𝒦) (z : _), FiniteDimensional ℚ_[p] E₀ ∧ CritAt D' S E₀ (Φ D' S) U z

def Supports : Prop := ∀ (D : Setting p) (A : D.Cls) (w₁ : ℕ), 2 * (p ^ 2 - 1) ∣ w₁ → ∀ᶠ S in RankInduction₂.far A,
  ∃ (E₀ : PField p) (Ψ : _), FiniteDimensional ℚ_[p] E₀ ∧ Closed D S E₀ (Φ D S) ∧ Classical' D S E₀ (Φ D S) w₁ Ψ (Aut D)

variable (p) in
def Input : Prop := ∃ Φ, AutomorphyCriterion (p := p) Φ ∧ Supports Φ

variable (p) in
def AutomorphyBeforeDescent : Prop := ∀ (D : Setting p) (T T' w₁ V r) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦], D.a = 1 → p < D.N → Guards D T T' →
  2 * (p ^ 2 - 1) ∣ w₁ → Reaches D.toConst 𝒦 w₁ V → Fits D 𝒦 V r → ∃ D', Further D T T' D' ∧ Aut D' fun g => r g

variable (p) in
structure Suits (M k k' : DworkFamily.St.Fld) [NumberField M] [NumberField k] [NumberField k'] : Prop where
  normal : Normal ℚ M
  lt : Module.finrank ℚ M < p
  unr : ∀ w ∈ pPlaces p, w.I ≤ (LimitField.ofField p M).toSubgroup
  onto : ∀ u, ∃ g ∈ LimitField.ofField p M, g ∈ LimitField.ofField p k ∧ eps p g = u
  mu : ∀ g, g ∈ LimitField.ofField p k' ↔ g ∈ LimitField.ofField p k ∧ (p : ℤ_[p]) ∣ eps p g - 1

end ArtinAllFields.EF.EveryFieldAutomorphy
