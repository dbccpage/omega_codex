import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing
open Filter Topology
noncomputable section
namespace ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {α R G Λ C A : Type} [CommRing R] [CommGroup G] [TopologicalSpace G] [CommRing Λ]
  [IsLocalRing Λ] [NormedField C] [NormedCommRing A] [NormedAlgebra C A]

class Bdry.Regular (I : Ideal R) (T : R) : Prop where
  out : ∀ k a, T * a ∈ I ^ k → a ∈ I ^ k

structure Bdry.Conv (I : Ideal R) (T : R) (c : ℕ) (e : R → A) (t : C) : Prop where
  hom : ∃ f : R →+* A, e = f
  e_T : e T = algebraMap C A t
  ne_zero : t ≠ 0
  norm_lt : ‖t‖ < 1
  small : ∃ M ρ : ℝ, 0 ≤ ρ ∧ ρ < ‖t‖ ^ c ∧ ∀ k, ∀ a ∈ I ^ k, ‖e a‖ ≤ M * ρ ^ k

def Bdry.Tends {I : Ideal R} {T : R} (c : ℕ) (x : α → Bdry I T) (l : Filter α) (y : Bdry I T) : Prop :=
  ∀ j : ℕ, ∀ᶠ i in l, Over c 0 (inv I T ^ j * (x i - y))

abbrev Edge.Conv (E : Edge p G) (ι : Λ →+* A) (c : ℕ) (χ : Chars G C) : Prop :=
  Bdry.Conv (E.I Λ) (E.T Λ) c (fun a => ev ι a χ) (E.t χ)

variable (C) in
def Edge.valAlg (E : Edge p G) (ι : Λ →+* A) : Subalgebra C (Chars G C → A) :=
  Algebra.adjoin C {f | ∃ (x : E.𝔸 Λ) (χ₀ : Chars G C), x.IsOver ∧ f = fun χ => E.val ι x (χ₀ * χ)}

def Chars.linForm [NormedAlgebra ℚ_[p] C] (c : G →₀ C) (μ : G →ₜ* Multiplicative ℚ_[p]) : C :=
  c.sum fun g a => a * algebraMap ℚ_[p] C (μ g).toAdd

end ArtinSoluble.L
