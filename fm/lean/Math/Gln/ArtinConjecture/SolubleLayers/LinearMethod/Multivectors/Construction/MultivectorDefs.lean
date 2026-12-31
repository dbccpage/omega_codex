import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Chars
open Blk (H twist IsSec Off Frame)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G : Type} [CommGroup G] [TopologicalSpace G]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]

section One
variable (K : PField p) [FiniteDimensional ℚ_[p] K]

def half : ℕ := Module.finrank ℚ_[p] K / 2

def enum (t : Bool) (j : Fin (half K)) : Emb p K := (cmType K t).toList.getD j K.val

variable {K}

def High (k : ℕ) (χ : Chars Kˣ C) : Prop := ∀ σ : Emb p K, ∃ w : ℕ, k < w ∧ wt χ σ = w

def Good (δ : Fin N → Kˣ →ₜ* Aˣ) : Prop :=
  (∀ i, Off (δ i)) ∧ ∀ k : Fin N → ℕ, k ≠ 0 → (∀ i, k i ≤ 2 ^ (N * half K)) → Blk.AvoidsH2Collisions (∏ i, δ i ^ k i)

end One

variable (C) in
abbrev up : Chars G ℂ_[p] →* Chars G C := Chars.map (algebraMap ℂ_[p] C) (norm_algebraMap' C)

def NearHol (E : Edge p G) (f : Chars G C → A) : Prop :=
  ∃ c, ∀ U, Affinoid U → ∀ ε > 0, ∃ (b : G →₀ A) (k : ℕ), ∀ χ ∈ U ∩ E.nearSet C c, ‖f χ - (E.t χ ^ k)⁻¹ • poly b χ‖ ≤ ε

def NearBdd (E : Edge p G) (f : Chars G C → A) : Prop := NearHol E f ∧ ∃ M, ∀ᶠ χ in E.near C, ‖f χ‖ ≤ M

variable {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)]

variable (K N A) in
abbrev Blocks : Type := ∀ v, Fin N → (K v)ˣ →ₜ* Aˣ

variable (K N) in
abbrev Slot : Type := Σ v, Fin N × Fin (half (K v))

abbrev Position (δ : Blocks N A K) : Type := ∀ a : Slot N K, H (δ a.1 a.2.1)

abbrev Multi (δ : Blocks N A K) : Type := MultilinearMap A (fun a : Slot N K => H (δ a.1 a.2.1)) A

def Alt {δ : Blocks N A K} (z : Multi δ) : Prop := ∀ (x : Position δ) v i j j', j ≠ j' → x ⟨v, i, j⟩ = x ⟨v, i, j'⟩ → z x = 0

def ePos (Fr : ∀ v, Frame (K v)) (t : Bool) (δ : Blocks N A K) : Position δ := fun a => (Fr a.1).exp _ (enum _ t a.2.2)

def hPos {Fr : ∀ v, Frame (K v)} (Bd : ∀ v, Blk.Bd (Fr v)) (t : Bool) (δ : Blocks N A K) : Position δ :=
  fun a => (Bd a.1).h _ (enum _ t a.2.2)

variable (β : Blocks N A K) (loc : ∀ v, (K v)ˣ →ₜ* G)

abbrev blk (χ : Chars G C) : Blocks N A K := fun v i => twist (β v i) (loc v) χ

variable (z : Chars G C → ∀ δ : Blocks N A K, Multi δ)

structure IsAnalytic : Prop where
  alt : ∀ χ δ, Alt (z χ δ)
  chart : ∀ U : ∀ v, Set (Chars (K v)ˣ C), (∀ v, Affinoid (U v)) → ∀ δ : ∀ v, Chars (K v)ˣ C, (∀ v, δ v ∈ U v) →
    (∀ v i, Off (twist (β v i) (.id _) (δ v))) → ∃ g : ∀ v, Chars (K v)ˣ C → C,
      (∀ v, Approx (U v) (g v) ∧ g v (δ v) ≠ 0 ∧ ∀ ψ ∈ U v, g v ψ ≠ 0 → ∀ i, Off (twist (β v i) (.id _) ψ)) ∧
      ∀ s : ∀ (a : Slot N K) (ψ : Chars (K a.1)ˣ C), H (twist (β a.1 a.2.1) (.id _) ψ), (∀ a, IsSec (monomials (K a.1)ˣ C) (U a.1) (s a)) →
        ∃ (f : Chars G C → A) (M : ℝ), (∀ X, Affinoid X → (∀ χ ∈ X, ∀ v, χ.comp (loc v) ∈ U v) → Approx X f) ∧
          ∀ χ : Chars G C, (∀ v, χ.comp (loc v) ∈ U v) → ‖f χ‖ ≤ M ∧
            f χ = (∏ v, g v (χ.comp (loc v))) • z χ (blk β loc χ) fun a => s a (χ.comp (loc a.1))

def HasFar (Fr : ∀ v, Frame (K v)) (k : ℕ) : Prop :=
  ∀ v t, ∃ c : ℕ → Chars (K v)ˣ C → Aˣ, ∀ (G' : Type) [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] (π : G →ₜ* G')
    (E : Edge p G'), (∀ w ≠ v, π.comp (loc w) = 1) → Blk.IsLocal E (π.comp (loc v)) →
    ∀ χ₀ : Chars G C, (∀ w ≠ v, Good (blk β loc χ₀ w)) → ∀ x₀ : Position (blk β loc χ₀), ∃ f : Chars G' C → A, NearBdd E f ∧
      E.Far fun n δ => ∀ (ζ : Roots p C) χ, χ = χ₀ * (E.θ ζ n * δ).comp π → High k (χ.comp (loc v)) →
        ∀ x : Position (blk β loc χ), (∀ a, a.1 ≠ v → HEq (x a) (x₀ a)) → (∀ a, a.1 = v → x a = ePos Fr t _ a) →
          z χ _ x = c n (χ.comp (loc v)) * f (E.θ ζ n * δ)

end ArtinSoluble.L.Multivectors
