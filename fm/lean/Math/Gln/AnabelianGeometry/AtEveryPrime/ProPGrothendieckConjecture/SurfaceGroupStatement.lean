import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupStatement


noncomputable section

namespace ProPGrothendieck

def ForallProSigmaSurfaceQuotientsAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (_ : Set ℕ) (K Ω Q : Type) [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [Group Q]
    [TopologicalSpace Q] (g : ℕ), (Fin g → Q) → (Fin g → Q) → (Ge L →* Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (g : ℕ) (a b : Fin g → Q) (h : Ge L →* Q),
    2 ≤ p → p ∈ P → Cv L C → SfS P a b → Continuous h → Function.Surjective h → NuS L C P ≤ h.ker → (h.ker.map (Ge L).subtype).Normal →
    T p P K Ω Q L g a b h

end ProPGrothendieck
