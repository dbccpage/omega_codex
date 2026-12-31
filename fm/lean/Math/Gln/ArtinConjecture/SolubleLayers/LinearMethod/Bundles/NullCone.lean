import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.AlternatingShuffle
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Charts Matrix

variable {ι ρ B K : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Field K] [IsAlgClosed K] [CharZero K]

theorem IsGauss.hol {β : ρ → B} {z : Finset ι → _ → K} (g : IsGauss β z) {ℋ : Subring K} (hz : ∀ J a, z J a ∈ ℋ) {P δ : K} (hP : P ∈ ℋ)
    (hδ : δ⁻¹ ∈ ℋ) {A} (h : Cuts β z (P * δ) A) : ∃ w, HolUpTo ℋ P (Fintype.card ρ) A w :=
  AlternatingShuffle.hol g hz hP hδ h

end ArtinSoluble.L.LagrangianBundles
