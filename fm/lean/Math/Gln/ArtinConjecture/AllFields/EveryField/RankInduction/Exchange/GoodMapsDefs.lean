import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.HypothesisDefs
namespace ArtinAllFields.EF.RankInduction₂.Ex
open IsLocalRing ArtinAllFields.CyclicPatchedModules
variable {B : Type} [CommRing B] [IsLocalRing B] {P P' : CyclicPatchedModules.Cx B}

structure Indep {ι : Type} [Fintype ι] (J : Ideal B) (x : ι → B) : Prop where
  mem : ∀ i, x i ∈ maximalIdeal B
  indep : ∀ a : ι → B, ∑ i, a i * x i ∈ J ⊔ maximalIdeal B ^ 2 → ∀ i, a i ∈ maximalIdeal B

def Apart (I J : Ideal B) (c : ℕ) : Prop := ∃ x : Fin c → B, (∀ i, x i ∈ I) ∧ Indep J x

def Good (j : ℤ) (c : ℕ) (g : Mat P P') : Prop :=
  ∃ i, i + c = j ∧ ∃ y ∈ cyc P (maximalIdeal B) i, g i j y ∉ boundary₂ P' (maximalIdeal B) j

structure IsKos (j : ℤ) {f : ℕ} (a : Fin (f + 1) → B) (M : Finset (Fin (f + 1)) → Mat P P') : Prop where
  mem : ∀ i, a i ∈ maximalIdeal B
  rel : ∀ (J : Finset _) (i j : ℤ), i + J.card + 1 = j → CyclicPatchedModules.comm J.card (M J) i j = ∑ k ∈ Jᶜ, (kosSign J k * a k) • M (insert k J) i j
  top : M .univ = 0
  res : ∃ y, M ∅ j j y ∉ boundary₂ P' (maximalIdeal B) j

end ArtinAllFields.EF.RankInduction₂.Ex
