import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.FullSupport.Finiteness
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Finiteness
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.EmptySupport.FlagTransitivity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem finite_homology_neat_empty_support {R : Type} [CommRing R] [IsNoetherianRing R] {S : Set (Pl K)} (lev : IsLev p S) {J : Subgroup (GA K N)}
    (h : IsCompactOpenSubgroupAt S J) (neat : IsNeatAtPlaces X S J) (W : Rep.{0} R J) [Module.Finite R W] (i : ℤ) :
    Module.Finite R ((functionChainComplex X S (typedJ S J W) ∅).homology i) := by
  have hB : HasFiniteRelativeHomology X S (typedJ S J W) (unionP (L₀ N)) fun _ => False := by
    refine hasFiniteRelativeHomology_union_mayerVietoris (X := X) (S := S) (π := typedJ S J W) (fun T => T.Nonempty ∧ ∀ d ∈ T, 1 ≤ d ∧ d + 1 ≤ N)
      (fun T T' a b => ⟨a.1.mono Finset.subset_union_left, fun d hd => (Finset.mem_union.1 hd).elim (a.2 d) (b.2 d)⟩)
      (fun T hT => finiteHomology_sharedFlagType X S (typedJ S J W) (fun d hd => by have := hT.2 d hd; omega) fun j =>
        finite_parab X lev h neat W (isChain_standardFlagOfType T) (let ⟨d, hd⟩ := hT.1; ⟨_, d, hd, rfl⟩) (proper_standardFlagOfType hT.2) j)
      (L₀ N) fun T m => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 m
    rw [List.mem_range] at hd
    refine ⟨Finset.singleton_nonempty _, fun e he => ?_⟩
    rw [Finset.mem_singleton] at he
    omega
  exact finite_empty_of X S (typedJ S J W) i (finite_homology_neat_full_support X lev h neat W i) (hB (valid_share X S _) (i + 1))

end ArtinAllFieldsProofs.NeatLevelResolution
