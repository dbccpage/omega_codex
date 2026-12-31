import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.MonogenicChoice

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem exists_index_avoiding_nonconstant {K : Type} [Field K] (X : Src K) (hFr : Free X) (jj : Fin X.J) :
    ∃ ist : Idx X.J X.t, ((∃ i, ist = Sum.inr i) ∨ ∃ j', j' ≠ jj ∧ ist = Sum.inl (j', 0)) ∧
      X.h ist ∉ Set.range (algebraMap X.k K) := by
  rcases hFr with ⟨i, hi⟩ | ⟨j, j', hjj, h1, h2⟩
  · exact ⟨Sum.inr i, Or.inl ⟨i, rfl⟩, hi⟩
  · by_cases h : jj = j
    · subst h
      exact ⟨Sum.inl (j', 0), Or.inr ⟨j', fun e => hjj e.symm, rfl⟩, h2⟩
    · exact ⟨Sum.inl (j, 0), Or.inr ⟨j, fun e => h e.symm, rfl⟩, h1⟩

theorem exists_index_nonconstant {K : Type} [Field K] (X : Src K) (hFr : Free X) :
    ∃ ist : Idx X.J X.t, X.h ist ∉ Set.range (algebraMap X.k K) := by
  rcases hFr with ⟨i, hi⟩ | ⟨j, j', -, h1, -⟩
  · exact ⟨_, hi⟩
  · exact ⟨_, h1⟩

theorem existsRationalPlaceEnlargement_of_parts (hSR : PowOfSeparatingElement) (hRA : ResidueAlgebraicOverConstants)
    (hFZ : FiniteZerosAndPoles) (hAb : FiniteValuationsAbove) (hMD : ModelConstantExtension) (hGal : ExistsGaloisClosureRationalPlaces) :
    ExistsRationalPlaceEnlargement := by
  classical
  intro p hp K' _ K2 X hfd hX hFr
  have : Finite X.k := hX.1
  have : CharP X.k p := hX.2.1
  have hk : B.IsFunField X.k K2 := hX.2.2.1
  have hS : X.S.Finite := hX.2.2.2.2.2.1
  have hS' : ∀ v ∈ X.S, v ≠ ⊤ := fun v hv => (hX.2.2.2.2.2.2.2.1 hv).1
  let ι := {ist : Idx X.J X.t // X.h ist ∉ Set.range (algebraMap X.k K2)}
  have hSRi := fun i : ι => hSR p hp X.k K2 ‹_› ‹_› hk (X.h i.1) i.2
  choose b ys hys1 hys2 hys3 using hSRi
  obtain ⟨ist0, hist0⟩ := exists_index_nonconstant X hFr
  obtain ⟨n, hn, T, hT, hT', h0, hj⟩ := exists_finite_places_constantExtension hRA hFZ hAb hMD hGal p hp K' K2 X.k hk X.S hS
    hS' ys (fun i => ⟨hys2 i, hys3 i⟩) ⟨ist0, hist0⟩
  refine ⟨constantExtensionInClosure K2 p n, le_constantExtension K2 p n, finiteDimensional_constantExtension K2 p n hp hn, T, hT, hT',
    ?_, ?_⟩
  · intro k3 _ _ hf hF
    obtain ⟨F0, th0, h1, h2⟩ := h0 k3 hf hF
    exact ⟨_, F0, th0, h1, h2⟩
  intro jj
  obtain ⟨ist, hist, hnc⟩ := exists_index_avoiding_nonconstant X hFr jj
  refine ⟨ist, hist, b ⟨ist, hnc⟩, constantExtensionInclusion₂ K2 p n (ys ⟨ist, hnc⟩), ?_, hj ⟨ist, hnc⟩⟩
  have := congrArg (fun z : K2 => (z : Cl K')) (hys1 ⟨ist, hnc⟩)
  simpa using this

end KummerReductionSourceData
end G
end PadicSections
