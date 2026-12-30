import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Defs

namespace ArtinSoluble.R
variable {A G : Type} [CommRing A] [Group G] [TopologicalSpace G]

structure Pair (F : Frame G) (𝔫 : Ideal A) where
  X : Cplx A G F.ι
  Y : Bool → Cplx A G F.ι
  loc : ∀ t, X.Hom (Y t)
  goodX : X.Good F 𝔫
  goodY : ∀ t, (Y t).Good F 𝔫
  truthX : GlobalTruth F (X.tensor (A ⧸ 𝔫)) (A ⧸ 𝔫)
  truthY : ∀ t, LocalTruth F t ((loc t).tensor (A ⧸ 𝔫)) truthX

abbrev Complexes.toPair {F : Frame G} {𝔫 : Ideal A} (C : Complexes F 𝔫) : Pair F 𝔫 := { C with }

end ArtinSoluble.R
