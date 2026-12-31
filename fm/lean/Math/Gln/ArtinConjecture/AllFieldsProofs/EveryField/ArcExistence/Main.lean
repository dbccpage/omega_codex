import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.CompleteField
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.BoundedArc
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.Extension
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.Disc
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
open ArtinAllFields.Pat (OO)
open ArtinAllFields.EF.LocalAtP (PlainUniversalRingEmpty plainDataHom uP)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {D : Setting p} {A : D.Cls} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔫 : Sh.Num D.K}


theorem exists_arc [Big D W] (𝔅 : LocalAtP.Bases (OO W) A) (a : ℕ) : ∀ᶠ S in RankInduction₂.high A, ∀ (𝔣 : RankInduction₂.Frame W _ S) (z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S)), z.IsGen →
    ∃ C : CompleteFieldOverPadicComplex p, ∀ d ≠ (0 : z.R), ∃ ι : 𝕆 z.R →+* C⟦X⟧, restrictToBase ι d ≠ 0 ∧ (∀ c, restrictToBase ι (MC.const W _ c) = .C (algebraMap ℂ_[p] C (Ints.e c))) ∧
      z.SpecialisesPrimeAbove (centreOf 𝔅 a S) (ctr ι) ∧ ∀ u : D.B.PrimesAboveP D.K.K, D.B.place u.emb ∈ D.V → IsArc (baseCoefficientHom (z.j u)) ι ∧
        (∀ dual i g, restrictToBase ι (An.chars 𝔣 z.g u dual i g) = .C (restrictToBase (ctr ι) (An.chars 𝔣 z.g u dual i g))) ∧ IsDisc u D.h ((z.rep !An.inP u).map (restrictToBase ι)) := by
  obtain ⟨C, e, he, hp, hc⟩ := exists_field (p := p) (W := W)
  filter_upwards [exists_bounded_arc (𝔫 := 𝔫) 𝔅 a] with S hS 𝔣 z hz
  refine ⟨C, fun d hd => ?_⟩
  obtain ⟨ι₀, h1, h2, hcst, ⟨𝔯, h𝔯, h𝔯c, h𝔯k⟩, h0, ht, hfin, hbd, hspan, hu⟩ := hS 𝔣 z hz C e he hp hc d hd
  obtain ⟨ι, hι, harc⟩ := extend z C e he hp ι₀ h2 hcst hfin hbd
  have key : ∀ x, restrictToBase (ctr ι) x = ctr ι₀ x := fun x => by rw [← hι]; rfl
  refine ⟨ι, by rw [hι]; exact h1, fun c => by rw [hι]; exact hcst c, ⟨𝔯, h𝔯, h𝔯c, fun x hx => ?_⟩, fun u hu' => ⟨harc u, fun dual i g => ?_, ?_⟩⟩
  · have := h𝔯k hx
    rw [RingHom.mem_ker] at this ⊢
    rw [key]; exact this
  · rw [key, hι]; exact (hu u hu').1 dual i g
  · rw [hι]; exact isDisc z hz C ι₀ u hu' h0 ht hspan (hu u hu').2.1 (hu u hu').2.2.1 (hu u hu').2.2.2


end ArtinAllFieldsProofs.ArcExistence
