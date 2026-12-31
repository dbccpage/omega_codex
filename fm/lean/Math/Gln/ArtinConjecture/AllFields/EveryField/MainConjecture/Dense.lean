import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Main
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Marking
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Point
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeFiniteness
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open LocalAtP
variable {p n : ℕ} [Fact p.Prime] {O R : Type} [CommRing O] [IsScal p O] [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] {D : Setting p} {A : D.Cls}
  {X : Set (WildPrime D.K)} {𝔭 : Ideal (PlainUniversalRing O D Empty n)}

theorem isFamily (h : IsPBase 0 A 𝔭 X) (w : HasWitness 𝔭) (sum : HasSum A 𝔭) : ∀ᶠ S in far A, ∀ (R : Type) [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] P
    (Z : Rep p n R), IsZForm S (parallelLocus 0 𝔭 {} S) P Z →
    (∀ c, P.dat.co c ∈ {r : R | ∀ (Λ : Type) [CommRing Λ] [IsCNL Λ] (f : Λ →+* R), IsLocalHom f → (∀ v i, P.η v i ∈ f.range) →
      (∀ (v : WildPrime D.K) (g : Gal.Dec v.1) i, g.1.1 ∈ v.1.place.I → P.δ v g i ∈ f.range) → f.IsIntegralElem r}) → IsFamily S Z := by
  filter_upwards [thin_dense h w, ParallelDensity.Hyp.far h, ParallelDensity.exists_sum (X := X) sum, far_L1 (A := A)] with S thin hyp sum l1 R _ _ _ P Z z int
  replace hyp := hyp R P Z z
  obtain ⟨M⟩ := ParallelDensity.nonempty_mark hyp.level
  obtain ⟨Y, dict, fr, sp⟩ := hyp.exists_isMarkingDictionary_frames_spans M
  obtain ⟨𝔵, _, sum⟩ := sum R P Z M Y hyp dict
  exact ⟨z.isRep, hyp.ring.2.2.2.2.1, thin R P Z z, hyp.dense l1 dict fr sp (hyp.integral dict int) sum⟩

end ArtinAllFields.EF.MC
