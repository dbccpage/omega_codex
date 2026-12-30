import Gln.ArtinConjecture.AllFields.PatchedComplexes.SuccessiveStalks.GoodPoints
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.Crossings.CrossingPoint
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.SpecialPointSaturation.Saturation
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.Main
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

theorem At.smooth_good (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) (s : σ.Seed) (h : σ.eis.Good 𝔤) (le : s.𝔢 ≤ 𝔤) : a.Smooth s := SuccessiveStalks.smooth_good H a s h le

variable {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {Y : σ.Λ}

theorem At.sat (a : At Pa σ 𝔤 c) (sp : σ.IsReflectionTransition v i ρ) (off : σ.Off (j + 1) (𝔤.comap σ.π)) (coll : σ.coll v i ≤ 𝔤.comap σ.π) {e : ℕ → Bool}
    (he : e (j + 1) ↔ v.1.place ∉ E.P) : ∃ (𝒮 : Set (S.Fam (j + 2))) (b : _), S.IsSupport 𝒮 ∧ S.Ignores 𝒮 v ∧
      IsUnit ((σ.δ.map a.f).pull (head S (j + 2) _) b) ∧ ∀ I, S.IsFamily I → ¬ (I ∈ S.ends e (j + 2) ↔ I ∈ 𝒮) → b ∈ S.famIdeal O I :=
  ArtinAllFieldsProofs.SpecialPointSaturation.at_sat a sp off coll he

theorem exists_at_crossing (H : IsReal Pa Th) (hc : ∀ g, S.art (c g) = g) (sp : σ.IsReflectionTransition v i ρ) (deep : v.1.place.IsDeep F.G)
    (cr : σ.Crossing v i 𝔤 Y) : Nonempty (At Pa σ 𝔤 c) :=
  S1.X.exists_at_crossing H hc sp deep cr

theorem At.smooth_crossing (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) (av : ∀ g, S.proj v (c g) = 1) (s : σ.Seed) (sp : σ.IsReflectionTransition v i ρ)
    (deep : v.1.place.IsDeep F.G) (cr : σ.Crossing v i 𝔤 Y) (le : s.𝔢 ≤ 𝔤) :
    a.Smooth s ∧ ∀ b, σ.eis.dL b ∉ 𝔤 →
      IsCoord (Ideal.Quotient.mk (a.X (j + 2)) ∘ a.f ∘ ![(p : σ.B), σ.u j.succ b, ρ (σ.u j.succ b)]) ∧
      a.X (j + 2) ⊔ (Ideal.span {σ.u j.succ b, ρ (σ.u j.succ b)}).map a.f = a.X (j + 2) ⊔ (σ.I ⊔ σ.coll v i).map a.f :=
  (SmoothCrossing.crossing H a av s sp deep cr le).imp_left And.left

theorem At.crossing_more (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) (av : ∀ g, S.proj v (c g) = 1) (s : σ.Seed) (sp : σ.IsReflectionTransition v i ρ)
    (deep : v.1.place.IsDeep F.G) (cr : σ.Crossing v i 𝔤 Y) (le : s.𝔢 ≤ 𝔤) :
    (j ≠ Fin.last n → (a.X (n + 2) ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (σ.δ.map a.f)).IsPrime) ∧
      ∀ y, σ.π y = Y → (σ.coll v i).map a.f ≤ a.X (n + 2) ⊔ a.𝔧 ⊔ Ideal.span {a.f y} := (SmoothCrossing.crossing H a av s sp deep cr le).1.2

end ArtinAllFields.CyclicPatchedModules
