import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.InitialPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.GoodPoints
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.GenericPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.Hecke
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Reflection
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

theorem Patched.IsGoodPt.at_seed (H : Pa.Imports) {k : ℕ} {z : List (S.LevelClassGroup → S.𝔸 O k)} {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [FFinite p R]    {y : (ℕ → S.𝔸 O (n + 2)) →+* R} (h : Pa.IsGoodPt z (fun _ => true) (.id _) y) {w} (hw : Pa.IsMoveWord z (fun _ => true) (.id _) y w)
    (nil : S.Nil (base y)) : OperatorCalculus.ideal y (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) = Pa.toEnds.T (fun _ => true) (base y) ∧
      ∀ v ∉ S, ∀ i, OperatorCalculus.Val y (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2))
        (OperatorCalculus.seq fun _ => (Pa.ch (.id (S.Tor (n + 2)))).hecke _ (F.prime v) i) ((Pa.toEnds.hecke (base y) (F.prime v)).coeff i) := by
  exact ArtinAllFieldsProofs.ColonsAlongFlatMaps.at_seed H h hw nil

namespace At
variable (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) (s : σ.Seed)
include H

theorem isGoodPt_seed (e : ℕ → Bool) : Pa.IsGoodPt a.z e (.id _) (s.φ.comp a.y) := by
  exact ArtinAllFieldsProofs.ColonsAlongFlatMaps.isGoodPt_seed H a s e

variable {a s} (sm : a.Smooth s)
include sm

theorem mem_iff (m : ℕ) (b : σ.B) : s.φ b ∈ s.𝔪 ^ m ↔ a.f b ∈ a.X (n + 2) ⊔ a.𝔧 ^ m := by
  exact ArtinAllFieldsProofs.ColonsAlongFlatMaps.mem_iff H a s sm m b

variable {w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))} (hw : Pa.IsMoveWord a.z (fun _ => true) (.id _) a.pt w)
  (hw' : Pa.IsMoveWord a.z (fun _ => true) (.id _) (s.φ.comp a.y) w) {𝔞 : Ideal a.R} {val : _ → a.R}
  (df : OperatorCalculus.Defines a.pt (maximalIdeal a.R) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) 𝔞 val)
include hw hw' df

theorem continues_hecke {v : Place p} (hv : v ∉ S) (i : ℕ) : a.Continues s ((Th.hecke (σ.δ.map s.φ) (F.prime v)).coeff i)
    (val (OperatorCalculus.seq fun _ => (Pa.ch (.id (S.Tor (n + 2)))).hecke _ (F.prime v) i)) := by
  exact ArtinAllFieldsProofs.ColonsAlongFlatMaps.continues_hecke H a s sm hw hw' df hv i

end At
end ArtinAllFields.CyclicPatchedModules
