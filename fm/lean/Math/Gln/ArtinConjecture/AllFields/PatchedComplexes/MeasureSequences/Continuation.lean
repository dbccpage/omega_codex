import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Continuation
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.AllOperators
namespace ArtinAllFields.CyclicPatchedModules.MeasureSequences
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n N : ℕ} {O C : Type} [CommRing O] [IsCoef p O] [CommRing C]
  {Pa : Patched E O} {Th : Theory E O}
variable {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H} (H : IsReal Pa Th) {a : At Pa σ 𝔤 c} {s : σ.Seed} (sm : a.Smooth s)
  {w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))} (hw : Pa.IsMoveWord a.z (fun _ => true) (.id _) a.pt w)
  (hw' : Pa.IsMoveWord a.z (fun _ => true) (.id _) (s.φ.comp a.y) w) {val : _ → a.R}
  (df : OperatorCalculus.Defines a.pt (maximalIdeal a.R) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) (a.T (fun _ => true) (n + 2)) val)
include H sm hw hw' df

theorem exists_coeff (m : ℕ) : ∃ (d : _) (y : _) (φ : _ →ₗ[ℕ → S.𝔸 O (n + 2)] ℕ → S.𝔸 O (n + 2)), IsUnit (a.pt d) ∧
    ∀ f, a.pt d * val f - a.pt (φ ((f.f (topDeg F (n + 2))).hom y)) ∈ a.X (n + 2) ⊔ a.𝔧 ^ m :=
  ArtinAllFieldsProofs.ColonsAlongFlatMaps.all_coeff H a hw df m

theorem cross (m : ℕ) (g : s.X →+* C) (le : s.𝔪 ^ m ≤ RingHom.ker g) (f) {b d : σ.B} (h : a.f d * val f - a.f b ∈ a.X (n + 2) ⊔ a.𝔧 ^ m) :
    ∃ r, OperatorCalculus.Val (g.comp (s.φ.comp a.y)) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) f r ∧ g (s.φ d) * r = g (s.φ b) :=
  ArtinAllFieldsProofs.ColonsAlongFlatMaps.all_cross H a s sm hw hw' df m g le f h

end ArtinAllFields.CyclicPatchedModules.MeasureSequences
