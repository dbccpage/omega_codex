import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Main
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {Pa : Patched E O}

namespace Patched.Imports
variable (H : Pa.Imports) {𝔰 : Ideal (S.𝔸 O (n + 1))} {z : List (S.LevelClassGroup → S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} {e : ℕ → Bool}
include H

theorem exists_katzOf (hS : S.Large) (e : ℕ → Bool) (h : Pa.IsSeedWord (.id _) 𝔰 z) : ∃ θ : S.BoundedMeasures 𝔰, Pa.IsKatzOf e z θ :=
  Sd.exists_katzOf H hS h e

theorem val_divBy (hS : S.Large) (h : Pa.IsSeedWord (.id _) 𝔰 z) (k : Pa.IsKatzOf e z θ) {T : F.Lev} (le : S ≤ T) [PComplete p R]
    {δ : T.Tor (n + 2) →ₜ* Γ} {δ₀} (hδ : δ₀ = (δ.comp (T.trunc _)).comp (S.toTor T _ le_rfl)) {x : Pt O Γ R} (ov : S.Over 𝔰 (x.pull δ₀))
    (nil : IsNilpotent ((S.eis O _).map (x.pull δ₀))) {f : F.G → ℤ_[p]} (hf : T.IsFn f) :
    OperatorCalculus.Val x (Pa.on δ₀ e (z.map (push O δ₀ ∘ ·))) (topDeg F (n + 1)) ((Pa.ch δ₀).Z _ T (divBy O (δ.comp (T.glob (Fin.last _))) f))
      (T.int (θ.L (x.pull δ)) f) := Sd.val_divBy H hS h k le hδ ⟨Sd.nil_iff.1 nil, ov.2⟩ hf

theorem isKatz (hS : S.Large) (h : Pa.IsSeedWord (.id _) 𝔰 z) (k : Pa.IsKatzOf (fun _ => true) z θ) : Pa.toEnds.IsKatz θ :=
  Sd.isKatz H hS h k

theorem partI : Pa.toEnds.PartI := Sd.partI H

end Patched.Imports
end ArtinAllFields.CyclicPatchedModules
