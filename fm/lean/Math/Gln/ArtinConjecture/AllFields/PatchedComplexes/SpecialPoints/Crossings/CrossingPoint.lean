import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.Crossings.CrossingDerivative
import Gln.ArtinConjecture.AllFields.BaseChange.Units.LocalReciprocity
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.S1.X
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.CyclicPatchedModules Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {Y : σ.Λ}

theorem exists_at_crossing (H : IsReal Pa Th) (hc : ∀ g, S.art (c g) = g) (sp : σ.IsReflectionTransition v i ρ) (deep : v.1.place.IsDeep F.G)
    (cr : σ.Crossing v i 𝔤 Y) : Nonempty (At Pa σ 𝔤 c) := by
  obtain ⟨_, _, d⟩ := isFibreTaylorCondition_of_crossing H sp deep (fun x hx => BaseChange₃.UnitsAndCharacters.free_deep deep x hx) cr
  exact CyclicPatchedModules.exists_at H hc d

end ArtinAllFields.CyclicPatchedModules.S1.X
