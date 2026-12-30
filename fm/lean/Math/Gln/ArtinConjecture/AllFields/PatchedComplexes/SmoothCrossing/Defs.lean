import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPoint
namespace ArtinAllFields.CyclicPatchedModules.SmoothCrossing
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {e : ℕ → Bool}

structure Refl (a : At Pa σ 𝔤 c) (v : S.primes) (i : Fin (n + 2)) (ρ : σ.B →+* σ.B) (r : a.R →+* a.R) : Prop where
  sp : σ.IsReflectionTransition v i ρ
  deep : v.1.place.IsDeep F.G
  av : ∀ g, S.proj v (c g) = 1
  off : σ.Off (j + 1) (𝔤.comap σ.π)
  coll : σ.coll v i ≤ 𝔤.comap σ.π
  pt : r.comp a.pt = movedPointPullback a.pt (S.perm v (.swap i j.succ))
  comm : ∀ b, r (a.f b) = a.f (ρ b)
  invol : ∀ x, r (r x) = x
  congr : ∀ x, r x - x ∈ (σ.coll v i).map a.f

noncomputable def all (a : At Pa σ 𝔤 c) (r : a.R →+* a.R) (m : ℕ) : Ideal a.R := ⨆ e, a.T₀ e m ⊔ (a.T₀ e m).map r

abbrev Inv (a : At Pa σ 𝔤 c) (r : a.R →+* a.R) (e : ℕ → Bool) (m : ℕ) (X : Ideal a.R) : Prop := Common.IsSheet (a.T₀ e m) (all a r m) (a.bdry m) X

end ArtinAllFields.CyclicPatchedModules.SmoothCrossing
