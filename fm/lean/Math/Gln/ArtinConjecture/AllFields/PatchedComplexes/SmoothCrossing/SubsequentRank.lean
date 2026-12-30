import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.ReflectedModules
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SuccessiveStalks.RankStep
namespace ArtinAllFields.CyclicPatchedModules.SmoothCrossing
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {e : ℕ → Bool} {a : At Pa σ 𝔤 c} {r : a.R →+* a.R} {l : Fin (n + 1)}

theorem Refl.subsequent_rank_step (h : Refl a v i ρ r) (H : IsReal Pa Th) (lt : j < l) {X} (inv : Inv a r e (l + 1) X) (hp : (p : a.R) ∉ X) :
    ∃ X' ν, Inv a r e (l + 2) X' ∧ (p : a.R) ∉ X' ∧ ¬ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ≤ X' ∧ a.IsNextZetaMeasure e l ν ∧
      X' ⊔ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) = X ⊔ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ⊔ Ideal.span {S.int ν 1, S.int ν F.dε} :=
  let ⟨X', ν, x, y, z, u, w, _⟩ := SuccessiveStalks.subsequent_rank_step_regular H h lt inv (h.agree H e (by omega) (by omega))
  ⟨X', ν, x, y, z, u, w⟩

end ArtinAllFields.CyclicPatchedModules.SmoothCrossing
