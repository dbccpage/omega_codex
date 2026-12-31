import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.Boundary
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.Regularity
namespace ArtinAllFields.CyclicPatchedModules.SmoothCrossing
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {e : ℕ → Bool} {a : At Pa σ 𝔤 c} {r : a.R →+* a.R} {P : Ideal a.R}

theorem Refl.bdry_low (h : Refl a v i ρ r) : a.bdry (j + 1) = ⊤ := CrossingBoundary.bdry_low h

theorem Refl.bdry_first (h : Refl a v i ρ r) (pr : P.IsPrime) (fix : ∀ x ∈ P, r x ∈ P)
    (central : ∀ u ∈ S.U, a.f (σ.δ.chr (head S (j + 2) _ fun _ => u)) - 1 ∈ P) (le : a.bdry (j + 2) ≤ P) : σ.I.map a.f ≤ P := CrossingBoundary.bdry_first h pr fix central le

theorem Refl.map_parameterIdeal_succ_le_or_boundary_le (h : Refl a v i ρ r) {l : Fin (n + 1)} (lt : j < l) (pr : P.IsPrime)
    (central : ∀ u ∈ S.U, a.f (σ.δ.chr (head S (l + 2) _ fun _ => u)) - 1 ∈ P) (le : a.bdry (l + 2) ≤ P) :
    (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ≤ P ∨ a.bdry (l + 1) ≤ P := CrossingBoundary.map_parameterIdeal_le_or_boundary_le h lt pr central le

theorem regular_low (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) :
    IsRegularLocalRing (a.R ⧸ a.X (j + 1)) ∧ IsRegularLocalRing (a.R ⧸ a.X (j + 1) ⊔ σ.I.map a.f) := by
  rw [a.X_low H, ← Ideal.map_sup]
  exact ⟨CrossingBoundary.regular_low H.partI a (fun _ => False) (by simp), CrossingBoundary.regular_low H.partI a (· = j.succ) (by simp [Spot.I])⟩

theorem eis_top (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) (low : a.X (j + 1) ≤ a.X (j + 2) ⊔ σ.I.map a.f)
    (later : ∀ l > j, ∃ ν, a.IsNextZetaMeasure (fun _ => true) l ν ∧ a.X (l + 2) ⊔ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) =
      a.X (l + 1) ⊔ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ⊔ Ideal.span {S.int ν 1, S.int ν F.dε}) :
    a.X (n + 2) ⊔ a.𝔧 = a.X (j + 2) ⊔ Ideal.span {(p : a.R)} ⊔ (RingHom.ker σ.π).map a.f := CrossingBoundary.eis_top H a low later

end ArtinAllFields.CyclicPatchedModules.SmoothCrossing
