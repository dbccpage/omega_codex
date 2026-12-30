import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.Hypotheses
import Gln.ArtinConjecture.AllFields.Complexes.Statement
noncomputable section
namespace ArtinAllFields.Top
open CategoryTheory ArtinSoluble CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R] {N : ℕ}

abbrev Terms (S : F.Lev) (R : Type) : Type := List (R × List ({w : F.Prime // w.place ∉ S} × ℕ))

def Terms.eval {S : F.Lev} {R A : Type} [Semiring A] (t : Terms S R) (c : R → A) (h : F.Prime → ℕ → A) : A :=
  (t.map fun a => c a.1 * (a.2.map fun w => h w.1 w.2).prod).sum

def topDeg (S : F.Lev) (N : ℕ) : ℕ := F.d * (N + 1).choose 2 - 1 + N * S.primes.card

def Killed (Pa : Patched E O) {S : F.Lev} (x : Pt O (S.Tor N) R) {B : Type} (t : Terms S B) (c : B → R) (k : ℤ) : Prop :=
  ∃ (Y : OperatorCalculus.Cx R) (L : OperatorCalculus.Lift x ((Pa.ch (.id (S.Tor N))).Y Set.univ) Y) (a : Y.X (-k) ⟶ Y.X (-k - 1)) (b : Y.X (-k + 1) ⟶ Y.X (-k)),
    (t.eval (fun r => algebraMap R (End Y) (c r)) fun w i => L.map ((Pa.ch (.id (S.Tor N))).hecke Set.univ w i)).f (-k) =
      a ≫ Y.d _ _ + Y.d _ _ ≫ b

def Sees (Pa : Patched E O) (Th : Theory E O) : Prop := ∀ {F : Fld E} {S : F.Lev}, S.IsDeep → S.Large →
  ∀ {n : ℕ} {Z R B : Type} [CommRing Z] [CommRing R] [CA.IsCNL R] [IsDomain R] [CharZero R] (δ : Pt O (S.Tor (n + 1)) Z) (φ : Z →+* R)
    (x : Pt O (S.Tor (n + 1)) R), x = δ.map φ → Th.IsPointOfSheet x → S.IsInterior x.chr →
    ∀ (t : Terms S B) (c : B → Z), Killed Pa δ t c (topDeg S (n + 1)) → t.eval (fun r => φ (c r)) (fun w => (Th.hecke x w).coeff) = 0
end ArtinAllFields.Top
