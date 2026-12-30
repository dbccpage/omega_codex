import Gln.ArtinConjecture.AllFields.PatchedComplexes.Reflection.StalkReflection
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Reflection.TranspositionMaps
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Reflection.Bruhat
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [IsCNL R] {Pa : Patched E O}

def Patched.fixedOps (Pa : Patched E O) (δ : S.Tor N →ₜ* Γ) (e : ℕ → Bool) (τ : Γ →ₜ* Γ) : Set (End (OperatorCalculus.pi fun _ : ℕ => (Pa.ch δ).Y (S.ends e N))) :=
  {f | (∃ w ∉ S, ∃ i, f = OperatorCalculus.seq fun _ => (Pa.ch δ).hecke _ (F.prime w) i) ∨
    ∃ l : ℕ → S.LevelClassGroup → Iwasawa O Γ, (∀ m, IsLetter (l m) ∧ push O τ ∘ l m = l m) ∧ f = OperatorCalculus.seq fun m => (Pa.ch δ).Z _ S (l m)}

theorem exists_reflection {y : (ℕ → S.𝔸 O N) →+* R} (st : IsStalk p (base y) (residue R)) (hp : (p : R) ∈ maximalIdeal R) (v : S.primes) (i j : Fin N)
    {I : Ideal R} (hI : I = (augIdeal O (Set.range (S.coroot v i j))).map (base y)) (ne : I ≠ ⊤) :
    ∃ s : R →+* R, s.comp y = movedPointPullback y (S.perm v (.swap i j)) ∧ (∀ r, s (s r) = r) ∧ ∀ r, s r - r ∈ I := by
  exact ArtinAllFieldsProofs.ConjugatedBruhatMaps.reflection st hp v i j hI ne

namespace Patched.Imports
variable (H : Pa.Imports) (hS : S.Full) {δ : S.Tor (n + 1) →ₜ* Γ} {e : ℕ → Bool} {𝒮 : Set (S.Fam (n + 1))} {v : S.primes} (sup : S.IsSupport 𝒮)
  (ign : S.Ignores 𝒮 v) {b : S.𝔸 O (n + 1)} (hb : ∀ I, S.IsFamily I → ¬ (I ∈ S.ends e (n + 1) ↔ I ∈ 𝒮) → b ∈ S.famIdeal O I)
  {τ : Γ →ₜ* Γ} (inv : ∀ x, τ (τ x) = x) {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} (hw : ∀ m, ∀ l ∈ w m, IsLetter l ∧ push O τ ∘ l = l)
  {y : (ℕ → Iwasawa O Γ) →+* R} {s : R →+* R} (hs : s.comp y = movedPointPullback y τ) (invol : ∀ r, s (s r) = r)
  {β : R} (hβ : β = (base y).pull δ b * s ((base y).pull δ b))
include H hS sup ign hb inv hw hs invol hβ

theorem swap {π : Equiv.Perm (Fin (n + 1))} (deep : v.1.place.IsDeep F.G) (hτ : τ.comp δ = δ.comp (S.perm v π)) {k : ℤ} {𝔞 val}
    (df : OperatorCalculus.Defines y (maximalIdeal R) (Pa.onSeq δ e w) k 𝔞 val) :
    ∃ m : ℕ, (∀ r ∈ 𝔞, β ^ m * s r ∈ 𝔞) ∧ ∀ f ∈ Pa.fixedOps δ e τ, β ^ m * (s (val f) - val f) ∈ 𝔞 := by
  exact ArtinAllFieldsProofs.ConjugatedBruhatMaps.swap_main H hS sup ign hb hw hs invol hβ deep hτ df

theorem bruhat (wild : v.1.place ∈ pPlaces p) {i : Fin n} (hτ : τ.comp δ = δ.comp (S.perm v (.swap i.castSucc i.succ)))
    (root : ∀ x, ∃ h, τ x = x * δ (S.coroot v i.castSucc i.succ h)) {I : Ideal R}
    (hI : I = (augIdeal O (Set.range (δ.comp (S.coroot v i.castSucc i.succ)))).map (base y)) (congr : ∀ r, s r - r ∈ I)
    (m : OperatorCalculus.Summand y (Pa.onSeq δ e w)) :
    ∃ (a : Fin (v.1.place.locDeg F.G + 1) → R) (k : ℕ) (M : _ → Mat m.P _), IsBruhat s I a ((p * β) ^ k) M ∧
      ∀ f ∈ Pa.fixedOps δ e τ, ∀ J, J.card = v.1.place.locDeg F.G → Inter ⊥ (v.1.place.locDeg F.G) (M J) (m.act f) ((twist s).map (m.act f)) := by
  exact ArtinAllFieldsProofs.ConjugatedBruhatMaps.bruhat_main H hS sup ign hb inv hw hs invol hβ wild hτ root hI congr m

end Patched.Imports
end ArtinAllFields.CyclicPatchedModules
