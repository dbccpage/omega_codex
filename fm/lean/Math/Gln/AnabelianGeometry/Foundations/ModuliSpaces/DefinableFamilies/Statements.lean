import Mathlib
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.Spaces

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical

def ForAllSpacePairs (P : ∀ (p : ℕ) (Α : AmbientData) (S T : Sp Α), Prop) : Prop := ∀ p : ℕ, p.Prime → ∀ Α : AmbientData, Α.IsValidAmbient → ∀ S T : Sp Α, S.IsValidSpace → T.IsValidSpace → P p Α S T
def G0 : Prop := ForAllSpacePairs fun p Α S _ => (∀ i (ξ : Α.St i), HasFinitePeriodicPoints (S.fr ξ) ∧ (∀ y, ∃ a, 1 ≤ a ∧ (S.fr ξ ^ a) y = y) ∧
    ∀ a, 1 ≤ a → S.fr (Α.pw ξ a) = S.fr ξ ^ a) ∧ ∀ Z, Inv S Z ∨ Ind S p Z → ∀ i (ξ : Α.St i) y, S.fr ξ y ∈ Z i ↔ y ∈ Z i
def G1 : Prop := ForAllSpacePairs fun _ Α S T => (∀ n, (Sp.pl Α n).IsValidSpace ∧ ∀ c, Hom (Sp.pl Α n) S fun _ _ => .inl c) ∧ (S.prod T).IsValidSpace ∧
  Hom S (S.prod T) (fun _ => Prod.fst) ∧ Hom T (S.prod T) (fun _ => Prod.snd) ∧ Hom S S (fun _ => id) ∧
  (∀ M, (S.pi M).IsValidSpace ∧ (∀ a, Hom S (S.pi M) fun _ y => y a) ∧ (S.sym M).IsValidSpace ∧
    (∀ π : Fin M → ∀ i, T.Y i → S.Y i, (∀ a, Hom S T (π a)) → Hom (S.pi M) T fun i t a => π a i t) ∧
    (∀ π, Hom S T π → Hom (S.sym M) (T.sym M) fun i => Sym.map (π i)) ∧
    ∀ e : ℕ, Inv (S.prod (S.sym M)) fun i => {q | (show Sym (S.Y i) M from q.2).1.count q.1 = e}) ∧
  Inv (S.prod S) (fun _ => {q | q.1 = q.2}) ∧ ∀ U : Sp Α, U.IsValidSpace → (∀ π ρ, Hom S U π → Hom T U ρ → Hom (S.prod T) U fun i u => (π i u, ρ i u)) ∧
    ∀ π ρ, Hom S T π → Hom T U ρ → Hom S U fun i u => π i (ρ i u)
def G2 : Prop := ForAllSpacePairs fun _ _ S T => (∀ c : ℤ, IsFibreCountDifference S fun _ _ _ _ => c) ∧ (∀ f f', IsFibreCountDifference S f → IsFibreCountDifference S f' → IsFibreCountDifference S (f - f') ∧ IsFibreCountDifference S (f * f')) ∧
  (∀ Z, Inv S Z → IsFibreCountDifference S fun i _ _ y => if y ∈ Z i then 1 else 0) ∧ ∀ π, Hom S T π → (∀ f, IsFibreCountDifference S f → IsFibreCountDifference T fun i ξ j t => f i ξ j (π i t)) ∧
    ∀ f, IsFibreCountDifference T f → IsFibreCountDifference S fun i ξ j y => ∑ᶠ t ∈ {t | (T.fr ξ ^ j) t = t ∧ π i t = y}, f i ξ j t
def G3 : Prop := ForAllSpacePairs fun _ _ S _ => ∀ f, IsFibreCountDifference S f → (∀ m, 1 ≤ m → IsFibreCountDifference S fun i ξ j y => f i ξ (j * m) y) ∧ ∃ h : ℕ → _, (∀ a, IsFibreCountDifference S (h a)) ∧
  ∀ i ξ j y, 1 ≤ j → (S.fr ξ ^ j) y = y → Rec (fun s => f i ξ (j * s) y) fun a => h a i ξ j y
def G4 : Prop := ForAllSpacePairs fun p _ S T => (∀ Z, Inv S Z → Ind S p Z) ∧ (∀ Z, Ind S p Z → Ind S p fun i => (Z i)ᶜ) ∧
  (∀ (ι : Type) [Finite ι] (Z : ι → _), (∀ ν, Ind S p (Z ν)) → Ind S p (fun i => ⋂ ν, Z ν i) ∧ Ind S p fun i => ⋃ ν, Z ν i) ∧
  (∀ f (r : ∀ i, S.Y i → ℤ) (N : ℕ), IsFibreCountDifference S f → (∀ i ξ y, S.fr ξ y = y → |r i y| ≤ N ∧ DworkCongruentTo p (fun j => f i ξ j y) (r i y)) →
    Ind S p fun i => {y | r i y = 0}) ∧ ∀ π, Hom S T π → (∀ Z, Ind S p Z → Ind T p fun i => π i ⁻¹' Z i) ∧
  ∀ Z, Ind T p Z → (∀ B : ℕ, (∀ i y, (Z i ∩ π i ⁻¹' {y}).encard ≤ B) → Ind S p fun i => π i '' Z i) ∧
    ∀ (m N : ℕ) (r : ∀ i, S.Y i → ℤ), 1 ≤ m → (∀ i ξ y, S.fr ξ y = y → |r i y| ≤ N ∧
      DworkCongruentTo p (fun j => ({t | t ∈ Z i ∧ π i t = y ∧ (T.fr ξ ^ (j * m)) t = t}.ncard : ℤ)) (r i y)) → Ind S p fun i => {y | r i y = 0}
def G5 : Prop := ForAllSpacePairs fun _ Α S T => ∀ N : ℕ, (∀ w : ∀ i, Α.St i → S.Y i → ZMod N, IsCodeCocycleWeight S w → (∀ c : ZMod N, IsCodeCocycleWeight S fun i ξ y => c * w i ξ y) ∧
    (∀ π, Hom S T π → IsCodeCocycleWeight T fun i ξ t => w i ξ (π i t)) ∧ ∀ d, IsCodeCocycleWeight (S.sym d) fun i ξ y => ((show Sym (S.Y i) d from y).1.map (w i ξ)).sum) ∧
  ∀ π Z (δ : ZMod N → ∀ i, T.Y i → T.Y i), Hom S T π → Inv S Z → (∀ z, Hom T T (δ z)) →
    (∀ i, ∀ y ∈ Z i, ∃ t, π i t = y) → (∀ i t, π i t ∈ Z i → T.supp t ⊆ S.supp (π i t) ∧ (∀ z, π i (δ z i t) = π i t) ∧
      (∀ z z', δ (z + z') i t = δ z i (δ z' i t)) ∧ ∀ t', π i t' = π i t → ∃! z, t' = δ z i t) → (∀ i, Nonempty (T.Y i)) → N ≠ 0 →
    ∃ (w : _) (s : ∀ i, S.Y i → T.Y i), IsCodeCocycleWeight S w ∧ ∀ i, ∀ y ∈ Z i, π i (s i y) = y ∧ ∀ ξ, T.fr ξ (s i y) = δ (w i ξ y) i (s i (S.fr ξ y))

end FixedPointSeriesCongruence
end G
end PadicSections
