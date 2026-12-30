import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.Defs

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PadicSections
namespace G

def LyndonWordBrackets.SpanSt : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) [LinearOrder X] (L : Type) [LieRing L] [LieAlgebra R L]
    (f : X → L) (j : ℕ),
    LyndonWordBrackets.D R f j ≤ Submodule.span R (LyndonWordBrackets.std f '' {w | LyndonWordBrackets.IsLyndon w ∧ w.length = j})

def LyndonWordBrackets.LeadSt : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) [LinearOrder X] (w : List X), LyndonWordBrackets.IsLyndon w →
    LyndonWordBrackets.coeff R (LyndonWordBrackets.std (FreeAlgebra.ι R) w) w = 1

def LyndonWordBrackets.TriSt : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) [LinearOrder X] (w u : List X), LyndonWordBrackets.IsLyndon w →
    LyndonWordBrackets.coeff R (LyndonWordBrackets.std (FreeAlgebra.ι R) w) u ≠ 0 → w ≤ u

def LyndonWordBrackets.IndepSt : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) [LinearOrder X] (l : List X →₀ R),
    (∀ w ∈ l.support, LyndonWordBrackets.IsLyndon w) →
    Finsupp.linearCombination R (LyndonWordBrackets.std (FreeAlgebra.ι R)) l = 0 → l = 0

def LyndonWordBrackets.TorsSt : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) (r : R), r ∈ nonZeroDivisors R →
    ∀ a : FreeAlgebra R X, r • a = 0 → a = 0

structure LyndonWordBrackets.Leaves : Prop where
  span : LyndonWordBrackets.SpanSt
  indep : LyndonWordBrackets.IndepSt
  tors : LyndonWordBrackets.TorsSt

theorem LyndonWordBrackets.map_standardBracketAux {R : Type} [CommRing R] {X : Type} [LinearOrder X] {L M : Type} [LieRing L]
    [LieAlgebra R L] [LieRing M] [LieAlgebra R M] (f : X → L) (φ : L →ₗ⁅R⁆ M) :
    ∀ (n : ℕ) (w : List X), φ (LyndonWordBrackets.standardBracketAux f n w) = LyndonWordBrackets.standardBracketAux (fun x => φ (f x)) n w
  | 0, _ => by simp [LyndonWordBrackets.standardBracketAux]
  | _ + 1, [] => by simp [LyndonWordBrackets.standardBracketAux]
  | _ + 1, [x] => by simp [LyndonWordBrackets.standardBracketAux]
  | n + 1, w@(_ :: _ :: _) => by
    simp only [LyndonWordBrackets.standardBracketAux, LieHom.map_lie]
    rw [LyndonWordBrackets.map_standardBracketAux f φ n, LyndonWordBrackets.map_standardBracketAux f φ n]

theorem LyndonWordBrackets.std_map {R : Type} [CommRing R] {X : Type} [LinearOrder X] {L M : Type} [LieRing L]
    [LieAlgebra R L] [LieRing M] [LieAlgebra R M] (f : X → L) (φ : L →ₗ⁅R⁆ M) (w : List X) :
    φ (LyndonWordBrackets.std f w) = LyndonWordBrackets.std (fun x => φ (f x)) w :=
  LyndonWordBrackets.map_standardBracketAux f φ _ w

theorem LyndonWordBrackets.inj (H : LyndonWordBrackets.Leaves) {R : Type} [CommRing R] {X : Type} [LinearOrder X] {L : Type}
    [LieRing L] [LieAlgebra R L] (f : X → L) (φ : L →ₗ⁅R⁆ FreeAlgebra R X)
    (hφ : ∀ x, φ (f x) = FreeAlgebra.ι R x) (j : ℕ) (a : L) (ha : a ∈ LyndonWordBrackets.D R f j)
    (h0 : φ a = 0) : a = 0 := by
  have hs := H.span R X L f j ha
  rw [Finsupp.mem_span_image_iff_linearCombination] at hs
  obtain ⟨l, hl, rfl⟩ := hs
  have hφ' : (fun x => φ (f x)) = FreeAlgebra.ι R := funext hφ
  have e : φ (Finsupp.linearCombination R (LyndonWordBrackets.std f) l) =
      Finsupp.linearCombination R (LyndonWordBrackets.std (FreeAlgebra.ι R)) l := by
    have := Finsupp.apply_linearCombination R (φ : L →ₗ[R] FreeAlgebra R X) (LyndonWordBrackets.std f) l
    simp only [LieHom.coe_toLinearMap] at this
    rw [this]
    congr 2
    funext w
    simp only [Function.comp_apply, LieHom.coe_toLinearMap]
    rw [LyndonWordBrackets.std_map f φ w, hφ']
  rw [e] at h0
  have hl0 := H.indep R X l (fun w hw => (hl hw).1) h0
  simp [hl0]

theorem LyndonWordBrackets.noTors (H : LyndonWordBrackets.Leaves) {R : Type} [CommRing R] {X : Type} [LinearOrder X]
    {L : Type} [LieRing L] [LieAlgebra R L] (f : X → L) (φ : L →ₗ⁅R⁆ FreeAlgebra R X)
    (hφ : ∀ x, φ (f x) = FreeAlgebra.ι R x) (j : ℕ) (a : L) (ha : a ∈ LyndonWordBrackets.D R f j) (r : R)
    (hr : r ∈ nonZeroDivisors R) (h : r • a = 0) : a = 0 := by
  apply LyndonWordBrackets.inj H f φ hφ j a ha
  apply H.tors R X r hr
  have e := φ.map_smul r a
  rw [h, map_zero] at e
  exact e.symm

end G
end PadicSections
