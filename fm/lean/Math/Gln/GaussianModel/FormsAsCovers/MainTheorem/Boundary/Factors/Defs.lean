import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.DivisorScales
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Models
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GoodPrime.FibreTests

noncomputable section

namespace FormsAsCovers.Summit.Joint
open Filter Real Main Fibres Boundary Layers
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} (w : FactorWithLines C.pr C.total X) (s : ℝ)

def pencils : P → ℝ := C.fast ∘ w.σ + ∑ j, w.s j

def place (x : P → C.T.P × ℝ) (q : P) : Exact.Positions C.T.P C.k × ℝ := (Exact.place C.k (-s) (x q).1, exp s * (x q).2)

def placeClassProfile : P → ℝ := C.classes.V ∘ Exact.place C.k (-s) ∘ w.σ

def spare : List (P → ℝ) := w.spare.map (exp s • ·)

def units (l : List (P → ℝ)) : List (P → ℝ) := w.l.map (fun x => exp s • fun q => (x.1 q).2) ++ l

def core (l : List (P → ℝ)) (j : ℕ) : P → ℝ := placeClassProfile w s - ends (units w s l) - j • C.fast ∘ w.σ

def depth : ℕ := ⌊exp (s / 2)⌋₊

def fibres (M : Finset ℕ) (p : P) : ℝ := letI c := (C.pr (w.σ p)).det; c.z + c.mirror.z + ∑ m ∈ M, (c.zp m + c.mirror.zp m)

def raw (k : List (((P → C.T.P × ℝ) × ℂ) × Bool)) : List (Exact.Class P × (P → ℝ)) :=
  k.map fun x => ((C.classes.far.ζ x.2).pull fun q => (place s x.1.1 q).1, exp s • fun q => (x.1.1 q).2)

structure IsSaturatedBaseScale (S : Scale X) : Prop where
  countable : S.l.IsCountablyGenerated
  low : S.B.1 ∈ X.lows (pencils w)
  factor : ∀ x ∈ w.l, IsConvex (exp (s ^ 2) • S.U.1 - C.classes.far.H ∘ place s x.1) ∧ IsConvex (S.B.1 - C.classes.far.Z ∘ place s x.1)
  line : ∀ υ ∈ units w s (spare w s), IsConvex (S.B.1 - υ⁺)
  middle : ∀ x ∈ w.l, IsConvex (exp (s ^ 2) • S.U.1 - fun q => C.classes.far.H ((place s x.1 q).1, 0))

def heavy : Filter (ℚ × Scale X) :=
  atTop.curry (scales X (pencils w)) ⊓ (⨅ U : (convex P).Convex, 𝓟 {x | IsConvex (x.2.U.1 - U.1)}) ⊓ 𝓟 {x | IsSaturatedBaseScale w x.1 x.2}

theorem eventually_scaleFilter_iff {p : ℚ × Scale X → Prop} : (∀ᶠ x in heavy w, p x) ↔
    ∃ U, IsConvex U ∧ ∀ᶠ s : ℚ in atTop, ∀ᶠ S in scales X (pencils w), IsConvex (S.U.1 - U) → IsSaturatedBaseScale w s S → p (s, S) := by
  have basis := hasBasis_iInf_principal (s := fun U : (convex P).Convex => {x : ℚ × Scale X | IsConvex (x.2.U.1 - U.1)}) fun U V => ⟨U + V,
    fun x h => (Divisors.add_mem h V.2 |> IsConvex.congr) (by intro; dsimp; ring), fun x h => (Divisors.add_mem h U.2 |> IsConvex.congr) (by intro; dsimp; ring)⟩
  rw [heavy, eventually_inf_principal, ((basis_sets _).inf basis).eventually_iff]
  exact ⟨fun ⟨⟨_, U⟩, m, h⟩ => ⟨U, U.2, (eventually_curry_iff.1 m.1).mono fun _ k => k.mono fun _ a b => h ⟨a, b⟩⟩,
    fun ⟨U, c, h⟩ => ⟨⟨{x | IsConvex (x.2.U.1 - U) → IsSaturatedBaseScale w x.1 x.2 → p x}, U, c⟩, ⟨h, trivial⟩, fun _ k => k.1 k.2⟩⟩

variable [NeZero d]

def test (k : List (Exact.Class P × (P → ℝ))) (l : List (P → ℝ)) (S : Scale X) (i : S.I) : Transport.Test S.H :=
  S.N i ^ (l.length + k.length) • Far.Prime.exact d (placeClassProfile w s) k l S.H

def HasFarBound : Prop := ∃ e : ℕ, ∀ᶠ x in heavy w, letI s : ℝ := x.1
  x.2.fits.family.HasDeepNormOnLayer (test w s ((C.bandData.plan w.σ w.l w.spare).classes s) (spare w s) x.2) (fun _ => ∅) (core w s (spare w s) (depth s)) (s ^ e)

def HasTorsionBound : Prop := ∀ᶠ x in heavy w, letI s : ℝ := x.1; letI l := spare w s; ∀ k, k.map Prod.fst = w.l → ∀ M,
  x.2.fits.family.HasDeepNormOnLayer (test w s (raw s k) l x.2) (fun _ => {majorant}) (core w s l (depth s) ⊓ fibres w M) (exp (-s)) ∧ ∀ ⦃b⦄ (f : x.2.Fits b), ∀ ε > 0,
    ∃ᶠ j : ℕ in atTop, f.family.HasDeepNormOnLayer (test w s (raw s k) l.tail x.2) (fun _ => {majorant}) (core w s l.tail j ⊓ fibres w M) (ε / (j + 1) ^ 3)

def HasBoundary : Prop := ∃ c ≥ 0, ∀ᶠ x in heavy w, letI s : ℝ := x.1; ∀ k, k.map Prod.fst = w.l →
  x.2.fits.family.HasDeepNormOnLayer (test w s (raw s k) (spare w s) x.2) (fun _ => {majorant}) (core w s (spare w s) (depth s)) (c * exp (-s))

def HasLineBounds : Prop := ∃ e : ℕ, ∀ᶠ x in heavy w, letI s : ℝ := x.1; letI F := x.2.fits.family; ∀ D ∈ x.2.base, D ∈ Set.Icc 0 (C.bandData.V s ∘ w.σ) →
  ∀ K > (0 : ℕ), K ≤ exp s → F.Dom (Family.tiny d / 2) (strict D (units w s (spare w s))) → F.Dom (Family.tiny d / 2) ((K : ℝ) • D) →
    letI t (i : x.2.I) := ((K : ℝ) * x.2.N i ^ (w.l.length + w.spare.length + 1)) • lineTest (placeClassProfile w s) D d x.2.H ((C.bandData.plan w.σ w.l w.spare).classes s) (spare w s)
    F.Deep t (fun _ => ∅) (s ^ e) ∧ F.Deep t (fun _ => {majorant}) (exp (-s / 2))

variable (G) in
def EventuallyOnAllWings (p : ∀ ⦃C : Choices G⦄ ⦃P : Type⦄ [Divisors P] ⦃d : ℕ⦄ [NeZero d] ⦃X : Summit.Model P d⦄, FactorWithLines C.pr C.total X → Prop) : Prop :=
  ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids], (∀ a, p (C.oneFactorWithLines a)) ∧ ∀ a, p (C.wings a)

theorem EventuallyOnAllWings.mp {p q : ∀ ⦃C : Choices G⦄ ⦃P : Type⦄ [Divisors P] ⦃d : ℕ⦄ [NeZero d] ⦃X : Summit.Model P d⦄, FactorWithLines C.pr C.total X → Prop}
    (h : EventuallyOnAllWings G p) (k : EventuallyOnAllWings G fun C P _ d _ X w => p w → q w) : EventuallyOnAllWings G q := by
  filter_upwards [h, k] with C h k _ using ⟨fun a => k.1 a (h.1 a), fun a => k.2 a (h.2 a)⟩

end FormsAsCovers.Summit.Joint
