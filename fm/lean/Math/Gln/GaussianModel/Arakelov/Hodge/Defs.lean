import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.PullbackAndConjugation
import Gln.GaussianModel.Varieties.WeilCohomology.MainTheorem

noncomputable section
namespace Arakelov.Hodge
open CategoryTheory MonoidalCategory GaussianVarieties GaussianVarieties.Weil GaussianFoundations.Laurent RamanujanBound ComplexConjugate MvPolynomial
variable [Algebra Qbar ℂ]

structure Arrow (V W : Obj) where
  hom : V ⟶ W
  fn : AmbientAffineSpace V.S → AmbientAffineSpace W.S
  lifts (s) : ∃ p ∈ V.S.forms Qbar (V.e.degree.symm (hom.map.deg (W.e.degree (Pi.single s.1 1)))),
    V.e.reduce p = hom.map.ring (W.e.reduce (X s)) ∧ ∀ x, fn x s = aeval x p

theorem ideal_eq_map (S : Blocks) : S.ideal ℂ = (S.ideal Qbar).map (map (algebraMap Qbar ℂ)) := by
  simp only [Blocks.ideal, Ideal.map_span, Set.image_iUnion, Set.image_image]
  congr! 4 with i f; clear * -; induction f using MvPolynomial.induction_on <;> simp_all

namespace Arrow
variable {V W : Obj} (f : Arrow V W)

theorem isMap : IsMap id f.fn := by
  choose p mem red val using f.lifts
  have e (x : AmbientAffineSpace V.S) (q) : eval x (map (algebraMap Qbar ℂ) q) = aeval x q := eval_map ..
  rw [show f.fn = fun x s => eval x (map (algebraMap Qbar ℂ) (p s)) by simp only [e, ← val]]
  have all : V.e.reduce.comp (aeval p) = f.hom.map.alg.comp W.e.reduce := algHom_ext fun s => (congrArg V.e.reduce (aeval_X ..)).trans (red s)
  refine isMap_eval (fun i => V.e.degree.symm (f.hom.map.deg (W.e.degree (Pi.single i 1)))) (fun s m n => mem s fun z => n (by simp [coeff_map, z])) ?_ fun x m => ?_
  · rw [ideal_eq_map, ideal_eq_map, Ideal.map_le_iff_le_comap]
    refine fun q m => Ideal.mem_comap.2 (Ideal.mem_comap.2 (Set.mem_of_eq_of_mem (map_bind₁ ..).symm (Ideal.mem_map_of_mem _ (V.e.reduce_eq_zero.1 ?_))))
    exact congr($all q).trans (by rw [AlgHom.comp_apply, W.e.reduce_eq_zero.2 m, map_zero])
  obtain ⟨φ, h⟩ : ∃ φ : V.var.A →ₐ[Qbar] ℂ, ∀ q, φ (V.e.reduce q) = aeval x q :=
    ⟨V.e.desc (aeval x) fun q k => (e ..).symm.trans (m.2 _ ((ideal_eq_map _).ge (Ideal.mem_map_of_mem _ k))), fun _ => V.e.desc_reduce ..⟩
  let v : V.var.Coords ℂ := ⟨φ, by simpa [V.e.irr_le_iff (h := RingHom.ker_isPrime _), opens, h] using m.1⟩
  simpa [W.e.irr_le_iff (h := RingHom.ker_isPrime _), opens, e, v, ← red, h, -MvPolynomial.eval_map] using (v.map f.hom.map).relevant

def pull : Form W.S →ₐ[ℂ] Form V.S := f.isMap.pull

end Arrow

class _root_.GaussianVarieties.Weil.Obj.HasMovingFactors (W : Obj) : Prop extends W.Moving where
  [nonempty : Nonempty W.S.ι]

attribute [instance] Obj.HasMovingFactors.nonempty

instance (X) : (obj X).HasMovingFactors where nonempty := ⟨()⟩

instance (V W : Obj) [V.HasMovingFactors] [W.HasMovingFactors] : (V ⊗ W).HasMovingFactors where nonempty := ⟨.inl (Classical.arbitrary _)⟩

inductive Vanishes {S : Blocks} (Z : Set (AmbientAffineSpace S)) : Form S → Prop
  | fn {f} : Smooth f → (∀ x ∈ Z, f x = 0) → Vanishes Z (res (fn f))
  | df {f} : Smooth f → (∀ x ∈ Z, f x = 0) → Vanishes Z (res fun x => Ext.ι (fderiv ℝ f x))
  | add {a b} : Vanishes Z a → Vanishes Z b → Vanishes Z (a + b)
  | left {a b} : a ∈ basic S → Vanishes Z b → Vanishes Z (a * b)
  | right {a b} : Vanishes Z a → b ∈ basic S → Vanishes Z (a * b)

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] (γ : Germs F R)

structure Currents where
  has (W : Obj) : Submodule ℝ (Λ W.var γ × Module.Dual ℂ (Form W.S))
  current {W : Obj} [W.HasMovingFactors] {x c} : (x, c) ∈ has W → IsCurrent c
  neutral {W : Obj} [W.HasMovingFactors] {x c} : (x, c) ∈ has W → ∀ m ≠ 0, ∀ a ∈ basic W.S, a ∈ charge W.S m → c a = 0
  real {W : Obj} [W.HasMovingFactors] {x c} : (x, c) ∈ has W → ∀ a ∈ basic W.S, c a.bar = conj (c a)
  onto (W : Obj) [W.HasMovingFactors] (x) : ∃ c, (x, c) ∈ has W
  one {W : Obj} [W.HasMovingFactors] {x c} : (x, c) ∈ has W → c 1 = Λ.chi x
  degree {X : Factor} {x c} : (x, c) ∈ has (obj X) → c (fubini ()) = Λ.chi (x * ω γ X)
  natural {V W : Obj} [V.HasMovingFactors] [W.HasMovingFactors] (f : Arrow V W) {π x c c'} : IsBlock f.hom π → π.Bijective → (Λ.pull f.hom.map x, c) ∈ has V → (x, c') ∈ has W →
    ∀ p, ∀ a ∈ closed W.S, a ∈ type W.S p p → c (f.pull a) = c' a
  fubini (V W : Obj) [V.HasMovingFactors] [W.HasMovingFactors] (x y) : ∃ c c' B, (x, c) ∈ has V ∧ (y, c') ∈ has W ∧ (Λ.box x y, B) ∈ has (V ⊗ W) ∧
    ∀ a ∈ basic V.S, ∀ b ∈ basic W.S, a ∈ charge V.S 0 → b ∈ charge W.S 0 → B (box a b) = c a * c' b
  swap (V W : Obj) [V.HasMovingFactors] [W.HasMovingFactors] : ∃ B : Λ V.var γ → Λ W.var γ → _, (∀ x y, (Λ.box x y, B x y) ∈ has (V ⊗ W)) ∧
    ∀ m, ∀ a ∈ (basic V.S).toSubmodule ⊓ charge V.S m, ∀ a' ∈ (basic V.S).toSubmodule ⊓ charge V.S m,
      ∀ b ∈ (basic W.S).toSubmodule ⊓ charge W.S (-m), ∀ b' ∈ (basic W.S).toSubmodule ⊓ charge W.S (-m),
        ∀ x x' y y', B x y (box a b) * B x' y' (box a' b') = (-1) ^ m * (B x y' (box a b') * B x' y (box a' b))
  positive {X : Factor} {f} : X.d = 1 → (locus X.blocks).Nonempty → Smooth f → (∀ x ∈ locus X.blocks, 0 < (f x).re) →
    ∃ t ∈ has (obj X), t.2 (res (fn f) * Hodge.fubini ()) ≠ 0

variable {γ} in
class Currents.Supports (C : Currents γ) : Prop where
  out (V : Obj) [V.HasMovingFactors] (I : Ideal V.var.A) [V.var.Homog I] (a₀ : ℕ) : ∃ grid : Finset ℕ, (∀ k ∈ grid, a₀ ≤ k) ∧ ∀ a ∈ closed _, a ∈ charge _ 0 →
    Vanishes {x ∈ locus V.S | ∀ p, V.e.reduce p ∈ I → p.aeval x = 0} a → ∀ ε > (0 : ℝ), ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (.Ioi 0), ∀ (B : Problem V.S F Unit) (s : Set V.S.Mark) c,
      letI W := (·, 1) '' s ∪ B
      (∀ m ∈ s, ∀ᶠ n : ℕ in .atTop, I ^ ⌈δ * n⌉₊ ≤ (m.ideal fun _ => n).map V.e.reduce) → γ.RegularFrom a₀ B → γ.RegularFrom a₀ W →
        (γ.cl V.var B - γ.cl V.var W, c) ∈ C.has V → ‖c a‖ ≤ ε * ∑ k ∈ grid, (γ.dim B (fun _ => k) - γ.dim W fun _ => k)

variable {γ} in
def Currents.Moves (C : Currents γ) (φ : ∀ W : Obj, Λ W.var γ → Λ W.var γ) (t u : ℝ) (ψ : ∀ S, Form S → Form S) : Prop :=
  ∀ (W : Obj) [W.HasMovingFactors] {x c c'}, (x, c) ∈ C.has W → (φ W x, c') ∈ C.has W → ∀ p, ∀ a ∈ closed W.S, a ∈ type W.S p p → u ^ p * c' (ψ _ a) = t ^ W.dim * c a

end Arakelov.Hodge
