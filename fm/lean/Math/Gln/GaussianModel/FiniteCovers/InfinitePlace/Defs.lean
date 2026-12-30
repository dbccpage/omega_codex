import Gln.GaussianModel.FiniteCovers.Defs
import Gln.GaussianModel.LanglandsGroup.Defs
import Gln.GaussianModel.QuaternionForms.Statement.Factors

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations Filter Complex
open QuaternionForms (WeilReal)
open scoped ComplexConjugate

def toWeil : ℂˣ →ₜ* WeilReal :=
  ⟨(Units.map Quaternion.ofComplex.toMonoidHom).codRestrict _ fun _ => .inl ⟨rfl, rfl⟩,
    (Continuous.units_map _ Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional).subtype_mk _⟩

open QuaternionForms.WeilReal in
inductive HasShifts : (WeilReal → ℂ) → Multiset ℂ → Prop
  | one (β : ℝ) : HasShifts (fun w => exp (β * pos w * I)) {-β * I}
  | sign (β : ℝ) : HasShifts (fun w => exp (β * pos w * I) * if phase w = 0 then -1 else 1) {1 - β * I}
  | induced (β : ℝ) {n : ℕ} : 0 < n → HasShifts (fun w => exp (β * pos w * I) * (2 * (phase w ^ n).re)) {n / 2 - β * I, n / 2 + 1 - β * I}
  | zero : HasShifts 0 0
  | add {χ μ ψ ν} : HasShifts χ μ → HasShifts ψ ν → HasShifts (χ + ψ) (μ + ν)

structure Completion (α : Nat.Primes → Multiset ℂ) (μ : Multiset ℂ) where
  extra : Multiset (Nat.Primes × ℂ × ℤ)
  norm_extra : ∀ e ∈ extra, ‖e.2.1‖ ≤ 1
  poles : Multiset ℝ
  Q : ℝ
  Q_pos : 0 < Q
  η : ℂ
  norm_η : ‖η‖ = 1
  Ξ : ℂ → ℂ
  entire : Differentiable ℂ Ξ
  riemann (s) : Ξ s = 0 → s.re = 1 / 2
  equation (s) : Ξ s = η * conj (Ξ (1 - conj s))
  hasProd (s : ℂ) : 1 < s.re → ∃ P, HasProd (fun p : Nat.Primes => ((α p).map fun x => (1 - x * (p : ℂ) ^ (-s))⁻¹).prod) P ∧
    Ξ s = (poles.map fun τ : ℝ => (s - τ * I) * (s - τ * I - 1)).prod * (Q : ℂ) ^ s * (μ.map fun m => Gammaℝ (s + m)).prod *
      (extra.map fun e => (1 - e.2.1 * (e.1 : ℂ) ^ (-s)) ^ e.2.2).prod * P

variable {Z : Flow}

structure Completes (ι : WeilReal →ₜ* Z) (Fr : Nat.Primes → Z) : Prop where
  pos (w) : Z.pos (ι w) = WeilReal.pos w
  out {d : ℕ} (π : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ μ, HasShifts (fun w => (π (ι w)).1.trace) μ ∧ Nonempty (Completion (fun p => (π (Fr p)).1.charpoly.roots) μ)

def IsInfinite {L : Lin} [World L] {Θ : Integers.Theta L} (N : Integers.Cover Θ Z) (ι : WeilReal →ₜ* Z) : Prop :=
  ∃ Fr, (∀ p, LanglandsGroupTheory.IsFrobenius N p (Fr p)) ∧ Completes ι Fr

def Local.IsGlobal (Λ : Local Z) : Prop := ∃ ι, Completes ι Λ.cls ∧ Λ.ι = ι.comp toWeil

end FiniteCoverTheory
