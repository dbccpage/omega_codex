import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Gln.ForMathlib.NumberTheory.HeckeCharacters.Defs

open scoped NumberField
open MeasureTheory NumberField NumberField.Units Complex

namespace Science.HeckeCharacters

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
noncomputable def phase (τ : InfinityType K) (x : K) : ℝ :=
  ∑ w : {w : InfinitePlace K // w.IsComplex}, τ.1 w * arg (w.1.embedding x) +
    ∑ w : InfinitePlace K, τ.2 w * Real.log (w x)

variable (K) in
abbrev CoordIndex : Type _ := {w : InfinitePlace K // w.IsComplex} ⊕ Fin (rank K)

noncomputable def coord : InfinityType K →+ (CoordIndex K → ℝ) :=
  AddMonoidHom.mk' (fun τ => Sum.elim (fun w => (τ.1 w : ℝ))
    fun i => phase τ ((fundSystem K i : K) ^ 2) / (2 * Real.pi)) fun σ τ => by
      ext (w | i)
      · simp
      · simp only [phase, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add,
          add_mul, Finset.sum_add_distrib]
        ring

def TrivialOnUnits (τ : InfinityType K) : Prop :=
  ∀ u : (𝓞 K)ˣ, IsTotallyPositive ((u : 𝓞 K) : K) → infinityChar τ ((u : 𝓞 K) : K) = 1

end Science.HeckeCharacters
