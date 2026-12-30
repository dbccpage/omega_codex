import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.LinearDisjointness

noncomputable section

open TensorProduct

namespace PadicSections.G.NonzeroDerivationExistence

theorem linearIndependent_pow_of_transcendental₁₅ {k F : Type} [Field k] [Field F] [Algebra k F] (x : F) (hx : Transcendental k x)
    (n : ℕ) : LinearIndependent k (fun j : Fin n => x ^ (j : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let P : Polynomial k := ∑ i : Fin n, Polynomial.monomial (i : ℕ) (g i)
  have hP : Polynomial.aeval x P = 0 := by
    rw [← hg]
    simp [P, map_sum, Polynomial.aeval_monomial, Algebra.smul_def]
  have hP0 : P = 0 := by
    by_contra hne
    exact hx ⟨P, hne, hP⟩
  have := congrArg (fun q => Polynomial.coeff q (j : ℕ)) hP0
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using this

theorem nz {k F Ω : Type} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω]
    (f g : F →ₐ[k] Ω) (hinj : Function.Injective (Algebra.TensorProduct.productMap f g))
    (U : Submodule k F) (hU : 1 < Module.finrank k U) (β γ : Ω) (hγ : γ ≠ 0)
    (h : ∀ u ∈ U, β * f u + γ * g u = 0) : False := by
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := k) (M := U) (by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : U)
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hU hx
  have hli : LinearIndependent k ![(x : F), (y : F)] := by
    have := hxy.map' U.subtype (Submodule.ker_subtype U)
    have e : (U.subtype ∘ ![x, y]) = ![(x : F), (y : F)] := by
      ext j
      fin_cases j <;> rfl
    rw [e] at this
    exact this
  have h1 := h x x.2
  have h2 := h y y.2
  have hw : f x * g y - f y * g x = 0 := by
    have : γ * (f x * g y - f y * g x) = 0 := by linear_combination (f x) * h2 - (f y) * h1
    exact (mul_eq_zero.mp this).resolve_left hγ
  have hs := PadicSections.G.LinearRelationDescent.eq_zero_of_linearIndependent_of_sum_mul_eq_zero f g hinj ![(x : F), (y : F)] hli ![(y : F), -(x : F)]
    (by simp [Fin.sum_univ_two]; linear_combination hw) 0
  have hy0 : (y : F) ≠ 0 := by simpa using hli.ne_zero 1
  exact hy0 (by simpa using hs)

theorem nd {N L : Type} [Field N] [Field L] [Algebra N L] [Algebra.EssFiniteType N L]
    (h : ¬ Algebra.IsAlgebraic N L) : ∃ δ : Derivation N L L, δ ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have hs : Subsingleton (Ω[L⁄N]) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    by_contra hx
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual L (Ω[L⁄N]), φ x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hx ((Module.forall_dual_apply_eq_zero_iff L x).mp hcon)
    have h0 := hc (KaehlerDifferential.linearMapEquivDerivation N L φ)
    have : φ = 0 := by
      have h1 : φ = (KaehlerDifferential.linearMapEquivDerivation N L).symm 0 := by
        rw [← h0, LinearEquiv.symm_apply_apply]
      rw [h1, map_zero]
    exact hφ (by rw [this]; rfl)
  have : Algebra.FormallyUnramified N L := ⟨hs⟩
  have : Algebra.IsSeparable N L := (Algebra.FormallyUnramified.iff_isSeparable N L).mp this
  exact Algebra.IsSeparable.isAlgebraic N L
