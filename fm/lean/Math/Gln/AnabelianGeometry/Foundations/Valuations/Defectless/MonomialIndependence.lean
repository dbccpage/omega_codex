import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.Statement
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem linearIndependent_pow_of_transcendental₃ {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {t : F} (ht : Transcendental Ω t)
    (m : ℕ) : LinearIndependent Ω fun a : Fin (m + 1) => (AdjoinSimple.gen Ω t) ^ (a : ℕ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have h1 : aeval t (∑ a : Fin (m + 1), C (g a) * X ^ (a : ℕ)) = 0 := by
    have := congrArg (fun z : Ω⟮t⟯ => (z : F)) hg
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, IntermediateField.coe_pow,
      AdjoinSimple.coe_gen, IntermediateField.coe_zero] at this
    simpa [map_sum, Algebra.smul_def] using this
  have h2 : (∑ a : Fin (m + 1), C (g a) * X ^ (a : ℕ)) = 0 := by
    by_contra hne; exact ht ⟨_, hne, h1⟩
  have h3 := congrArg (fun p => Polynomial.coeff p (a : ℕ)) h2
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h3
  rw [Finset.sum_eq_single a] at h3
  · simpa using h3
  · intro b _ hb; rw [if_neg]; exact fun h => hb (Fin.ext h.symm)
  · intro h; exact absurd (Finset.mem_univ a) h

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem adjoin_integralGenerator_eq_top {M : GaussModel b F} {x : F} {P : Polynomial (Polynomial Ω)} (hX : IsIntegralGenerator M x P) :
    Ω⟮M.t⟯⟮x⟯ = ⊤ := by
  have h := adjoin_simple_adjoin_simple Ω (α := M.t) x
  rw [hX.2.2.2] at h
  refine eq_top_iff.2 fun y _ => ?_
  have hy : y ∈ (Ω⟮M.t⟯⟮x⟯).restrictScalars Ω := by rw [h]; trivial
  exact hy

theorem finrank_pos_of_isIntegralGenerator {M : GaussModel b F} {x : F} {P : Polynomial (Polynomial Ω)} (hX : IsIntegralGenerator M x P) :
    0 < Module.finrank Ω⟮M.t⟯ F := by
  rcases Nat.eq_zero_or_pos (Module.finrank Ω⟮M.t⟯ F) with h | h
  · exfalso
    have h' : P.natDegree = 0 := hX.2.1.trans h
    have hl : P.coeff 0 = 1 := by
      have hm := hX.1; rw [Polynomial.Monic, Polynomial.leadingCoeff, h'] at hm; exact hm
    have hP : P = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h', hl, map_one]
    have h0 := hX.2.2.1
    rw [hP] at h0; simp [EvalAtGenerators] at h0
  · exact h

theorem natDegree_minpoly_integralGenerator {M : GaussModel b F} {x : F} {P : Polynomial (Polynomial Ω)} (hX : IsIntegralGenerator M x P) :
    (minpoly Ω⟮M.t⟯ x).natDegree = Module.finrank Ω⟮M.t⟯ F := by
  have := Module.finite_of_finrank_pos (finrank_pos_of_isIntegralGenerator hX)
  have hx : IsIntegral Ω⟮M.t⟯ x := IsIntegral.of_finite Ω⟮M.t⟯ x
  rw [← IntermediateField.adjoin.finrank hx,
    (IntermediateField.equivOfEq (adjoin_integralGenerator_eq_top hX)).toLinearEquiv.finrank_eq,
    IntermediateField.finrank_top']

theorem linearIndependent_generator_monomials {M : GaussModel b F} {x : F} {P : Polynomial (Polynomial Ω)} (hX : IsIntegralGenerator M x P) (m : ℕ) :
    LinearIndependent Ω fun p : Fin (m + 1) × Fin (Module.finrank Ω⟮M.t⟯ F) =>
      M.t ^ (p.1 : ℕ) * x ^ (p.2 : ℕ) := by
  have hd := natDegree_minpoly_integralGenerator hX
  have hc : LinearIndependent Ω⟮M.t⟯ fun i : Fin (Module.finrank Ω⟮M.t⟯ F) => x ^ (i : ℕ) :=
    (linearIndependent_pow (K := Ω⟮M.t⟯) x).comp (Fin.cast hd.symm) (Fin.cast_injective _)
  have h := linearIndependent_smul (R := Ω) (linearIndependent_pow_of_transcendental₃ M.ff.2.1 m) hc
  convert h using 2 with p
  rw [Algebra.smul_def]
  rfl

end

end PadicSections.G.LocalCurveModels
