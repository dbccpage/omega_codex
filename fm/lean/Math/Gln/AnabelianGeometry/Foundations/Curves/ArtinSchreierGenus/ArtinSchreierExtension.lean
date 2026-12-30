import Mathlib
noncomputable section
open Classical Polynomial
namespace PadicSections.G.ArtinSchreierAlgebraic

theorem as_alg {p : ℕ} [hp : Fact p.Prime] {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [CharP F p]
    (f : F) (z : Ω) (hz : z ^ p - z = algebraMap F Ω f) :
    FiniteDimensional F (IntermediateField.adjoin F ({z} : Set Ω)) ∧
    Algebra.IsSeparable F (IntermediateField.adjoin F ({z} : Set Ω)) ∧
    Module.finrank F (IntermediateField.adjoin F ({z} : Set Ω)) ≤ p ∧
    (Module.finrank F (IntermediateField.adjoin F ({z} : Set Ω)) = p →
      ∃ γ : IntermediateField.adjoin F ({z} : Set Ω) ≃ₐ[F] IntermediateField.adjoin F ({z} : Set Ω),
        γ (IntermediateField.AdjoinSimple.gen F z) = IntermediateField.AdjoinSimple.gen F z + 1 ∧
        ∀ y, (γ ^ p) y = y) := by
  set P : F[X] := Polynomial.X ^ p - (Polynomial.X + C f) with hPdef
  have hp1 : 1 < p := hp.out.one_lt
  have hPm : P.Monic := by
    apply monic_X_pow_sub; rw [degree_X_add_C]; exact_mod_cast hp1
  have hP0 : P ≠ 0 := hPm.ne_zero
  have hPdeg : P.natDegree = p := by
    rw [hPdef, natDegree_sub_eq_left_of_natDegree_lt] <;> simp [natDegree_X_add_C, hp1]
  have hPz : aeval z P = 0 := by
    simp only [hPdef, map_sub, map_pow, aeval_X, map_add, aeval_C]; rw [← hz]; ring
  have hint : IsIntegral F z := ⟨P, hPm, by rw [← aeval_def]; exact hPz⟩
  have hdvd := minpoly.dvd F z hPz
  have hPsep : P.Separable := by
    have hd : derivative P = -1 := by
      simp [hPdef, derivative_X_pow, CharP.cast_eq_zero F p]
    rw [separable_def, hd]; exact isCoprime_one_right.neg_right
  have hfr := IntermediateField.adjoin.finrank hint
  refine ⟨IntermediateField.adjoin.finiteDimensional hint,
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F Ω).2 (hPsep.of_dvd hdvd),
    by rw [hfr, ← hPdeg]; exact natDegree_le_of_dvd hdvd hP0, fun hdeg => ?_⟩
  set E := IntermediateField.adjoin F ({z} : Set Ω)
  have : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hint
  have hmin : minpoly F z = P := eq_of_dvd_of_natDegree_le_of_leadingCoeff hdvd
    (by rw [hPdeg, ← hfr, hdeg]) (by rw [(minpoly.monic hint).leadingCoeff, hPm.leadingCoeff])
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  set g := IntermediateField.AdjoinSimple.gen F z
  have hzE : g ^ p - g = algebraMap F E f := by
    apply Subtype.ext
    simp [g, hz]
  have hroot : g + 1 ∈ (minpoly F z).aroots E := by
    rw [mem_aroots]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    rw [hmin]
    simp only [hPdef, map_sub, map_pow, aeval_X, map_add, aeval_C]
    rw [add_pow_char, one_pow, ← hzE]; ring
  let φ : E →ₐ[F] E := (IntermediateField.algHomAdjoinIntegralEquiv F (K := E) hint).symm ⟨g + 1, hroot⟩
  have hφ : φ g = g + 1 := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen F hint _
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  let γ : E ≃ₐ[F] E := AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ)
  have hγ : γ g = g + 1 := hφ
  have hpow : ∀ m : ℕ, (γ ^ m) g = g + m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, map_natCast, hγ]; push_cast; ring
  have hext : ((γ ^ p : E ≃ₐ[F] E) : E →ₐ[F] E) = AlgHom.id F E := by
    apply IntermediateField.adjoin_algHom_ext
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    show (γ ^ p) g = g
    rw [hpow, CharP.cast_eq_zero, add_zero]
  refine ⟨γ, hγ, fun y => ?_⟩
  exact DFunLike.congr_fun hext y

end PadicSections.G.ArtinSchreierAlgebraic
