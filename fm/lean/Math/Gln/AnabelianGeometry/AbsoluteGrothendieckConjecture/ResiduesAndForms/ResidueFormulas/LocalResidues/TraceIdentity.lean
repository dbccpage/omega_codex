import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.GeometricComponentStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.PrincipalParts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.EmbeddingExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.LinearIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.RelativeAlgebraicClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.GeometricComponents

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem eval_const_mul_of_isHomogeneous {k : Type} [Field k] {n : ℕ} (μ : MvPolynomial (Fin n) k) {m : ℕ}
    (hμ : μ.IsHomogeneous m) (c : k) (q : Fin n → k) :
    eval (fun j => c * q j) μ = c ^ m * eval q μ := by
  conv_lhs => rw [μ.as_sum]
  conv_rhs => rw [μ.as_sum]
  simp only [map_sum, Finset.mul_sum, eval_monomial]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i ∈ s.support, s i = m := by
    have := hμ (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdeg]
  ring

def ratFuncEvalTranscendental₃ (ka Ω : Type) [Field ka] [Field Ω] [Algebra ka Ω] (θ : Ω) (hθ : Transcendental ka θ) :
    RatFunc ka →+* Ω :=
  IsFractionRing.lift (g := (Polynomial.aeval θ : Polynomial ka →ₐ[ka] Ω).toRingHom)
    (transcendental_iff_injective.mp hθ)

theorem ratFuncEvalTranscendental_algebraMap {ka Ω : Type} [Field ka] [Field Ω] [Algebra ka Ω] (θ : Ω)
    (hθ : Transcendental ka θ) (p : Polynomial ka) :
    ratFuncEvalTranscendental₃ ka Ω θ hθ (algebraMap (Polynomial ka) (RatFunc ka) p) = Polynomial.aeval θ p :=
  IsFractionRing.lift_algebraMap _ _

theorem ratFuncEvalTranscendental_C {ka Ω : Type} [Field ka] [Field Ω] [Algebra ka Ω] (θ : Ω)
    (hθ : Transcendental ka θ) (c : ka) :
    ratFuncEvalTranscendental₃ ka Ω θ hθ (RatFunc.C c) = algebraMap ka Ω c := by
  rw [← RatFunc.algebraMap_C, ratFuncEvalTranscendental_algebraMap, Polynomial.aeval_C]

theorem ratFuncEvalTranscendental_X {ka Ω : Type} [Field ka] [Field Ω] [Algebra ka Ω] (θ : Ω)
    (hθ : Transcendental ka θ) : ratFuncEvalTranscendental₃ ka Ω θ hθ RatFunc.X = θ := by
  rw [← RatFunc.algebraMap_X, ratFuncEvalTranscendental_algebraMap, Polynomial.aeval_X]

theorem eq_ratFuncEvalTranscendental {ka Ω : Type} [Field ka] [Field Ω] [Algebra ka Ω] (θ : Ω)
    (hθ : Transcendental ka θ) (j : RatFunc ka →+* Ω) (hC : ∀ c, j (RatFunc.C c) = algebraMap ka Ω c)
    (hXj : j RatFunc.X = θ) (f : RatFunc ka) : j f = ratFuncEvalTranscendental₃ ka Ω θ hθ f := by
  have e : j = ratFuncEvalTranscendental₃ ka Ω θ hθ := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ka)) ?_
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_C, hC, ratFuncEvalTranscendental_C]
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X, hXj, ratFuncEvalTranscendental_X]
  rw [e]

open scoped Classical in
theorem res_polynomial_add_simple_fractions {k₀ : Type} [Field k₀] [CharZero k₀] {ι : Type} [Fintype ι] (t c : ι → k₀)
    (P : Polynomial k₀) (a : k₀) :
    AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (Polynomial.X - Polynomial.C a)
      (algebraMap (Polynomial k₀) (RatFunc k₀) P +
        ∑ q, RatFunc.C (c q) / algebraMap (Polynomial k₀) (RatFunc k₀) (Polynomial.X - Polynomial.C (t q))) =
      ∑ q, if t q = a then c q else 0 := by
  let ρ : RatFunc k₀ →+ k₀ := AddMonoidHom.mk' (AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (Polynomial.X - Polynomial.C a))
    (AbsoluteGrothendieck.ResiduesAndForms.C.Res.principal_res_add (Polynomial.monic_X_sub_C _) (Polynomial.irreducible_X_sub_C _))
  have e : ∀ g, AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (Polynomial.X - Polynomial.C a) g = ρ g := fun _ => rfl
  rw [e, map_add, map_sum]
  simp only [← e, res_X_sub_C_algebraMap_polynomial, res_X_sub_C_simple_pole, zero_add]

section small

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type) [Field HH]
  [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω] [Algebra HH Ω] (k : Type) [Field k] [Algebra k Ω]
  (a : Fin (d + 1))

theorem algebraMap_omitVarAlgClosure_algebraMap (z : k) :
    algebraMap (omitVarAlgClosure K d HH Ω k a) Ω (algebraMap k (omitVarAlgClosure K d HH Ω k a) z) = algebraMap k Ω z :=
  (IsScalarTower.algebraMap_apply k _ Ω z).symm

theorem algebraMap_varInOmitVarAlgClosure (hmem : ∀ l, l ≠ a → algebraMap HH Ω (extensionVar K d HH l) ∈ omitVarAlgClosure K d HH Ω k a)
    (l : Fin (d + 1)) (hl : l ≠ a) :
    algebraMap (omitVarAlgClosure K d HH Ω k a) Ω (varInOmitVarAlgClosure K d HH Ω k a l) = algebraMap HH Ω (extensionVar K d HH l) := by
  unfold varInOmitVarAlgClosure
  rw [dif_pos (hmem l hl)]
  rfl

theorem algebraMap_incidenceParameter (hmem : ∀ l, l ≠ a → algebraMap HH Ω (extensionVar K d HH l) ∈ omitVarAlgClosure K d HH Ω k a)
    (z : Fin (d + 1) → k) :
    algebraMap (omitVarAlgClosure K d HH Ω k a) Ω (incidenceParameter K d HH Ω k a z) =
      -(∑ l ∈ Finset.univ.erase a, algebraMap HH Ω (extensionVar K d HH l) * algebraMap k Ω (z l)) /
        algebraMap k Ω (z a) := by
  unfold incidenceParameter
  rw [map_div₀, map_neg, map_sum, algebraMap_omitVarAlgClosure_algebraMap]
  congr 2
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [map_mul, algebraMap_omitVarAlgClosure_algebraMap, algebraMap_varInOmitVarAlgClosure K d HH Ω k a hmem l (Finset.ne_of_mem_erase hl)]

theorem linear_form_eq_mul_sub_incidenceParameter (hmem : ∀ l, l ≠ a → algebraMap HH Ω (extensionVar K d HH l) ∈ omitVarAlgClosure K d HH Ω k a)
    (z : Fin (d + 1) → k) (hz : z a ≠ 0) :
    ∑ l, algebraMap HH Ω (extensionVar K d HH l) * algebraMap k Ω (z l) =
      algebraMap k Ω (z a) * (algebraMap HH Ω (extensionVar K d HH a) -
        algebraMap (omitVarAlgClosure K d HH Ω k a) Ω (incidenceParameter K d HH Ω k a z)) := by
  have hz' : algebraMap k Ω (z a) ≠ 0 := (map_ne_zero _).2 hz
  rw [algebraMap_incidenceParameter K d HH Ω k a hmem, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  field_simp
  ring

theorem mem_omitVarAlgClosure_of_mem_omitVarsSubfield (hmem : ∀ l, l ≠ a → algebraMap HH Ω (extensionVar K d HH l) ∈ omitVarAlgClosure K d HH Ω k a)
    (hκ : ∀ c0 : K, algebraMap HH Ω (extensionConstHom K d HH c0) ∈ omitVarAlgClosure K d HH Ω k a)
    (c : MvRationalFunctionField K d) (hc : c ∈ omitVarsSubfield K d {a}) :
    algebraMap HH Ω (algebraMap (GaussCompletion K d) HH (toGaussCompletion K d c)) ∈ omitVarAlgClosure K d HH Ω k a := by
  let Φ : MvRationalFunctionField K d →+* Ω := (algebraMap HH Ω).comp ((algebraMap (GaussCompletion K d) HH).comp (toGaussCompletion K d))
  have hle : omitVarsSubfield K d {a} ≤ (omitVarAlgClosure K d HH Ω k a).toSubfield.comap Φ := by
    unfold omitVarsSubfield
    rw [Subfield.closure_le]
    rintro z (⟨c0, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact hκ c0
    · exact hmem l (by simpa using hl)
  exact hle hc

end small

theorem incidenceParameter_eq_iff_areProportional (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω]
    [Algebra HH Ω] (k : Type) [Field k] [Algebra K k] [Algebra k Ω] (hk : Algebra.IsAlgebraic K k)
    (hkΩ : ∀ c0 : K, algebraMap k Ω (algebraMap K k c0) = algebraMap HH Ω (extensionConstHom K d HH c0))
    (a : Fin (d + 1))
    (hmem : ∀ l, l ≠ a → algebraMap HH Ω (extensionVar K d HH l) ∈ omitVarAlgClosure K d HH Ω k a)
    (z q : Fin (d + 1) → k) (hz : z a ≠ 0) (hq : q a ≠ 0) :
    incidenceParameter K d HH Ω k a z = incidenceParameter K d HH Ω k a q ↔ areProportional z q := by
  have hz' : algebraMap k Ω (z a) ≠ 0 := (map_ne_zero _).2 hz
  have hq' : algebraMap k Ω (q a) ≠ 0 := (map_ne_zero _).2 hq
  constructor
  · intro he
    have he' := congrArg (algebraMap (omitVarAlgClosure K d HH Ω k a) Ω) he
    rw [algebraMap_incidenceParameter K d HH Ω k a hmem, algebraMap_incidenceParameter K d HH Ω k a hmem] at he'
    classical
    let cc : Fin (d + 1) → k := fun l => if l = a then 0 else z l / z a - q l / q a
    have hcc : ∑ l, algebraMap k Ω (cc l) * algebraMap HH Ω (extensionVar K d HH l) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have e1 : ∑ l ∈ Finset.univ.erase a, algebraMap k Ω (cc l) * algebraMap HH Ω (extensionVar K d HH l) =
          (∑ l ∈ Finset.univ.erase a, algebraMap HH Ω (extensionVar K d HH l) * algebraMap k Ω (z l)) /
            algebraMap k Ω (z a) -
          (∑ l ∈ Finset.univ.erase a, algebraMap HH Ω (extensionVar K d HH l) * algebraMap k Ω (q l)) /
            algebraMap k Ω (q a) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        simp only [cc, if_neg (Finset.ne_of_mem_erase hl), map_sub, map_div₀]
        ring
      rw [e1]
      simp only [cc, if_pos rfl, map_zero, zero_mul, zero_add]
      linear_combination -he'
    have h0 := t5_lin Ω k hk hkΩ cc hcc
    refine ⟨z a / q a, div_ne_zero hz hq, fun j => ?_⟩
    by_cases hj : j = a
    · subst hj
      field_simp
    · have := congrFun h0 j
      simp only [cc, if_neg hj, Pi.zero_apply, sub_eq_zero] at this
      field_simp at this ⊢
      linear_combination this
  · rintro ⟨c, hc, hzq⟩
    apply (algebraMap (omitVarAlgClosure K d HH Ω k a) Ω).injective
    rw [algebraMap_incidenceParameter K d HH Ω k a hmem, algebraMap_incidenceParameter K d HH Ω k a hmem]
    have hc' : algebraMap k Ω c ≠ 0 := (map_ne_zero _).2 hc
    simp only [hzq, map_mul]
    have e : ∑ l ∈ Finset.univ.erase a, algebraMap HH Ω (extensionVar K d HH l) *
        (algebraMap k Ω c * algebraMap k Ω (q l)) = algebraMap k Ω c *
        ∑ l ∈ Finset.univ.erase a, algebraMap HH Ω (extensionVar K d HH l) * algebraMap k Ω (q l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    field_simp

theorem r3_T3_kappa (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (c : K) :
    algebraMap k Ω (algebraMap K k c) = algebraMap HH Ω (extensionConstHom K d HH c) := by
  rw [← IsScalarTower.algebraMap_apply, hKΩ, hKH]

theorem r3_T3_three (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (a : Fin (d + 1))
    (hmem : ∀ l, l ≠ a → algebraMap HH Ω (extensionVar K d HH l) ∈ omitVarAlgClosure K d HH Ω k a)
    (htr : Transcendental (omitVarAlgClosure K d HH Ω k a) (algebraMap HH Ω (extensionVar K d HH a)))
    (w : Fin (d + 1) → K) (n : ℕ) (μK : MvPolynomial (Fin (d + 1)) K) (hμ : μK.IsHomogeneous n) :
    (∑ y, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u y j)) (μK.map (algebraMap K k)) /
          algebraMap HH Ω (u y a) ^ n *
          algebraMap HH Ω (M y * (∑ j, extensionConstHom K d HH (w j) * u y j) * u y a) -
        ∑ c, algebraMap k Ω (eval (fun j => algebraMap K k (x c j)) (μK.map (algebraMap K k)) /
            algebraMap K k (x c a) ^ n * ∑ j, algebraMap K k (w j) * algebraMap K k (x c j)) /
          (algebraMap HH Ω (extensionVar K d HH a) -
            algebraMap (omitVarAlgClosure K d HH Ω k a) Ω (incidenceParameter K d HH Ω k a (fun j => algebraMap K k (x c j))))) ∈
      (Polynomial.aeval (R := omitVarAlgClosure K d HH Ω k a) (algebraMap HH Ω (extensionVar K d HH a))).range := by
  have hκ := r3_T3_kappa K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk
  have hκr : (algebraMap k Ω).comp (algebraMap K k) = (algebraMap HH Ω).comp (extensionConstHom K d HH) :=
    RingHom.ext hκ
  obtain ⟨P, hPc, -, hP⟩ := residueTraceFormula_holds K hK d HH D' Y u M Γ x h a n μK hμ w
  have hP' := congrArg (algebraMap HH Ω) hP
  set R := (Polynomial.aeval (R := omitVarAlgClosure K d HH Ω k a) (algebraMap HH Ω (extensionVar K d HH a))).range
  have hRHS : algebraMap HH Ω (algebraMap (GaussCompletion K d) HH (toGaussCompletion K d
      (P.eval (algebraMap _ (MvRationalFunctionField K d) (X a : MvPolynomial (Fin (d + 1)) K))))) ∈ R := by
    let Φ : MvRationalFunctionField K d →+* Ω :=
      (algebraMap HH Ω).comp ((algebraMap (GaussCompletion K d) HH).comp (toGaussCompletion K d))
    show Φ (P.eval _) ∈ R
    rw [Polynomial.eval, Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum_range]
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
    · have hm := mem_omitVarAlgClosure_of_mem_omitVarsSubfield K d HH Ω k a hmem (fun c0 => by rw [← hκ]; exact IntermediateField.algebraMap_mem _ _)
        (P.coeff i) (hPc i)
      have e : (Φ.comp (RingHom.id _)) (P.coeff i) =
          algebraMap (omitVarAlgClosure K d HH Ω k a) Ω ⟨_, hm⟩ := rfl
      rw [e]
      exact Subalgebra.algebraMap_mem _ _
    · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
  have hΘ : ∀ c, algebraMap HH Ω (extensionVar K d HH a) -
      algebraMap (omitVarAlgClosure K d HH Ω k a) Ω (incidenceParameter K d HH Ω k a (fun j => algebraMap K k (x c j))) ≠ 0 := by
    intro c h0
    apply htr
    rw [sub_eq_zero.mp h0]
    exact isAlgebraic_algebraMap _
  convert hRHS using 1
  rw [← hP', map_sub, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [eval₂_map, hκr, ← hom_eval₂]
    simp only [map_mul, map_div₀, map_pow]
    ring
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hxa : algebraMap k Ω (algebraMap K k (x c a)) ≠ 0 :=
      (map_ne_zero _).2 ((map_ne_zero _).2 (h.2.2.2.2.2.2.2.2.1 c a))
    have hl := linear_form_eq_mul_sub_incidenceParameter K d HH Ω k a hmem (fun j => algebraMap K k (x c j))
      ((map_ne_zero _).2 (h.2.2.2.2.2.2.2.2.1 c a))
    have e1 : algebraMap HH Ω (algebraMap (GaussCompletion K d) HH
        (∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l)) =
        ∑ l, algebraMap HH Ω (extensionVar K d HH l) * algebraMap k Ω (algebraMap K k (x c l)) := by
      simp only [map_sum, map_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hκ, mul_comm]
      rfl
    have e2 : ∀ z : K, algebraMap HH Ω (algebraMap (GaussCompletion K d) HH (gaussCompletionConst K d z)) =
        algebraMap k Ω (algebraMap K k z) := fun z => (hκ z).symm
    have e3 : eval (fun j => algebraMap K k (x c j)) (μK.map (algebraMap K k)) =
        algebraMap K k (eval (x c) μK) := by
      rw [eval_map, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
      rfl
    rw [map_div₀, map_div₀, e1, hl, e2, e3]
    simp only [map_mul, map_div₀, map_pow, map_sum]
    have := hΘ c
    field_simp

theorem r3_T3_all (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (a : Fin (d + 1))
    (hmem : ∀ l, l ≠ a → algebraMap HH Ω (extensionVar K d HH l) ∈ omitVarAlgClosure K d HH Ω k a)
    (htr : Transcendental (omitVarAlgClosure K d HH Ω k a) (algebraMap HH Ω (extensionVar K d HH a)))
    (w : Fin (d + 1) → K) (n : ℕ) (μ : MvPolynomial (Fin (d + 1)) k) (hμ : μ.IsHomogeneous n) :
    (∑ y, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u y j)) μ /
          algebraMap HH Ω (u y a) ^ n *
          algebraMap HH Ω (M y * (∑ j, extensionConstHom K d HH (w j) * u y j) * u y a) -
        ∑ c, algebraMap k Ω (eval (fun j => algebraMap K k (x c j)) μ /
            algebraMap K k (x c a) ^ n * ∑ j, algebraMap K k (w j) * algebraMap K k (x c j)) /
          (algebraMap HH Ω (extensionVar K d HH a) -
            algebraMap (omitVarAlgClosure K d HH Ω k a) Ω (incidenceParameter K d HH Ω k a (fun j => algebraMap K k (x c j))))) ∈
      (Polynomial.aeval (R := omitVarAlgClosure K d HH Ω k a) (algebraMap HH Ω (extensionVar K d HH a))).range := by
  let Df : MvPolynomial (Fin (d + 1)) k →+ Ω := AddMonoidHom.mk' (fun μ => (∑ y, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u y j)) μ /
          algebraMap HH Ω (u y a) ^ n *
          algebraMap HH Ω (M y * (∑ j, extensionConstHom K d HH (w j) * u y j) * u y a) -
        ∑ c, algebraMap k Ω (eval (fun j => algebraMap K k (x c j)) μ /
            algebraMap K k (x c a) ^ n * ∑ j, algebraMap K k (w j) * algebraMap K k (x c j)) /
          (algebraMap HH Ω (extensionVar K d HH a) -
            algebraMap (omitVarAlgClosure K d HH Ω k a) Ω (incidenceParameter K d HH Ω k a (fun j => algebraMap K k (x c j)))))) (by
    intro μ₁ μ₂
    simp only [eval₂_add, map_add, add_div, add_mul, Finset.sum_add_distrib]
    ring)
  show Df μ ∈ _
  rw [μ.as_sum, map_sum]
  refine Subalgebra.sum_mem _ fun s hs => ?_
  have hs' : (monomial s (1 : K)).IsHomogeneous n := by
    intro e he
    rw [coeff_monomial] at he
    split_ifs at he with hse
    · subst hse; exact hμ (mem_support_iff.mp hs)
    · exact absurd rfl he
  have h3 := r3_T3_three K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk a hmem htr w n _ hs'
  rw [map_monomial, map_one] at h3
  have e : Df (monomial s (coeff s μ)) = algebraMap (omitVarAlgClosure K d HH Ω k a) Ω
      (algebraMap k (omitVarAlgClosure K d HH Ω k a) (coeff s μ)) * (∑ y, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u y j)) (monomial s 1) /
          algebraMap HH Ω (u y a) ^ n *
          algebraMap HH Ω (M y * (∑ j, extensionConstHom K d HH (w j) * u y j) * u y a) -
        ∑ c, algebraMap k Ω (eval (fun j => algebraMap K k (x c j)) (monomial s 1) /
            algebraMap K k (x c a) ^ n * ∑ j, algebraMap K k (w j) * algebraMap K k (x c j)) /
          (algebraMap HH Ω (extensionVar K d HH a) -
            algebraMap (omitVarAlgClosure K d HH Ω k a) Ω (incidenceParameter K d HH Ω k a (fun j => algebraMap K k (x c j))))) := by
    rw [algebraMap_omitVarAlgClosure_algebraMap]
    simp only [Df, AddMonoidHom.mk'_apply, eval₂_monomial, eval_monomial, map_one, one_mul]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun y _ => by simp only [map_mul]; ring
    · exact Finset.sum_congr rfl fun c _ => by simp only [map_mul, map_div₀, map_pow]; ring
  rw [e]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) h3

theorem sameVanishingIdeal_of_intermediateField {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (S : IntermediateField k Ω) {n : ℕ}
    (v v' : Fin n → Ω) (hs : sameVanishingIdeal S v v') : sameVanishingIdeal k v v' := by
  intro P
  have := hs (P.map (algebraMap k S))
  rwa [eval₂_map, eval₂_map, ← IsScalarTower.algebraMap_eq] at this

open scoped Classical in
theorem incidenceTraceIdentity_of_closure_of_baseChange (hKA : omitVarAlgClosureProperties) (hgeo : sameComponentBaseChange) : incidenceTraceIdentity := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x h _ hKH Ω _ _ _ _ hKΩ k _ _ _ _ _ hk N yr hyr w q a
    hqa n μ hμ _ _ _ hX
  obtain ⟨hmem, -, htr⟩ := hKA K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk a
  have hκ := r3_T3_kappa K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk
  let ev := ratFuncEvalTranscendental₃ (omitVarAlgClosure K d HH Ω k a) Ω _ htr
  have hev : ∀ r (f : RatFunc (omitVarAlgClosure K d HH Ω k a)),
      ((algebraMap (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a)
        (Set.range fun j => algebraMap HH Ω (u (yr r) j))) f : _) : Ω) = ev f := by
    intro r f
    refine eq_ratFuncEvalTranscendental _ htr ((IntermediateField.val _).toRingHom.comp
      (algebraMap (RatFunc (omitVarAlgClosure K d HH Ω k a)) _)) (fun c => ?_) (hX r) f
    rw [RingHom.comp_apply, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    rfl
  let cmap : K →+* omitVarAlgClosure K d HH Ω k a := (algebraMap k (omitVarAlgClosure K d HH Ω k a)).comp (algebraMap K k)
  have hc : ∀ c0, algebraMap (omitVarAlgClosure K d HH Ω k a) Ω (cmap c0) = algebraMap HH Ω (extensionConstHom K d HH c0) :=
    fun c0 => by rw [RingHom.comp_apply, algebraMap_omitVarAlgClosure_algebraMap, hκ]
  have hth := algebraMap_varInOmitVarAlgClosure K d HH Ω k a hmem
  have htrace : ∀ r, ev (Algebra.trace (RatFunc (omitVarAlgClosure K d HH Ω k a)) _
      (scaledFormCoeffInComponentField K d HH u M Ω k a w (yr r) μ (X a ^ n))) =
      ∑ y' ∈ Finset.univ.filter (fun y' => sameVanishingIdeal (omitVarAlgClosure K d HH Ω k a)
          (fun j => algebraMap HH Ω (u (yr r) j)) (fun j => algebraMap HH Ω (u y' j))),
        aeval (fun j => algebraMap HH Ω (u y' j)) (μ.map (algebraMap k (omitVarAlgClosure K d HH Ω k a))) /
          aeval (fun j => algebraMap HH Ω (u y' j))
            ((X a ^ n : MvPolynomial (Fin (d + 1)) k).map (algebraMap k (omitVarAlgClosure K d HH Ω k a))) *
          algebraMap HH Ω (M y' * (∑ j, extensionConstHom K d HH (w j) * u y' j) * u y' a) := by
    intro r
    rw [← hev r]
    let σ : Y → (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a)
        (Set.range fun j => algebraMap HH Ω (u (yr r) j)) →ₐ[omitVarAlgClosure K d HH Ω k a] Ω) := fun y' =>
      if hs : sameVanishingIdeal (omitVarAlgClosure K d HH Ω k a) (fun j => algebraMap HH Ω (u (yr r) j))
          (fun j => algebraMap HH Ω (u y' j)) then
        Classical.choose (componentEmbeddingsVisiblePoints_thm hK h Ω (omitVarAlgClosure K d HH Ω k a) (yr r) y' hs)
      else IntermediateField.val _
    have hσ : ∀ y', sameVanishingIdeal (omitVarAlgClosure K d HH Ω k a) (fun j => algebraMap HH Ω (u (yr r) j))
        (fun j => algebraMap HH Ω (u y' j)) → ∀ j,
        σ y' ⟨algebraMap HH Ω (u (yr r) j), IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ =
          algebraMap HH Ω (u y' j) := by
      intro y' hs j
      simp only [σ, dif_pos hs]
      exact Classical.choose_spec (componentEmbeddingsVisiblePoints_thm hK h Ω (omitVarAlgClosure K d HH Ω k a) (yr r) y' hs) j
    have hg := Classical.epsilon_spec (t3g_coef hK h Ω (omitVarAlgClosure K d HH Ω k a) a cmap hc
      (varInOmitVarAlgClosure K d HH Ω k a) hth (yr r) w)
    exact r3l_comp hK h Ω (omitVarAlgClosure K d HH Ω k a) a cmap hc (varInOmitVarAlgClosure K d HH Ω k a) hth htr (yr r)
      (hX r) σ hσ w (formCoeffInComponentField K d HH u M Ω k a w (yr r)) hg _ _
  have hyr' : ∀ y, ∃! r, sameVanishingIdeal (omitVarAlgClosure K d HH Ω k a) (fun j => algebraMap HH Ω (u y j))
      (fun j => algebraMap HH Ω (u (yr r) j)) := by
    intro y
    obtain ⟨r, hr, hu⟩ := hyr y
    exact ⟨r, hgeo K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk a y (yr r) hr,
      fun r' hr' => hu r' (sameVanishingIdeal_of_intermediateField _ _ _ hr')⟩
  have hsum : ev (∑ r, Algebra.trace (RatFunc (omitVarAlgClosure K d HH Ω k a)) _
      (scaledFormCoeffInComponentField K d HH u M Ω k a w (yr r) μ (X a ^ n))) =
      ∑ y, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u y j)) μ /
          algebraMap HH Ω (u y a) ^ n *
          algebraMap HH Ω (M y * (∑ j, extensionConstHom K d HH (w j) * u y j) * u y a) := by
    rw [map_sum, Finset.sum_congr rfl fun r _ => htrace r]
    rw [r3l_sum (omitVarAlgClosure K d HH Ω k a) Ω (fun y j => algebraMap HH Ω (u y j)) yr hyr']
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [aeval_map_algebraMap, aeval_map_algebraMap, aeval_def, map_pow, aeval_X]
  obtain ⟨p, hp⟩ := r3_T3_all K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk a hmem htr w n μ hμ
  have hT : ∑ r, Algebra.trace (RatFunc (omitVarAlgClosure K d HH Ω k a)) _
      (scaledFormCoeffInComponentField K d HH u M Ω k a w (yr r) μ (X a ^ n)) =
      algebraMap (Polynomial (omitVarAlgClosure K d HH Ω k a)) (RatFunc (omitVarAlgClosure K d HH Ω k a)) p +
        ∑ c, RatFunc.C (algebraMap k (omitVarAlgClosure K d HH Ω k a)
            (eval (fun j => algebraMap K k (x c j)) μ / algebraMap K k (x c a) ^ n *
              ∑ j, algebraMap K k (w j) * algebraMap K k (x c j))) /
          algebraMap (Polynomial (omitVarAlgClosure K d HH Ω k a)) (RatFunc (omitVarAlgClosure K d HH Ω k a))
            (Polynomial.X - Polynomial.C (incidenceParameter K d HH Ω k a (fun j => algebraMap K k (x c j)))) := by
    apply ev.injective
    rw [hsum, map_add, map_sum, ratFuncEvalTranscendental_algebraMap]
    simp only [ev, map_div₀, ratFuncEvalTranscendental_C, ratFuncEvalTranscendental_algebraMap, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      algebraMap_omitVarAlgClosure_algebraMap]
    linear_combination -hp
  rw [hT, res_polynomial_add_simple_fractions, map_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hxa : algebraMap K k (x c a) ≠ 0 := (map_ne_zero _).2 (h.2.2.2.2.2.2.2.2.1 c a)
  have hteq := incidenceParameter_eq_iff_areProportional K d HH Ω k hk (fun c0 => by rw [hκ]) a hmem
    (fun j => algebraMap K k (x c j)) q hxa hqa
  by_cases hpc : areProportional (fun j => algebraMap K k (x c j)) q
  · rw [if_pos (hteq.mpr hpc), if_pos hpc, ← map_mul]
    congr 1
    obtain ⟨l, hl, hxq⟩ := hpc
    have hev' : eval (fun j => algebraMap K k (x c j)) μ = l ^ n * eval q μ := by
      rw [show (fun j => algebraMap K k (x c j)) = fun j => l * q j from funext hxq]
      exact eval_const_mul_of_isHomogeneous μ hμ l q
    have hxa' : algebraMap K k (x c a) = l * q a := hxq a
    rw [hev', hxa', eval_pow, eval_X]
    field_simp
    ring
  · rw [if_neg (fun he => hpc (hteq.mp he)), if_neg hpc, map_zero, mul_zero]

theorem incidenceTraceIdentity_of_sameComponentBaseChange (hgeo : sameComponentBaseChange) : incidenceTraceIdentity := incidenceTraceIdentity_of_closure_of_baseChange omitVarAlgClosureProperties_holds hgeo

theorem incidenceTraceIdentity_holds : incidenceTraceIdentity := incidenceTraceIdentity_of_sameComponentBaseChange r3_geo_thm

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
