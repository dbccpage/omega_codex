import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.PlacesComparisonStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.RelativeAlgebraicClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.RationalPointResidues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.MomentsPart02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Derivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Basic

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem derivation_eval2_eq_eval2_pderiv₂ {σ K B R0 : Type} [DecidableEq σ] [CommRing K] [CommRing B] [CommSemiring R0]
    [Algebra R0 B] (D : Derivation R0 B B) (c : K →+* B) (v : σ → B) (a : σ)
    (hc : ∀ r, D (c r) = 0) (hv : ∀ l, D (v l) = eval₂ c v (pderiv a (X l : MvPolynomial σ K)))
    (P : MvPolynomial σ K) : D (eval₂ c v P) = eval₂ c v (pderiv a P) := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [eval₂_C, hc, pderiv_C, eval₂_zero]
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, map_add, eval₂_add]
  | mul_X p n hp =>
    rw [eval₂_mul, eval₂_X, Derivation.leibniz, hp, hv, Derivation.leibniz, eval₂_add,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, eval₂_mul, eval₂_mul, eval₂_X]

theorem derivation_polynomial_eval2 {A B R0 : Type} [CommRing A] [CommRing B] [CommSemiring R0] [Algebra R0 B]
    (D : Derivation R0 B B) (φ : A →+* B) (δ : A →+ A) (hφ : ∀ c, D (φ c) = φ (δ c)) (s : B)
    (Q : Polynomial A) :
    D (Q.eval₂ φ s) = Q.sum (fun n c => φ (δ c) * s ^ n) +
      (Polynomial.derivative Q).eval₂ φ s * D s := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.sum_add_index,
      Polynomial.derivative_add, Polynomial.eval₂_add]
    · ring
    · intro n; simp
    · intro n c1 c2; rw [map_add, map_add, add_mul]
  | monomial n c =>
    rw [Polynomial.eval₂_monomial, Derivation.leibniz, hφ, Derivation.leibniz_pow,
      Polynomial.sum_monomial_index, Polynomial.derivative_monomial, Polynomial.eval₂_monomial]
    · simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
      ring
    · simp

theorem derivation_root_eq_of_compatible {A HH E Ω R0 : Type} [CommRing A] [Field HH] [CharZero HH] [CommRing E]
    [Field Ω] [CommSemiring R0] [Algebra R0 E] [Algebra HH Ω] (ι : E →+* Ω)
    (hι : Function.Injective ι) (DH : Derivation ℤ HH HH) (DE : Derivation R0 E E) (δ : A →+ A)
    (φH : A →+* HH) (φE : A →+* E) (hH : ∀ c, DH (φH c) = φH (δ c))
    (hE : ∀ c, DE (φE c) = φE (δ c)) (hcomp : ι.comp φE = (algebraMap HH Ω).comp φH)
    (s : HH) (sE : E) (hs : ι sE = algebraMap HH Ω s)
    (halg : ∃ Q : Polynomial A, Q.map φH ≠ 0 ∧ (Q.map φH).eval s = 0) :
    ι (DE sE) = algebraMap HH Ω (DH s) := by
  classical
  have hex : ∃ n, ∃ Q : Polynomial A, Q.map φH ≠ 0 ∧ (Q.map φH).eval s = 0 ∧
      (Q.map φH).natDegree = n := by
    obtain ⟨Q, h1, h2⟩ := halg
    exact ⟨_, Q, h1, h2, rfl⟩
  obtain ⟨Q, hQ0, hQs, hQn⟩ := Nat.find_spec hex
  have hmin : ∀ Q' : Polynomial A, Q'.map φH ≠ 0 → (Q'.map φH).eval s = 0 →
      Nat.find hex ≤ (Q'.map φH).natDegree := fun Q' h1 h2 => Nat.find_min' hex ⟨Q', h1, h2, rfl⟩
  have hder : ((Polynomial.derivative Q).map φH).eval s ≠ 0 := by
    intro h0
    rw [← Polynomial.derivative_map] at h0
    by_cases hd : Polynomial.derivative (Q.map φH) = 0
    · have h1 := Polynomial.natDegree_eq_zero_of_derivative_eq_zero hd
      rw [Polynomial.eq_C_of_natDegree_eq_zero h1] at hQs hQ0
      rw [Polynomial.eval_C] at hQs
      rw [hQs, Polynomial.C_0] at hQ0
      exact hQ0 rfl
    · have hne : (Q.map φH).natDegree ≠ 0 := fun h1 =>
        hd (by rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.derivative_C])
      have hlt := Polynomial.natDegree_derivative_lt hne
      have h2 := hmin (Polynomial.derivative Q) (by rw [← Polynomial.derivative_map]; exact hd)
        (by rw [← Polynomial.derivative_map]; exact h0)
      rw [← Polynomial.derivative_map] at h2
      omega
  have hc' : ∀ c, ι (φE c) = algebraMap HH Ω (φH c) := fun c => by
    rw [← RingHom.comp_apply, hcomp, RingHom.comp_apply]
  have e1 := derivation_polynomial_eval2 DH φH δ hH s Q
  rw [← Polynomial.eval_map, hQs, map_zero] at e1
  have hzE : Q.eval₂ φE sE = 0 := by
    apply hι
    rw [Polynomial.hom_eval₂, hcomp, hs, ← Polynomial.hom_eval₂, ← Polynomial.eval_map, hQs,
      map_zero, map_zero]
  have e2 := derivation_polynomial_eval2 DE φE δ hE sE Q
  rw [hzE, map_zero] at e2
  have hsum : ι (Q.sum fun n c => φE (δ c) * sE ^ n) =
      algebraMap HH Ω (Q.sum fun n c => φH (δ c) * s ^ n) := by
    simp only [Polynomial.sum, map_sum, map_mul, map_pow, hs, hc']
  have hdE : ι ((Polynomial.derivative Q).eval₂ φE sE) =
      algebraMap HH Ω ((Polynomial.derivative Q).eval₂ φH s) := by
    rw [Polynomial.hom_eval₂, hcomp, hs, ← Polynomial.hom_eval₂]
  have hPd : algebraMap HH Ω ((Polynomial.derivative Q).eval₂ φH s) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap HH Ω).injective, ← Polynomial.eval_map]
    exact hder
  have e1' := congrArg (algebraMap HH Ω) e1
  have e2' := congrArg ι e2
  rw [map_zero, map_add, map_mul] at e1' e2'
  rw [hsum, hdE] at e2'
  apply mul_left_cancel₀ hPd
  linear_combination e1' - e2'

theorem derivationOnCoordinates_holds : derivationOnCoordinates := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x h _ hKH Ω _ _ _ _ hKΩ k _ _ _ _ _ hk a y _ _ _
    hX j
  classical
  have : CharZero HH := charZero_of_injective_algebraMap (algebraMap K HH).injective
  let ka := omitVarAlgClosure K d HH Ω k a
  let E := IntermediateField.adjoin ka (Set.range fun j => algebraMap HH Ω (u y j))
  let φH : MvPolynomial (Fin (d + 1)) K →+* HH := eval₂Hom (extensionConstHom K d HH) (extensionVar K d HH)
  let θE : Fin (d + 1) → E := fun l => if hl : l = a then algebraMap (RatFunc ka) E RatFunc.X
    else algebraMap ka E ⟨_, var_mem_omitVarAlgClosure K d HH Ω k a l hl⟩
  let cE : K →+* E := (algebraMap ka E).comp ((algebraMap k ka).comp (algebraMap K k))
  let φE : MvPolynomial (Fin (d + 1)) K →+* E := eval₂Hom cE θE
  let ι : E →+* Ω := (IntermediateField.val E).toRingHom
  have hι : Function.Injective ι := Subtype.val_injective
  have hcomp : ι.comp φE = (algebraMap HH Ω).comp φH := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, φE, φH, coe_eval₂Hom, eval₂_C]
      show algebraMap k Ω (algebraMap K k c) = algebraMap HH Ω (extensionConstHom K d HH c)
      rw [← IsScalarTower.algebraMap_apply, hKΩ, hKH]
    · intro l
      simp only [RingHom.comp_apply, φE, φH, coe_eval₂Hom, eval₂_X]
      show ((θE l : E) : Ω) = algebraMap HH Ω (extensionVar K d HH l)
      by_cases hl : l = a
      · subst hl
        simp only [θE, dif_pos rfl]
        exact hX
      · simp only [θE, dif_neg hl]
        rfl
  have hH : ∀ c, D' a (φH c) = φH (pderiv a c) := by
    intro c
    apply derivation_eval2_eq_eval2_pderiv₂
    · intro r
      show D' a (algebraMap (GaussCompletion K d) HH (gaussCompletionConst K d r)) = 0
      rw [h.1, gaussCompletionPderiv_κ, map_zero]
    · intro l
      show D' a (algebraMap (GaussCompletion K d) HH (gaussCompletionVar K d l)) = _
      rw [h.1, gaussCompletionPderiv_th, pderiv_X, Pi.single_apply]
      by_cases hl : l = a
      · rw [if_pos hl, if_pos hl, map_one, eval₂_one]
      · rw [if_neg hl, if_neg hl, map_zero, eval₂_zero]
  have hE : ∀ c, AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx ka E (φE c) = φE (pderiv a c) := by
    intro c
    apply derivation_eval2_eq_eval2_pderiv₂
    · intro r
      exact Derivation.map_algebraMap _ _
    · intro l
      rw [pderiv_X, Pi.single_apply]
      by_cases hl : l = a
      · subst hl
        rw [if_pos rfl, eval₂_one]
        simp only [θE, dif_pos rfl]
        rw [AbsoluteGrothendieck.ResiduesAndForms.C.Res.extendsRatFuncDeriv_dx RatFunc.X, ← RatFunc.algebraMap_X, AbsoluteGrothendieck.ResiduesAndForms.C.Res.ratDeriv_algebraMap_thm,
          Polynomial.derivative_X, map_one, map_one]
      · rw [if_neg hl, eval₂_zero]
        simp only [θE, dif_neg hl]
        exact Derivation.map_algebraMap _ _
  have halg : ∃ Q : Polynomial (MvPolynomial (Fin (d + 1)) K), Q.map φH ≠ 0 ∧
      (Q.map φH).eval (u y j) = 0 := by
    obtain ⟨p, hp0, hp⟩ := gaussCompletionMoments_lemma3 hK D' u M x (isMomentData_of_isHyperplaneMomentData h) y j
    have key : φH = (ratFuncToExtension K d HH).comp (algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [φH, coe_eval₂Hom, eval₂_C, RingHom.coe_comp, Function.comp_apply, extensionConstHom,
          gaussCompletionConst, ratFuncToExtension]
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d),
          MvPolynomial.algebraMap_eq]
      · intro l
        simp only [φH, coe_eval₂Hom, eval₂_X, RingHom.coe_comp, Function.comp_apply, ratFuncToExtension,
          extensionVar, gaussCompletionVar]
    have hinj : Function.Injective φH := by
      rw [key]
      exact (ratFuncToExtension K d HH).injective.comp (IsFractionRing.injective _ _)
    obtain ⟨b, -, hb⟩ := IsLocalization.integerNormalization_spec
      (nonZeroDivisors (MvPolynomial (Fin (d + 1)) K)) p
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin (d + 1)) K)) p,
      (Polynomial.map_ne_zero_iff hinj).mpr
        (fun e => hp0 ((IsFractionRing.integerNormalization_eq_zero_iff).mp e)), ?_⟩
    rw [key, ← Polynomial.map_map, hb, Algebra.smul_def, Polynomial.algebraMap_apply,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, hp, mul_zero]
  let δ : MvPolynomial (Fin (d + 1)) K →+ MvPolynomial (Fin (d + 1)) K :=
    (pderiv a).toLinearMap.toAddMonoidHom
  have hδ : ∀ c, δ c = pderiv a c := fun c => rfl
  have hH' : ∀ c, D' a (φH c) = φH (δ c) := fun c => by rw [hδ]; exact hH c
  have hE' : ∀ c, AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx ka E (φE c) = φE (δ c) := fun c => by rw [hδ]; exact hE c
  let sE : E := ⟨algebraMap HH Ω (u y j), IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hs : ι sE = algebraMap HH Ω (u y j) := rfl
  have key := derivation_root_eq_of_compatible ι hι (D' a) (AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx ka E) δ φH φE hH' hE' hcomp (u y j) sE hs
    halg
  exact key

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
