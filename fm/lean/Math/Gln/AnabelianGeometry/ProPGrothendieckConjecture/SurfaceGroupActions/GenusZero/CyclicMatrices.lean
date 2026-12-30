import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Arcs.KernelRank

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix Submodule ProPGrothendieck.SurfaceGroupOuterActions.B
open Polynomial
variable {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] {Y : Matrix n n A}
theorem hasIndependentPowers_iff_aeval : HasIndependentPowers Y ↔ ∀ q : A[X], q.natDegree < Fintype.card n → aeval Y q = 0 → q = 0 := by
  classical
  refine Fintype.linearIndependent_iff.trans ⟨fun h q d z => leadingCoeff_eq_zero.1 (h (q.coeff ·) (by rwa [aeval_eq_sum_range' d, Finset.sum_range] at z) ⟨_, d⟩),
    fun h g z m => congrFun ((injective_ofFn _) ((h (ofFn _ g) (ofFn_natDegree_lt m.pos _) ?_).trans (ofFn_zero _).symm)) m⟩
  simpa only [ofFn_eq_sum_monomial, map_sum, aeval_monomial, Algebra.smul_def] using z
theorem hasIndependentPowers_iff_exists_minor_ne_zero [IsDomain A] : HasIndependentPowers Y ↔ ∃ s : _ → n × n, (of fun k j : Fin (Fintype.card n) => (Y ^ (j : ℕ)) (s k).1 (s k).2).det ≠ 0 :=
  ((LinearEquiv.curry A A n n).symm.toLinearMap.linearIndependent_iff (LinearEquiv.ker _)).symm.trans gc_minor
theorem det_powers_minor_map {K : Type} [CommRing K] (φ : A →+* K) (s : _ → n × n) : (of fun k j : Fin (Fintype.card n) => (Y.map φ ^ (j : ℕ)) (s k).1 (s k).2).det =
    φ (of fun k j : Fin (Fintype.card n) => (Y ^ (j : ℕ)) (s k).1 (s k).2).det := by
  simp only [φ.map_det, ← Matrix.map_pow]; rfl
theorem exists_sum_smul_pow_eq_of_commute {K : Type} [Field K] {Y Z : Matrix n n K} (h : HasIndependentPowers Y) (c : Commute Z Y) : ∃ g : Fin (Fintype.card n) → K, ∑ m, g m • Y ^ (m : ℕ) = Z := by
  obtain ⟨v, e⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator (R := K[X]) (M := Module.AEval' (toLinAlgEquiv' Y))
  rw [Module.AEval.annihilator_eq_ker_aeval] at e
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  have a : ∀ g : Fin (Fintype.card n) → K, aeval (toLinAlgEquiv' Y) (∑ m, monomial m.1 (g m)) = toLinAlgEquiv' (∑ m, g m • Y ^ (m : ℕ)) := fun g => by
    simp only [map_sum, aeval_monomial, ← Algebra.smul_def, map_smul, map_pow]
  have s := LinearIndependent.span_eq_top_of_card_eq_finrank' (K := K) (b := fun m : Fin (Fintype.card n) => (Y ^ (m : ℕ)) *ᵥ v) (Fintype.linearIndependent_iff.2 fun g z =>
    Fintype.linearIndependent_iff.1 h g (toLinAlgEquiv'.map_eq_zero_iff.1 ((a g).symm.trans (e.le (show aeval (toLinAlgEquiv' Y) _ v = 0 by simpa only [LinearMap.id_apply, a, toLinAlgEquiv'_apply, sum_mulVec, smul_mulVec] using z))))) (by simp)
  obtain ⟨g, x⟩ := (mem_span_range_iff_exists_fun K).1 (s.ge (mem_top (x := Z *ᵥ v)))
  refine ⟨g, toLin'.injective (LinearMap.ext_on_range s fun m => ?_)⟩
  rw [toLin'_apply, toLin'_apply, mulVec_mulVec, mulVec_mulVec, (c.pow_right _).eq, (Commute.sum_left _ _ _ fun i _ => (Commute.pow_pow_self Y _ _).smul_left _).eq, ← mulVec_mulVec, ← mulVec_mulVec, ← x]
  simp only [sum_mulVec, smul_mulVec]
theorem genusZero_CY_holds : RegularMatrixCommutant := fun A n _ _ _ _ Y => by
  refine ⟨fun h => ?_, fun K _ _ φ h => let ⟨s, d⟩ := hasIndependentPowers_iff_exists_minor_ne_zero.1 h; hasIndependentPowers_iff_exists_minor_ne_zero.2 ⟨s, fun z => d (by rw [det_powers_minor_map, z, map_zero])⟩⟩
  obtain ⟨s, d⟩ := hasIndependentPowers_iff_exists_minor_ne_zero.1 h
  have m : ∀ (K : Type) [CommRing K] [IsDomain K] (φ : A →+* K), φ _ ≠ 0 → HasIndependentPowers (Y.map φ) := fun K _ _ φ z => hasIndependentPowers_iff_exists_minor_ne_zero.2 ⟨s, (det_powers_minor_map φ s).trans_ne z⟩
  refine ⟨fun Z c => ?_, fun a b z => hasIndependentPowers_iff_aeval.2 fun q l e => ?_, fun Z e => ?_, _, d, m⟩
  · let f := algebraMap A (FractionRing A)
    have j := IsFractionRing.injective A (FractionRing A)
    obtain ⟨g, x⟩ := exists_sum_smul_pow_eq_of_commute (m _ f ((map_ne_zero_iff f j).2 d)) (Commute.map c f.mapMatrix)
    obtain ⟨t, y⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) g
    choose η y using y
    simp only [Algebra.smul_def] at y
    refine ⟨t, nonZeroDivisors.coe_ne_zero t, ?_⟩
    convert sum_mem fun i (_ : i ∈ Finset.univ) => smul_mem (span A (Set.range fun m : ℕ => Y ^ m)) (η i) (subset_span ⟨i, rfl⟩)
    ext k l
    have := congrArg (f t * · k l) x.symm
    exact j (by simpa [Matrix.sum_apply, y, ← Matrix.map_pow, Finset.mul_sum, mul_assoc] using this)
  · have r := natDegree_linear (b := a) z
    refine (comp_eq_zero_iff.1 (hasIndependentPowers_iff_aeval.1 h (q.comp (C b * X + C a)) (by rwa [natDegree_comp, r, mul_one]) ?_)).resolve_right fun x => by rw [x.2] at r; simp at r
    simpa [aeval_comp, Algebra.smul_def, add_comm] using e
  · refine .of_comp (LinearMap.mulRight A (Y ^ (Fintype.card n - 1))) ((congrArg (LinearIndependent A ·) (funext fun i => ?_)).mpr (h.comp _ Fin.rev_injective))
    have : Fintype.card n - 1 = i + i.rev := by have := i.2; rw [Fin.val_rev]; omega
    simp only [Function.comp, LinearMap.mulRight_apply]
    rw [this, pow_add, ← mul_assoc, pow_mul_pow_eq_one _ e, one_mul]
end ProPGrothendieck.SurfaceGroupOuterActions.K
