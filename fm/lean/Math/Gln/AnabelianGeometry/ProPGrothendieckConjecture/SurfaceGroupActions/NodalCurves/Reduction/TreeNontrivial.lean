import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.Norm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.DiscTree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ConstantReduction

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Classical
theorem exists_valuationSubring_residueChar_zero {K : Type} [Field K] (φ : ℚ[X] →+* K) (hφ : Function.Injective φ) :
    ∃ (O : ValuationSubring K) (x : K), x ≠ 0 ∧ O.valuation x < 1 ∧ ∀ n : ℕ, (n : K)⁻¹ ∈ O := by
  have hI : Ideal.span {φ.rangeRestrict X} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨⟨_, p, rfl⟩, hp⟩ := hu.exists_right_inv
    have : φ (X * p) = φ 1 := by rw [map_mul, map_one]; exact congrArg Subtype.val hp
    simpa using congrArg (eval 0) (hφ this)
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨O, φ X, fun e => X_ne_zero (hφ (e.trans φ.map_zero.symm)),
    O.mem_nonunits_iff.1 (h2 ⟨_, Ideal.subset_span rfl, rfl⟩), fun n => h1 ⟨C (n : ℚ)⁻¹, ?_⟩⟩
  have := map_inv₀ (φ.comp C) (n : ℚ)
  rwa [map_natCast] at this
theorem isResidueMap_residue {K : Type} [Field K] (O : ValuationSubring K) :
    IsResidueMap₂ O fun a => if h : a ∈ O then IsLocalRing.residue O ⟨a, h⟩ else 0 where
  add a ha b hb := by rw [dif_pos ha, dif_pos hb, dif_pos (add_mem ha hb), ← map_add]; rfl
  mul a ha b hb := by rw [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb), ← map_mul]; rfl
  ker a ha := by rw [dif_pos ha, IsLocalRing.residue_eq_zero_iff]; exact O.valuation_lt_one_iff _
  sur y := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨a, a.2, dif_pos a.2⟩
theorem isAlgClosed_of_isResidueMap {K k : Type} [Field K] [Field k] [IsAlgClosed K] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) : IsAlgClosed k := by
  refine IsAlgClosed.of_exists_root _ fun p hp hi => ?_
  obtain ⟨P, rfl, hd, hP⟩ := lifts_and_degree_eq_and_monic ((mem_lifts p).2 (map_surjective _ h.hom_surjective p)) hp
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero K P (hd ▸ (degree_pos_of_irreducible hi).ne')
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O r from ⟨P, hP, hr⟩)
  refine ⟨h.hom a, ?_⟩
  rw [aeval_algebraMap_apply_eq_algebraMap_eval] at hr
  rw [eval_map_apply, show P.eval a = 0 from Subtype.ext hr, map_zero]
theorem charZero_of_isResidueMap {K k : Type} [Field K] [Field k] [CharZero K] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π)
    (hn : ∀ n : ℕ, (n : K)⁻¹ ∈ O) : CharZero k := by
  refine charZero_of_inj_zero fun n e => by_contra fun n0 => ?_
  have := h.mul _ (natCast_mem O n) _ (hn n)
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 n0), h.one, h.nat, e, zero_mul] at this
  exact one_ne_zero this
theorem etale_of_deg_eq_one {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (M : CoordinatisedFunctionField K) (hM : M.deg = 1) (B : Finset K) : M.IsEtaleOutside B := by
  intro P _
  obtain ⟨hf, hs, -⟩ := (functionAndNormValues K M).2 (CoordinatisedFunctionField.xp P)
  have e : ∑ᶠ (Q : M.FunctionFieldPlace) (_ : CoordinatisedFunctionField.xp Q = CoordinatisedFunctionField.xp P), CoordinatisedFunctionField.e Q = ∑ Q ∈ hf.toFinset, CoordinatisedFunctionField.e Q := finsum_mem_eq_finite_toFinset_sum _ hf
  rw [e, hM] at hs
  refine le_antisymm ?_ (one_le_ramificationIndex P)
  exact (Finset.single_le_sum (f := CoordinatisedFunctionField.e) (fun Q _ => zero_le_one.trans (one_le_ramificationIndex Q)) (hf.mem_toFinset.2 rfl)).trans (by rw [hs]; rfl)
theorem not_at_subsingleton_tree_of_ga0_tre : GaussFamilyFirstStatement → DiscTreeStatement → ¬ ForAllGaussValuationFamilies fun _ _ _ _ _ _ T _ _ _ => Subsingleton T.I := by
  intro h0 hT hA
  obtain ⟨K, _, _, _, φ, hφ⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (φ : ℚ[X] →+* K), Function.Injective φ :=
    ⟨AlgebraicClosure (RatFunc ℚ), _, inferInstance, inferInstance, (algebraMap (RatFunc ℚ) _).comp (algebraMap _ _),
      (algebraMap (RatFunc ℚ) _).injective.comp (IsFractionRing.injective _ _)⟩
  obtain ⟨O, x, x0, x1, hn⟩ := exists_valuationSubring_residueChar_zero φ hφ
  obtain ⟨k, _, π, h⟩ : ∃ (k : Type) (_ : Field k) (π : K → k), IsResidueMap₂ O π := ⟨_, _, _, isResidueMap_residue O⟩
  have := isAlgClosed_of_isResidueMap h
  have := charZero_of_isResidueMap h hn
  obtain ⟨T, hk⟩ := hT K k O π h {0, x, 1} (by simp)
  obtain ⟨Φ⟩ := h0 K k O π h { F := RatFunc K } T.I T.c T.ρ fun j => (hk.ne j).1
  have hs : Subsingleton T.I := hA K k O π h T _ _ Φ hk (etale_of_deg_eq_one { F := RatFunc K } (Module.finrank_self (RatFunc K)) _)
  have hm : ∀ b ∈ ({0, x, 1} : Finset K), (b - T.c T.o) / T.ρ T.o ∈ O := fun b hb => by
    have := hk.lv b hb T.o
    simpa [rd, In, cl] using this
  have m0 := hm 0 (by simp)
  have mx := hm x (by simp)
  have mi : (T.ρ T.o)⁻¹ ∈ O := by
    have := sub_mem (hm 1 (by simp)) m0
    rwa [← sub_div, sub_sub_sub_cancel_right, sub_zero, one_div] at this
  refine x0 (hk.one (some (T.o, π ((0 - T.c T.o) / T.ρ T.o))) x (by simp) 0 (by simp)
    ⟨cl_some_eq_some_iff.2 ⟨mx, (h.eq_iff mx m0).2 ?_⟩, fun j hj => absurd (hs.elim _ _) hj⟩
    ⟨cl_some_eq_some_iff.2 ⟨m0, rfl⟩, fun j hj => absurd (hs.elim _ _) hj⟩)
  rw [← sub_div, sub_sub_sub_cancel_right, sub_zero, div_eq_mul_inv, map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 mi)).trans_lt x1
end ProPGrothendieck.NodalCurveReduction
