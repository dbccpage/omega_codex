import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.ConstantFieldExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.Descent

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitForms
open AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section

theorem transcendental_of_ne_algebraMap {K Ω : Type} [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] {τ : Ω}
    (h : ∀ a, τ ≠ algebraMap K Ω a) : Transcendental K τ := by
  rintro ⟨g, hg, h0⟩
  obtain ⟨a, ha⟩ := exists_preimage_root_of_isAlgClosed (algebraMap K Ω) hg h0
  exact h a ha.symm

theorem one_le_trdeg_of_transcendental_mem {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) {τ : Ω}
    (hτ : τ ∈ F) (ht : Transcendental K τ) : 1 ≤ Algebra.trdeg K F :=
  Cardinal.one_le_iff_ne_zero.mpr (trdeg_ne_zero_iff.mpr
    ⟨⟨⟨τ, hτ⟩, fun h => ht (by simpa using h.algHom F.val)⟩⟩)

theorem aeval_eval2_polynomial_aeval_X {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ} (z : Fin n → Ω) (j : Fin n)
    (r : Polynomial (Polynomial K)) (f : MvPolynomial (Fin n) K) :
    aeval z (r.eval₂ (Polynomial.aeval (X j : MvPolynomial (Fin n) K)).toRingHom f) =
      r.eval₂ (Polynomial.aeval (z j)).toRingHom (aeval z f) := by
  have := Polynomial.hom_eval₂ r (Polynomial.aeval (X j : MvPolynomial (Fin n) K)).toRingHom
    (aeval (R := K) z).toRingHom f
  refine this.trans ?_
  congr 1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp

theorem generic_of_transcendental_ratio {K Ω Ω' : Type} [Field K] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K Ω'] {n : ℕ}
    (y : Fin n → Ω) (y' : Fin n → Ω')
    (hF : Algebra.trdeg K (IntermediateField.adjoin K {r | ∃ j k, r = y j / y k}) ≤ 1)
    (H : ∀ (d : ℕ) (g : MvPolynomial (Fin n) K), g.IsHomogeneous d → aeval y g = 0 → aeval y' g = 0)
    {j k : Fin n} (hk' : y' k ≠ 0) (hσ : Transcendental K (y' j / y' k))
    (d : ℕ) (f : MvPolynomial (Fin n) K) (hf : f.IsHomogeneous d) (h0 : aeval y' f = 0) : aeval y f = 0 := by
  have hk : y k ≠ 0 := fun h => hk' (by simpa using H 1 (X k) (isHomogeneous_X _ _) (by simpa using h))
  set F := IntermediateField.adjoin K {r | ∃ j k, r = y j / y k}
  let r : Fin n → Ω := fun i => (y k)⁻¹ * y i
  let r' : Fin n → Ω' := fun i => (y' k)⁻¹ * y' i
  have hrF : ∀ i, r i ∈ F := fun i => IntermediateField.subset_adjoin _ _ ⟨i, k, (div_eq_inv_mul _ _).symm⟩
  have hσ' : Transcendental K (r' j) := by rwa [div_eq_inv_mul] at hσ
  have D := aeval_eq_zero_on_affine_chart (K := K) r r' k (inv_mul_cancel₀ hk) (inv_mul_cancel₀ hk') (fun d g hg h => by
    rw [aeval_mul_eq_pow_mul_of_isHomogeneous₂ hg] at h ⊢
    rw [H d g hg ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (inv_ne_zero hk))), mul_zero])
  have hτ : Transcendental K (r j) := by
    rintro ⟨q, hq, hq0⟩
    refine hσ' ⟨q, hq, ?_⟩
    have := D (Polynomial.aeval (X j) q) (by rw [← Polynomial.aeval_algHom_apply, aeval_X, hq0])
    rwa [← Polynomial.aeval_algHom_apply, aeval_X] at this
  have hu : aeval r f = 0 := by
    by_contra hu
    have huF : aeval r f ∈ F := by
      rw [aeval_def, eval₂_eq]
      exact sum_mem fun m _ => mul_mem (F.algebraMap_mem _) (prod_mem fun i _ => pow_mem (hrF i) _)
    obtain ⟨q, hq0, hq⟩ := exists_poly_coeff_zero_ne_zero_eval_eq_zero_of_trdeg_le_one F hF (hrF j) hτ huF hu
    have h1 := D _ ((aeval_eval2_polynomial_aeval_X r j q f).trans hq)
    rw [aeval_eval2_polynomial_aeval_X, aeval_mul_eq_pow_mul_of_isHomogeneous₂ hf, h0, mul_zero, Polynomial.eval₂_at_zero] at h1
    exact hσ' ⟨_, hq0, h1⟩
  rw [aeval_mul_eq_pow_mul_of_isHomogeneous₂ hf] at hu
  exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ (inv_ne_zero hk))

variable (p : ℕ) [Fact p.Prime]

theorem generationStatement_holds : GenericPointStatement₅ p := by
  rintro Ω _ _ _ _ n y hF ⟨j, k, hjk⟩
  have hk : y k ≠ 0 := fun h => hjk 0 (by rw [h, div_zero, map_zero])
  have htC : Transcendental ℂ_[p] (y j / y k) := transcendental_of_ne_algebraMap hjk
  have htK : Transcendental (PadicAlgCl p) (y j / y k) := fun h => htC (h.tower_top ℂ_[p])
  have hm : ∀ a b, y a / y b ∈ RatioFieldOverAlgClosure p y := fun a b => IntermediateField.subset_adjoin _ _ ⟨a, b, rfl⟩
  have hrel := fun u hu hu0 => exists_poly_coeff_zero_ne_zero_eval_eq_zero_of_trdeg_le_one (u := u) (RatioFieldOverAlgClosure p y) hF (hm j k) htK hu hu0
  refine ⟨le_antisymm hF (one_le_trdeg_of_transcendental_mem _ (hm j k) htK), le_antisymm ?_
    (one_le_trdeg_of_transcendental_mem _ (IntermediateField.subset_adjoin _ _ ⟨j, k, rfl⟩) htC), fun Ω' _ _ _ _ y' => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · refine trdeg_le_one_of_isAlgebraic_adjoin_singleton _ _ (y j / y k) le_rfl ?_
    rintro x ⟨a, b, rfl⟩
    by_cases h0 : y a / y b = 0
    · rw [h0]; exact isAlgebraic_zero
    obtain ⟨q, hq0, hq⟩ := hrel _ (hm a b) h0
    let L := IntermediateField.adjoin ℂ_[p] {y j / y k}
    let ψ : Polynomial (PadicAlgCl p) →+* L := Polynomial.eval₂RingHom
      ((algebraMap ℂ_[p] L).comp (algebraMap (PadicAlgCl p) ℂ_[p])) (IntermediateField.AdjoinSimple.gen _ _)
    have hψ : (algebraMap L Ω).comp ψ = (Polynomial.aeval (y j / y k)).toRingHom := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp [ψ, IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] Ω]
      · simp [ψ, L]
    refine ⟨q.map ψ, fun h => htK ⟨_, hq0, ?_⟩, by rw [Polynomial.aeval_def, Polynomial.eval₂_map, hψ, hq]⟩
    have h1 : ψ (q.coeff 0) = 0 := by rw [← Polynomial.coeff_map, h, Polynomial.coeff_zero]
    have h2 := RingHom.congr_fun hψ (q.coeff 0)
    rw [RingHom.comp_apply, h1, map_zero] at h2
    exact h2.symm
  · intro h d f hf h0
    rw [← aeval_map_algebraMap ℂ_[p]] at h0 ⊢
    exact h d _ (hf.map _) h0
  · intro h d f hf h0
    refine homogeneous_vanishing_constant_field_extension (RatioFieldOverAlgClosure p y) (hm j k) htC hrel (fun i => (y k)⁻¹ * y i) (fun i => ?_) y' (fun g hg h1 => ?_) f hf
      (by rw [aeval_mul_eq_pow_mul_of_isHomogeneous₂ hf, h0, mul_zero])
    · rw [← div_eq_inv_mul]; exact hm i k
    · rw [aeval_mul_eq_pow_mul_of_isHomogeneous₂ hg] at h1
      exact h d g hg ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (inv_ne_zero hk)))
  · rintro h ⟨a, b, hab⟩
    exact generic_of_transcendental_ratio y y' hF h (fun h => hab 0 (by rw [h, div_zero, map_zero])) (transcendental_of_ne_algebraMap hab)

end
end AbsoluteGrothendieck.CrossedProductTowers.SplitForms
