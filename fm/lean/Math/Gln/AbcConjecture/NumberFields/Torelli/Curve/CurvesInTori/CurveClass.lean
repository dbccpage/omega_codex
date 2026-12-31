import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex
open scoped InnerProductSpace ComplexConjugate

namespace CurveClassInTorus

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {Λ : AddSubgroup W} (c : Curve Λ)
  {ι : Type} [Fintype ι]

private lemma form_eq_sum (b : OrthonormalBasis ι ℂ W) (v : W) (P : c.C) :
    c.form v P = ∑ j, ⟪v, b j⟫_ℂ * c.form (b j) P :=
  (b.sum_inner_mul_inner v (c.vel P)).symm

private lemma conj_form_eq_sum (b : OrthonormalBasis ι ℂ W) (w : W) (P : c.C) :
    conj (c.form w P) = ∑ i, ⟪b i, w⟫_ℂ * conj (c.form (b i) P) := by
  simp only [Curve.form, inner_conj_symm]
  rw [← b.sum_inner_mul_inner (c.vel P) w]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma conj_gram (v w : W) : conj (c.gram v w) = c.gram w v := by
  rw [Curve.gram, Curve.gram, ← Surf.int_conj]
  congr 1
  funext P
  simp [mul_comm]

private def gramOp (b : OrthonormalBasis ι ℂ W) : W →L[ℂ] W :=
  ∑ j, ∑ i, c.gram (b j) (b i) • (innerSL ℂ (b i)).smulRight (b j)

variable [UptoEmb] [FiniteDimensional ℂ W] [DiscreteTopology Λ]

private lemma surfaceContDiffAt_zero_form (w : W) (P : c.C) : c.SurfaceContDiffAt 0 1 0 (c.form w) P :=
  (c.form_hol w P).contDiffAt.restrict_scalars ℝ

private lemma intble_form_mul_conj (v w : W) : c.AreaIntegrable fun P => c.form v P * conj (c.form w P) :=
  Surf.areaIntegrable_of_surfaceContDiffAt fun P => by simpa using (surfaceContDiffAt_zero_form c v P).mul (surfaceContDiffAt_zero_form c w P).conj

private lemma gram_eq_sum (b : OrthonormalBasis ι ℂ W) (v w : W) :
    c.gram v w = ∑ j, ∑ i, ⟪v, b j⟫_ℂ * ⟪b i, w⟫_ℂ * c.gram (b j) (b i) := by
  have e : (fun P => c.form v P * conj (c.form w P)) = fun P =>
      ∑ j, ∑ i, ⟪v, b j⟫_ℂ * ⟪b i, w⟫_ℂ * (c.form (b j) P * conj (c.form (b i) P)) := by
    funext P
    rw [form_eq_sum c b v P, conj_form_eq_sum c b w P, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hi : ∀ j i, c.AreaIntegrable fun P => ⟪v, b j⟫_ℂ * ⟪b i, w⟫_ℂ * (c.form (b j) P * conj (c.form (b i) P)) :=
    fun j i => (intble_form_mul_conj c _ _).const_mul _
  rw [Curve.gram, e, Surf.int_sum _ _ fun j _ => Surf.AreaIntegrable.sum _ _ fun i _ => hi j i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Surf.int_sum _ _ fun i _ => hi j i]
  exact Finset.sum_congr rfl fun i _ => Surf.int_const_mul _

private lemma inner_gramOp (b : OrthonormalBasis ι ℂ W) (v w : W) :
    ⟪v, gramOp c b w⟫_ℂ = c.gram v w := by
  rw [gram_eq_sum c b v w]
  simp only [gramOp, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_sum, inner_smul_right]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end CurveClassInTorus

open CurveClassInTorus in
theorem curveClassLemmas_holds : CurveClassLemmasOf := by
  intro _
  refine ⟨fun {W} _ _ _ {Λ} _ c => ?_⟩
  let b := stdOrthonormalBasis ℂ W
  have hα := inner_gramOp c b
  have hself : ∀ w, c.gram w w = (c.nsq (c.form w) : ℂ) := fun w => Surf.int_mul_conj _
  refine ⟨gramOp c b, ⟨fun v w => ?_, fun x => ?_⟩, fun v w => (hα v w).symm, ?_, fun w => ?_⟩
  · simp only [ContinuousLinearMap.coe_coe]
    rw [← inner_conj_symm, hα, conj_gram, hα]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, hα, hself]
    simpa using Surf.formNormSq_nonneg (c.form x)
  · have hmu : c.mu = fun P => ∑ i, c.form (b i) P * conj (c.form (b i) P) := by
      funext P
      have e : ((‖c.vel P‖ ^ 2 : ℝ) : ℂ) = ⟪c.vel P, c.vel P⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [Curve.mu, e, ← b.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Curve.form, inner_conj_symm, mul_comm]
    rw [Curve.deg, hmu, Surf.int_sum _ _ fun i _ => intble_form_mul_conj c _ _,
      LinearMap.trace_eq_sum_inner _ b]
    exact Finset.sum_congr rfl fun i _ => (hα _ _).symm
  · constructor
    · intro h
      refine Surf.eq_zero_of_formNormSq_eq_zero (fun P => surfaceContDiffAt_zero_form c w P) ?_
      have := hα w w
      rw [h, inner_zero_right, hself] at this
      exact_mod_cast this.symm
    · intro h
      have h0 : ∀ v, c.gram v w = 0 := fun v => by
        rw [Curve.gram, h]
        simpa using Surf.int_zero (S := c.toSurf)
      have := hα (gramOp c b w) w
      rwa [h0, inner_self_eq_zero] at this

end AbcNumberFields.Torelli
