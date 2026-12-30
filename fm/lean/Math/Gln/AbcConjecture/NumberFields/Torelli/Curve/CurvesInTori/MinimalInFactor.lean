import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open scoped InnerProductSpace ComplexConjugate
open Module (finrank)

namespace MinimalInTorusFactor

variable [UptoClass] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W} [DiscreteTopology Λ]

omit [UptoClass] [DiscreteTopology Λ] in
private lemma minimal_iff_minimalIn_top (c : Curve Λ) : c.Minimal ↔ c.MinimalIn ⊤ := by
  simp [Curve.Minimal, Curve.MinimalIn, Submodule.starProjection_top]

private lemma form_shift (c : Curve Λ) (e u : W) (P : c.C) : (c.shift e).form u P = c.form u P := by
  have hv := c.curve_velocity_push Λ (.id ℂ W) (fun _ h => h) e P
  simp only [Curve.form]
  erw [hv]
  rfl

private lemma minimal_shift {c : Curve Λ} (h : c.Minimal) (e : W) : (c.shift e).Minimal := by
  intro v w
  rw [← h v w]
  simp only [Curve.gram, form_shift]

private lemma form_neg (c : Curve Λ) (u : W) (P : c.C) : c.neg.form u P = -c.form u P := by
  show ⟪u, (c.push Λ (-.id ℂ W) (fun _ h => Λ.neg_mem h) 0).vel P⟫_ℂ = _
  rw [Curve.curve_velocity_push]
  simp [Curve.form]

private lemma minimal_neg {c : Curve Λ} (h : c.Minimal) : c.neg.Minimal := by
  intro v w
  rw [← h v w]
  simp only [Curve.gram, form_neg, map_neg, neg_mul_neg]

omit [UptoClass] [DiscreteTopology Λ] in
private lemma class_eq_starProjection {c : Curve Λ} {K : Submodule ℂ W} (h : c.MinimalIn K)
    {α : W →L[ℂ] W} (hα : ∀ v w, c.gram v w = ⟪v, α w⟫_ℂ) : α = K.starProjection := by
  ext w
  exact ext_inner_left ℂ fun v => by rw [← hα, h]

private lemma minimalIn_deg {c : Curve Λ} {K : Submodule ℂ W} (h : c.MinimalIn K) :
    c.deg = finrank ℂ K := by
  obtain ⟨α, -, hα, hdeg, -⟩ := c.exists_class
  rw [hdeg, class_eq_starProjection h hα]
  have hp : LinearMap.IsProj K (K.starProjection : W →ₗ[ℂ] W) :=
    ⟨fun x => K.starProjection_apply_mem x, fun x hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  exact hp.trace

private lemma minimalIn_derivative_mem {c : Curve Λ} {K : Submodule ℂ W} (h : c.MinimalIn K) (P : c.C) :
    c.vel P ∈ K := by
  obtain ⟨α, -, hα, -, hker⟩ := c.exists_class
  rw [← Submodule.orthogonal_orthogonal K, Submodule.mem_orthogonal]
  intro u hu
  have hu0 : c.form u = 0 := (hker u).1 (by
    rw [class_eq_starProjection h hα]; exact (K.starProjection_apply_eq_zero_iff).mpr hu)
  exact congrFun hu0 P

private lemma form_restrict (c : Curve Λ) {K : Submodule ℂ W} (hK : Splits Λ K) (w : K) :
    (c.restrict K hK).form w = c.form w := by
  funext P
  have hv := c.curve_velocity_push (Λ.comap K.subtype.toAddMonoidHom) K.orthogonalProjectionOnto hK 0 P
  simp only [Curve.form]
  erw [hv]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w (c.vel P)

private lemma minimal_restrict (c : Curve Λ) {K : Submodule ℂ W} (hK : Splits Λ K)
    (h : ∀ v ∈ K, ∀ w ∈ K, c.gram v w = ⟪v, w⟫_ℂ) : (c.restrict K hK).Minimal := by
  intro v w
  rw [Submodule.coe_inner, ← h v v.2 w w.2]
  simp only [Curve.gram, form_restrict]

private lemma minimalIn_x_restrict {c : Curve Λ} {K : Submodule ℂ W} (h : c.MinimalIn K) (hK : Splits Λ K) :
    ∃ w ∈ Kᗮ, ∀ P, c.x P - (c.restrict K hK).x P - w ∈ Λ := by
  have hT : ∀ l ∈ Λ, Kᗮ.starProjection l ∈ Λ := fun l hl => by
    rw [Submodule.starProjection_orthogonal]
    exact Λ.sub_mem hl (hK l hl)
  have hv : ∀ P, (c.push Λ Kᗮ.starProjection hT 0).vel P = 0 := fun P => by
    rw [Curve.curve_velocity_push, Kᗮ.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact minimalIn_derivative_mem h P
  obtain ⟨P₀⟩ : Nonempty c.C := inferInstance
  refine ⟨Kᗮ.starProjection (c.x P₀), Submodule.starProjection_apply_mem _ _, fun P => ?_⟩
  have key := (c.push Λ Kᗮ.starProjection hT 0).curve_sub_mem_of_velocity_eq_zero hv P P₀
  have hx : ∀ Q, (c.push Λ Kᗮ.starProjection hT 0).x Q = Kᗮ.starProjection (c.x Q) := fun Q => by
    simp [Curve.x]
  have hr : ((c.restrict K hK).x P : W) = K.starProjection (c.x P) := by
    simp [Curve.x]
  rw [hx, hx, Submodule.starProjection_orthogonal] at key
  rw [hr]
  simpa using key

end MinimalInTorusFactor

theorem minimalCurveRestrictionLemmas_holds : MinimalCurveRestrictionLemmasOf := fun {_} =>
  ⟨MinimalInTorusFactor.minimal_iff_minimalIn_top, MinimalInTorusFactor.minimal_shift, MinimalInTorusFactor.minimal_neg,
    MinimalInTorusFactor.minimalIn_deg, MinimalInTorusFactor.minimalIn_derivative_mem, MinimalInTorusFactor.form_restrict,
    MinimalInTorusFactor.minimal_restrict, MinimalInTorusFactor.minimalIn_x_restrict⟩

end AbcNumberFields.Torelli
