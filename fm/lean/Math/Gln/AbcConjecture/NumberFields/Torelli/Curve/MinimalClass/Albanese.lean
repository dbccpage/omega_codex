import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section

namespace AbcNumberFields.Torelli.AlbaneseFactorization

open Complex Set Filter
open scoped InnerProductSpace ComplexConjugate

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {Λ : AddSubgroup W}

private theorem Curve.form_injective (c : Curve Λ) (hm : c.Minimal) {u v : W}
    (h : c.form u = c.form v) : u = v := by
  have hP : ∀ P, c.form (u - v) P = 0 := by
    intro P
    simp only [Curve.form, inner_sub_left]
    exact sub_eq_zero.2 (congrFun h P)
  have hg := hm (u - v) (u - v)
  simp only [Curve.gram, Surf.int, Surf.dens, Surf.rd, Surf.pull, hP, zero_mul,
    MeasureTheory.integral_zero] at hg
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hg.symm)

variable [UptoOne]

private theorem albanese_of_hasTheta (hθ : HasTheta) : Albanese := by
  intro W _ _ _ Λ W' _ _ _ Λ' _ c m hP _ hm
  have : DiscreteTopology Λ := hP.1
  obtain ⟨s, hs⟩ := hθ W Λ hP
  have hl := hs.level
  have hT := hm.theory hl
  have hforms : ∀ w : W', ∃ u, m.curve.form w = c.form u := fun w => by
    obtain ⟨u, -, hu⟩ := hT.forms (m.curve.form w) (fun P => m.curve.form_hol w P)
    exact ⟨u, hu⟩
  choose α hα using hforms
  have hform : ∀ w P, ⟪α w, c.vel P⟫_ℂ = ⟪w, m.curve.vel P⟫_ℂ := fun w P => (congrFun (hα w) P).symm
  let A : W' →ₗ[ℂ] W :=
    { toFun := α
      map_add' := fun w w' => Curve.form_injective c hm (by
        funext P
        simp only [Curve.form, inner_add_left, hform])
      map_smul' := fun a w => Curve.form_injective c hm (by
        funext P
        simp only [Curve.form, inner_smul_left, hform, RingHom.id_apply]) }
  let B : W →ₗ[ℂ] W' := LinearMap.adjoint A
  let β : W →L[ℂ] W' := LinearMap.toContinuousLinearMap B
  have hβ : ∀ v w, ⟪w, β v⟫_ℂ = c.int fun P => m.curve.form w P * conj (c.form v P) := by
    intro v w
    rw [hα w]
    show ⟪w, B v⟫_ℂ = _
    rw [LinearMap.adjoint_inner_right]
    exact (hm _ _).symm
  have hvel : ∀ P, m.curve.vel P = β (c.vel P) := by
    intro P
    apply ext_inner_left ℂ
    intro w
    show ⟪w, m.curve.vel P⟫_ℂ = ⟪w, B (c.vel P)⟫_ℂ
    rw [LinearMap.adjoint_inner_right]
    exact (hform w P).symm
  obtain ⟨κ, hκ⟩ := Curve.zeroSum W Λ W' Λ' c m 1 s β hl hβ
  have hΛ : ∀ l ∈ Λ, β l ∈ Λ' := by
    intro l hl'
    obtain ⟨Q⟩ := (inferInstance : Nonempty c.C)
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hl.2.2
    obtain ⟨Z, hZ⟩ := (c.exists_zeros hl (c.x Q - y)).2 ⟨Q, by simpa using hy⟩
    have h1 := hκ _ _ hZ
    have h2 := hκ _ _ (hZ.add hl hl')
    have h3 := Λ'.sub_mem h1 h2
    rw [one_smul, one_smul, map_add] at h3
    convert h3 using 1
    abel
  have hsub : ∀ (a a' : W') (u u' : W), a - β u - (a' - β u') = (a - a') - β (u - u') := by
    intro a a' u u'
    rw [map_sub]
    abel
  let d : Curve Λ' :=
    { toSurf := c.toSurf
      lf := fun P z => m.lf P z - β (c.lf P z)
      an := fun P => (m.an P).sub ((β.analyticAt _).comp (c.an P))
      glue := fun P => ((m.glue P).and (c.glue P)).mono fun z hz => by
        rw [hsub]
        exact Λ'.sub_mem hz.1 (hΛ _ hz.2) }
  have hd : ∀ P, d.vel P = 0 := by
    intro P
    have h1 := (m.an P).differentiableAt.hasDerivAt
    have h2 := (c.an P).differentiableAt.hasDerivAt
    have h3 := h1.sub (β.hasFDerivAt.comp_hasDerivAt _ h2)
    calc d.vel P = deriv (m.lf P) (c.pt P) - β (deriv (c.lf P) (c.pt P)) := h3.deriv
      _ = 0 := sub_eq_zero.2 (hvel P)
  obtain ⟨Q⟩ := (inferInstance : Nonempty c.C)
  exact ⟨β, d.x Q, hΛ, fun P => ⟨hvel P, d.curve_sub_mem_of_velocity_eq_zero hd P Q⟩⟩

end AbcNumberFields.Torelli.AlbaneseFactorization

namespace AbcNumberFields.Torelli

theorem albaneseLemmas_holds : AlbaneseLemmasOf := by
  intro _
  exact ⟨AlbaneseFactorization.albanese_of_hasTheta⟩

end AbcNumberFields.Torelli
