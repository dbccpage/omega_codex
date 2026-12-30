import Gln.AbcConjecture.NumberFields.Torelli.Theta.Siegel
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex Set Filter Metric Matrix
open scoped InnerProductSpace Topology ComplexConjugate Real

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
private lemma symplectic_zero_left (y : W) : sy 0 y = 0 := by simp [sy]

omit [FiniteDimensional ℂ W] in
private lemma symplectic_smul_I_right_self (x : W) : sy x (I • x) = ‖x‖ ^ 2 := by
  rw [sy, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_im, ← Complex.ofReal_pow]

omit [FiniteDimensional ℂ W] in
private lemma symplectic_real_smul_left (t : ℝ) (x y : W) : sy (t • x) y = t * sy x y := by
  rw [sy, sy, ← Complex.coe_smul, inner_smul_left]
  simp

omit [FiniteDimensional ℂ W] in
private lemma eq_zero_of_forall_symplectic_eq_zero {x : W} (h : ∀ y, sy x y = 0) : x = 0 := by
  have := h (I • x)
  rw [symplectic_smul_I_right_self] at this
  simpa using this

private lemma finite_inter_ball {Λ : AddSubgroup W} [DiscreteTopology Λ] (R : ℝ) :
    ((Λ : Set W) ∩ ball 0 R).Finite := by
  have := FiniteDimensional.proper_rclike ℂ W
  rw [Set.inter_comm]
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_ball
    AddSubgroup.isClosed_of_discreteTopology

private lemma eq_zero_of_forall_smul_mem {Λ : AddSubgroup W} [DiscreteTopology Λ] {x : W}
    (h : ∀ t : ℝ, t • x ∈ Λ) : x = 0 := by
  by_contra hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hinf : ((fun t : ℝ => t • x) '' Ioo 0 (1 / ‖x‖)).Infinite :=
    (Set.Ioo_infinite (by positivity)).image (smul_left_injective ℝ hx).injOn
  refine hinf ((finite_inter_ball (Λ := Λ) 1).subset ?_)
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  refine ⟨h t, ?_⟩
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le]
  rwa [lt_div_iff₀ hpos] at ht1

private lemma span_eq_top {Λ : AddSubgroup W} (hΛ : Principal Λ) :
    Submodule.span ℝ (Λ : Set W) = ⊤ := by
  have := hΛ.1
  let _ : InnerProductSpace ℝ W := InnerProductSpace.complexToReal
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro z hz
  have hsy : ∀ l ∈ Λ, sy (I • z) l = 0 := fun l hl => by
    have h0 := Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hl) hz
    rw [real_inner_eq_re_inner ℂ] at h0
    have h1 : (⟪z, l⟫_ℂ).re = 0 := by
      rw [← inner_conj_symm, conj_re]
      simpa using h0
    simp [sy, h1]
  have hmem : ∀ t : ℝ, t • (I • z) ∈ Λ := fun t =>
    (hΛ.2 _).2 fun y hy => ⟨0, by rw [symplectic_real_smul_left, hsy y hy]; simp⟩
  have := eq_zero_of_forall_smul_mem hmem
  simpa using this

private lemma exists_dist_le {Λ : AddSubgroup W} (hΛ : Principal Λ) :
    ∃ R, ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ R := by
  obtain ⟨s, hsΛ, hspan, hli⟩ := exists_linearIndependent ℝ (Λ : Set W)
  rw [span_eq_top hΛ] at hspan
  let b : Module.Basis s ℝ W := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan])
  have := Module.Finite.finite_basis b
  cases nonempty_fintype s
  refine ⟨∑ i, ‖b i‖, fun x => ⟨ZSpan.floor b x, ?_, ?_⟩⟩
  · have hle : Submodule.span ℤ (Set.range b) ≤ Λ.toIntSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simpa [b, Module.Basis.mk_apply] using hsΛ i.2
    exact hle (ZSpan.floor b x).2
  · rw [← ZSpan.fract_apply]
    exact ZSpan.norm_fract_le b x

omit [FiniteDimensional ℂ W] in
private lemma symp_injective {T : W →L[ℝ] W} (hT : Symp T) : Function.Injective T := by
  intro a c hac
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_symplectic_eq_zero fun y => ?_
  rw [← hT, map_sub, hac, sub_self, symplectic_zero_left]

private lemma principal_img {Λ : AddSubgroup W} (hΛ : Principal Λ) {T : W →L[ℝ] W}
    (hT : Symp T) : Principal (img T Λ) := by
  have := hΛ.1
  have hinj := symp_injective hT
  have hsurj : Function.Surjective T :=
    LinearMap.injective_iff_surjective (f := T.toLinearMap).1 hinj
  let e : W ≃ₗ[ℝ] W := LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩
  have he : ∀ l, e.symm (T l) = l := fun l => e.symm_apply_apply l
  have hmem : ∀ x : img T Λ, e.symm x ∈ Λ := by
    rintro ⟨_, l, hl, rfl⟩
    simpa [he] using hl
  refine ⟨DiscreteTopology.of_continuous_injective
    (f := fun x : img T Λ => (⟨e.symm x, hmem x⟩ : Λ))
    ((e.symm.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
    fun x y hxy => Subtype.ext (e.symm.injective (congrArg Subtype.val hxy)), fun x => ?_⟩
  obtain ⟨z, rfl⟩ := hsurj x
  constructor
  · rintro ⟨l, hl, hlz⟩ _ ⟨l', hl', rfl⟩
    rw [← hlz]
    change ∃ n : ℤ, sy (T l) (T l') = n
    rw [hT]
    exact (hΛ.2 l).1 hl l' hl'
  · intro h
    have hz : z ∈ Λ := (hΛ.2 z).2 fun y hy => by
      rw [← hT]
      exact h _ ⟨y, hy, rfl⟩
    exact ⟨z, hz, rfl⟩

private lemma principal_comap {Λ : AddSubgroup W} (hΛ : Principal Λ) {K : Submodule ℂ W}
    (hK : Splits Λ K) : Principal (Λ.comap K.subtype.toAddMonoidHom) := by
  have := hΛ.1
  refine ⟨DiscreteTopology.of_continuous_injective
    (f := fun x : Λ.comap K.subtype.toAddMonoidHom => (⟨(x : K), x.2⟩ : Λ))
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    fun x y hxy => Subtype.ext <| Subtype.ext <| by simpa using congrArg Subtype.val hxy,
    fun x => ?_⟩
  show (x : W) ∈ Λ ↔ ∀ y : K, (y : W) ∈ Λ → ∃ n : ℤ, sy x y = n
  constructor
  · exact fun hx y hy => (hΛ.2 _).1 hx _ hy
  · intro h
    refine (hΛ.2 _).2 fun y hy => ?_
    obtain ⟨n, hn⟩ := h ⟨K.starProjection y, K.starProjection_apply_mem y⟩ (hK y hy)
    refine ⟨n, ?_⟩
    have hx : K.starProjection (x : W) = x := K.starProjection_eq_self_iff.2 x.2
    have hin : ⟪(x : W), y⟫_ℂ = ⟪(x : W), K.starProjection y⟫_ℂ := by
      rw [← K.inner_starProjection_left_eq_right, hx]
    rw [← hn]
    simp [sy, Submodule.coe_inner, hin]

theorem Theta.latticeLaws_proof [UptoEnergy] : LatticeLaws := by
  intro W _ _ _ Λ hΛ
  have := hΛ.1
  exact ⟨finite_inter_ball, exists_dist_le hΛ, fun _ hT => principal_img hΛ hT,
    fun _ hK => principal_comap hΛ hK⟩

end AbcNumberFields.Torelli
