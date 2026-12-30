import Gln.AlgebraicGeometry.BlowUps.ClosedImmersionCharts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HomogeneousLocalization MvPolynomial FlatteningTheory BlowUps.ClosedImmersionCharts

universe u

namespace BlowUps

attribute [local instance] MvPolynomial.gradedAlgebra

theorem in_ : ClosedImmersionIntoProj.{u} := by
  intro k _ Y _ g _ τ _ x hW
  choose c U hne t hp hU hR hG using hW
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (τ ≃ Fin (n + 1)) := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin τ
    cases n with
    | zero => exact (e (c (genericPoint Y))).elim0
    | succ n => exact ⟨n, ⟨e⟩⟩
  let 𝒜 := homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)
  have hx (a : τ) : X (e a) ∈ 𝒜 1 := isHomogeneous_X _ _
  have h1 (p : Y) : th (t p ∘ e.symm) (X (e (c p))) = 1 := by
    apply Y.germToFunctionField_injective (U p)
    apply mul_right_cancel₀ (hR p).1
    rw [th_X, Function.comp_apply, e.symm_apply_apply, (hR p).2, map_one, one_mul]
  have hu (p : Y) : IsUnit (th (t p ∘ e.symm) (X (e (c p)))) := by rw [h1]; exact isUnit_one
  have hv (p : Y) : IsUnit (th (x ∘ e.symm) (X (e (c p)))) := by
    rw [th_X, Function.comp_apply, e.symm_apply_apply]
    exact (hR p).1.isUnit
  let ψ (p : Y) : CommRingCat.of (Away 𝒜 (X (e (c p)))) ⟶ Γ(Y, U p) :=
    CommRingCat.ofHom (lft 𝒜 _ _ (hu p))
  have h2 (p : Y) (m a ha) : ψ p (Away.mk 𝒜 (hx (c p)) m a ha) = th (t p ∘ e.symm) a := by
    have e1 := lft_awayMk_mul_pow 𝒜 _ (hu p) (hx _) m a ha
    rwa [h1, one_pow, mul_one] at e1
  have hψ (p : Y) : ψ p ≫ Y.germToFunctionField (U p) = CommRingCat.ofHom (lft 𝒜 _ _ (hv p)) := by
    ext s
    obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (hx (c p)) s
    change Y.germToFunctionField (U p) (ψ p _) = lft 𝒜 _ _ (hv p) _
    rw [h2, ← ((hv p).pow m).mul_left_inj, lft_awayMk_mul_pow, th_X, Function.comp_apply, e.symm_apply_apply]
    rw [smul_eq_mul, mul_one] at ha
    exact scale (Y.germToFunctionField (U p)).hom _ _ _ (fun a => (hR p).2 _) ha
  let 𝒰 : Y.OpenCover.{u} := Scheme.Cover.mkOfCovers Y (fun p => Spec Γ(Y, U p))
    (fun p => (hU p).fromSpec) fun p => ⟨p, (hU p).range_fromSpec.ge (hp p)⟩
  have : IsDominant (Y.fromSpecStalk (genericPoint Y)) :=
    ⟨Dense.mono (Set.singleton_subset_iff.2 ⟨_, Scheme.fromSpecStalk_closedPoint⟩)
      (dense_iff_closure_eq.2 (genericPoint_closure Y))⟩
  have hγ (p : Y) : Spec.map (Y.germToFunctionField (U p)) ≫ (hU p).fromSpec =
      Y.fromSpecStalk (genericPoint Y) := (hU p).fromSpecStalk_eq_fromSpecStalk _
  obtain ⟨q, hq⟩ := glue (P := Proj 𝒜) 𝒰 _ _ hγ
    (fun p => Spec.map (ψ p) ≫ Proj.awayι 𝒜 _ (hx (c p)) one_pos) fun a b => by
      have H (p : Y) := congrArg (fun φ => Spec.map φ ≫ Proj.awayι 𝒜 _ (hx (c p)) one_pos) (hψ p)
      simp only [Spec.map_comp_assoc] at H
      exact (H a).trans ((chartLift_eq 𝒜 _ _ _ (hv a) (hv b)).trans (H b).symm)
  let i : Y ⟶ projSpace n (Spec (.of k)) := pullback.lift g q (terminal.hom_ext _ _)
  have hi : i ≫ projSpace.over n _ = g := pullback.lift_fst ..
  let π : projSpace n (Spec (.of k)) ⟶ Proj 𝒜 := pullback.snd _ (terminal.from (projectiveSpaceInt n))
  have hπ : i ≫ π = q := pullback.lift_snd ..
  have : IsAffineHom π := isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback (terminal.from (Spec (.of k))) (terminal.from (projectiveSpaceInt.{u} n)))
    (isAffineHom_of_isAffine _)
  have : IsProper (i ≫ projSpace.over n _) := by rwa [hi]
  have : IsProper i := .of_comp i (projSpace.over n _)
  have hm (p : Y) : ((hU p).fromSpec ≫ i) ≫ π =
      Spec.map (ψ p) ≫ Proj.awayι 𝒜 _ (hx (c p)) one_pos := by
    rw [Category.assoc, hπ]; exact hq p
  suffices H : ∀ p : Y, IsDominant (hU p).fromSpec ∧
      IsClosedImmersion (pullback.lift _ _ (hm p)) from
    ⟨n, i, closed_of_charts i 𝒰 fun p => ⟨(H p).1, _, pullback.fst _ _, pullback.lift _ _ (hm p),
      inferInstance, (H p).2, (pullback.lift_fst _ _ (hm p)).symm⟩, hi⟩
  refine fun p => ⟨?_, ?_⟩
  · have : IsDominant (Spec.map (Y.germToFunctionField (U p)) ≫ (hU p).fromSpec) := by rwa [hγ]
    exact IsDominant.of_comp (Spec.map (Y.germToFunctionField (U p))) (hU p).fromSpec
  · have : IsAffine (pullback π (Proj.awayι 𝒜 _ (hx (c p)) one_pos)) :=
      isAffine_of_isAffineHom (pullback.snd _ _)
    refine closed_of_gen ((Scheme.ΓSpecIso _).inv ≫ g.appLE ⊤ (U p) le_top) (ψ p) _
      (pullback.fst _ _ ≫ projSpace.over n _) (pullback.snd _ _) ?_ (pullback.lift_snd ..) ?_
    · rw [pullback.lift_fst_assoc, Category.assoc, hi,
        ← IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top _) (hU p) le_top,
        IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, Spec.map_comp]
    · refine top_le_iff.1 ((hG p).ge.trans (Subring.closure_mono (Set.union_subset_union ?_ ?_)))
      · rintro _ ⟨r, rfl⟩
        exact ⟨(Scheme.ΓSpecIso _).hom r, by simp⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨Away.mk 𝒜 (hx _) 1 (X (e a)) (by simpa using hx a), by
          rw [h2, th_X, Function.comp_apply, e.symm_apply_apply]⟩

end BlowUps
