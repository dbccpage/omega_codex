import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Cusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

variable {g n g' n' : ℕ}

theorem exists_equiv_of_presentation {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] {u v : Fin g → G} {w : Fin n → G}
    (h : AnabelianReciprocityLaw.IsSurfacePresentation u v w) : ∃ e : ProSurface g n ≃ₜ* G,
    (∀ i, e (η (a i)) = u i) ∧ (∀ i, e (η (b i)) = v i) ∧ ∀ i, e (η (c i)) = w i := by
  let e := Completion.lift (lift u v w h.1)
  have key {Q : Type} [Group Q] [Finite Q] (q : SurfaceGroup g n →* Q) :
      ∃! f : G →* Q, IsLocallyConstant f ∧ f.comp (lift u v w h.1) = q := by
    simpa [SurfaceGroup.hom_ext_iff, funext_iff] using
      h.2 Q (q <| a ·) (q <| b ·) (q <| c ·) (by rw [← map_surfaceWord, relation, map_one])
  have he : Bijective e := by
    refine ⟨fun x y hxy => eq_of_finite_quotients fun Q _ _ _ _ q _ => ?_,
      fun x => mem_of_finite_quotients (isCompact_range (map_continuous e)).isClosed fun Q _ _ _ _ q _ => ?_⟩
    · obtain ⟨f, ⟨hf, hq⟩, -⟩ := key (q.1.comp η)
      have : ∀ x, f (e x) = q x := Completion.ext
        (fun x => (congrArg f (Completion.lift_η _ x)).trans congr($hq x)) (hf.continuous.comp e.continuous)
      rw [← this, hxy, this]
    · let r := q.1.comp (lift u v w h.1)
      obtain ⟨f, ⟨hf, hq⟩, -⟩ := key r.rangeRestrict
      have : r.range.subtype.comp f = q.1 := (key r).unique
        ⟨hf.comp r.range.subtype, congr(r.range.subtype.comp $hq)⟩
        ⟨(IsLocallyConstant.iff_continuous _).2 q.continuous, rfl⟩
      obtain ⟨y, hy⟩ := (f x).2
      exact ⟨_, ⟨η y, Completion.lift_η _ y⟩, hy.trans congr($this x)⟩
  exact ⟨⟨.ofBijective e he, e.continuous,
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := .ofBijective e he) e.continuous⟩,
    fun _ => (Completion.lift_η ..).trans (lift_a ..), fun _ => (Completion.lift_η ..).trans (lift_b ..),
    fun _ => (Completion.lift_η ..).trans (lift_c ..)⟩

theorem Cusps.type_le (hyp : 2 < 2 * g + n) (e : ProSurface g n ≃ₜ* ProSurface g' n')
    (h : Set.image e '' cuspGroups g n ⊆ cuspGroups g' n') : g' ≤ g ∧ n ≤ n' := by
  choose σ γ hσ using fun i => h ⟨inertia g i, ⟨i, 1, by ext; simp⟩, rfl⟩
  choose x hx hxe using fun i => (hσ i).subset ⟨_, self_mem _, rfl⟩
  refine ⟨?_, Fin.le_of_injective σ fun i j hij => ?_⟩
  · let χ (p : (Fin g' → Multiplicative (ZMod 2)) × (Fin g' → Multiplicative (ZMod 2))) :=
      Completion.lift (lift (n := n') p.1 p.2 (fun _ => 1) (by simp [AnabelianReciprocityLaw.surfaceWord]))
    have hχ p i : χ p (e (η (c i))) = 1 := by
      have : χ p (x i) = 1 := Subgroup.topologicalClosure_minimal _ (t := (χ p).ker)
        (Subgroup.zpowers_le.2 (show χ p _ = 1 by simp [χ])) (isClosed_singleton.preimage (χ p).continuous) (hx i)
      simp [← hxe, this]
    have := Fintype.card_le_of_injective
      (fun p => (fun i => χ p (e (η (a i))), fun i => χ p (e (η (b i))))) fun p p' hp => by
        have : (χ p).comp (e : ProSurface g n →ₜ* _) = (χ p').comp (e : ProSurface g n →ₜ* _) :=
          ProSurface.hom_ext (fun i => congr(($hp).1 i)) (fun i => congr(($hp).2 i))
            fun i => (hχ p i).trans (hχ p' i).symm
        have : ∀ y, χ p y = χ p' y := e.surjective.forall.2 (DFunLike.congr_fun this)
        exact Prod.ext (funext fun i => by simpa [χ] using this (η (a i)))
          (funext fun i => by simpa [χ] using this (η (b i)))
    simpa [Nat.mul_self_le_mul_self_iff, Nat.pow_le_pow_iff_right] using this
  · refine (inertia_malnormal (γ := e.symm (γ j * (γ i)⁻¹)) hyp (c_ne_one hyp i) (self_mem _) ?_).1
    refine (EquivLike.injective e).mem_set_image.1 ((hσ j).superset ⟨x i, hij ▸ hx i, ?_⟩)
    simp [← hxe, mul_assoc]

theorem type_eq (hyp : 2 < 2 * g + n) (hyp' : 2 < 2 * g' + n') (e : ProSurface g n ≃ₜ* ProSurface g' n')
    (h : Set.image e '' cuspGroups g n = cuspGroups g' n') : g = g' ∧ n = n' := by
  have := Cusps.type_le hyp e h.le
  have := Cusps.type_le hyp' e.symm (by simp [← h, Set.image_image])
  omega

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
