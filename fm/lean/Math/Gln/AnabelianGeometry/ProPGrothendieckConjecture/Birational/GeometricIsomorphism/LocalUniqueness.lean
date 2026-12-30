import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
variable {X Y : Fd} {α : X.G ≃ₜ* Y.G} {φ φ' : X.Ω → X.Ω} {ψ ψ' : Y.Ω → Y.Ω}
theorem ae_near (α : X.G ≃ₜ* Y.G) (S : Finset Y.Ω) : ∃ T : Finset X.Ω, ∀ g : X.G, (∀ x ∈ T, g x = x) → ∀ x ∈ S, α g x = x := by
  classical
  have o : ∀ᶠ g : Y.G in nhds (α 1), ∀ x ∈ S, g x = x := (Filter.eventually_all_finset S).2 fun x _ =>
    (stabilizer_isOpen_of_isIntegral (K := Y.F) x).mem_nhds (by rw [map_one]; exact one_mem _)
  obtain ⟨E, f, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (α.continuous_toFun.continuousAt.eventually o)
  obtain ⟨T, e⟩ := f.fg_top
  refine ⟨T.image Subtype.val, fun g k => h ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x m => ?_)⟩
  exact LinearMap.congr_fun (LinearMap.ext_on (f := g.toLinearMap ∘ₗ E.val.toLinearMap) (g := E.val.toLinearMap) e fun y m => k _ (Finset.mem_image_of_mem _ m)) ⟨x, m⟩
theorem preservesGeometricSubgroup_symm (k : PreservesGeometricSubgroup α) : PreservesGeometricSubgroup α.symm := fun g => by rw [← k, α.apply_symm_apply]
theorem ae_symm (k : PreservesGeometricSubgroup α) (r : ActAlikeNearOne α φ ψ) : ActAlikeNearOne α.symm ψ φ := by
  obtain ⟨S, r⟩ := r
  obtain ⟨T, n⟩ := ae_near α.symm S
  refine ⟨T, fun g m f => ?_⟩
  obtain ⟨h, a, b, c⟩ := r _ ((preservesGeometricSubgroup_symm k g).2 m) (n g f)
  exact ⟨α h, (k h).2 a, by simpa using c, by simpa using b⟩
theorem ae_comp (s : Function.Surjective φ') (r : ActAlikeNearOne α φ ψ) (r' : ActAlikeNearOne α φ' ψ') : ActAlikeNearOne α (φ ∘ φ') (ψ ∘ ψ') := by
  classical
  obtain ⟨S, r⟩ := r
  obtain ⟨S', r'⟩ := r'
  choose i e using s
  refine ⟨S' ∪ S.image i, fun g m f => ?_⟩
  obtain ⟨h, a, b, c⟩ := r' g m fun x o => f x (Finset.mem_union_left _ o)
  obtain ⟨h', a', b', c'⟩ := r h a fun x o => by rw [← e x, ← b, f _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ o))]
  exact ⟨h', a', fun x => by simp only [Function.comp, b, b'], fun x => by simp only [Function.comp, c, c']⟩
theorem ae_self (α : X.G ≃ₜ* Y.G) (g : X.G) : ActAlikeNearOne α g (α g) := ⟨∅, fun h m _ => ⟨g * h * g⁻¹, (mem_fixingSubgroup_iff _).2 fun x (a : IsAlgebraic X.L x) => by
  have : h (g⁻¹ x) = g⁻¹ x := (mem_fixingSubgroup_iff _).1 m _ (a.algHom (g⁻¹.restrictScalars X.L).toAlgHom)
  change g (h (g⁻¹ x)) = x
  rw [this]; exact g.apply_symm_apply x, fun x => by simp, fun x => by simp⟩⟩
theorem eq_of_actAlikeNearOne (z : Z0) (k : PreservesGeometricSubgroup α) (s : Function.Surjective φ) (u v : Y.Ω ≃+* Y.Ω) (r : ActAlikeNearOne α φ u) (r' : ActAlikeNearOne α φ v) (x : Y.Ω) : u x = v x := by
  classical
  obtain ⟨S, r⟩ := r
  obtain ⟨S', r'⟩ := r'
  obtain ⟨T, n⟩ := ae_near α.symm (S ∪ S')
  have := z Y (u.trans v.symm) T fun g m f x => by
    obtain ⟨h, -, b, c⟩ := r _ ((preservesGeometricSubgroup_symm k g).2 m) fun x o => n g f x (Finset.mem_union_left _ o)
    obtain ⟨h', -, b', c'⟩ := r' _ ((preservesGeometricSubgroup_symm k g).2 m) fun x o => n g f x (Finset.mem_union_right _ o)
    obtain rfl : h = h' := AlgEquiv.ext (s.forall.2 fun x => (b x).symm.trans (b' x))
    rw [α.apply_symm_apply] at c c'
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, v.symm_apply_eq, c, c', v.apply_symm_apply]
  exact v.symm_apply_eq.1 (RingEquiv.congr_fun this x)
theorem ae_of (z : Z0) (a : A0) : ExtendsToAutomorphismGroups := fun X Y α p p' k => by
  choose A hA using a X Y α p p' k
  choose B hB using a Y X α.symm p' p (preservesGeometricSubgroup_symm k)
  refine ⟨⟨⟨A, B, fun φ => AlgEquiv.ext (eq_of_actAlikeNearOne z (preservesGeometricSubgroup_symm k) (A φ).surjective (B _).toRingEquiv φ.toRingEquiv (hB _) (ae_symm k (hA φ))),
    fun ψ => AlgEquiv.ext (eq_of_actAlikeNearOne z k (B ψ).surjective (A _).toRingEquiv ψ.toRingEquiv (hA _) (ae_symm (preservesGeometricSubgroup_symm k) (hB ψ)))⟩,
    fun φ φ' => AlgEquiv.ext (eq_of_actAlikeNearOne z k (φ * φ').surjective (A _).toRingEquiv (A φ * A φ').toRingEquiv (hA _) (ae_comp φ'.surjective (hA φ) (hA φ') :))⟩, fun g φ => ⟨⟨fun e => ?_, fun e => ?_⟩, fun ψ e => ?_⟩⟩
  · exact eq_of_actAlikeNearOne z k φ.surjective (A φ).toRingEquiv (α g).toRingEquiv (hA φ) (by rw [show ⇑φ = ⇑g from funext e]; exact ae_self α g)
  · exact eq_of_actAlikeNearOne z (preservesGeometricSubgroup_symm k) (A φ).surjective φ.toRingEquiv g.toRingEquiv (ae_symm k (hA φ)) (by rw [show ⇑(A φ) = ⇑(α g) from funext e]; exact ae_symm k (ae_self α g))
  · exact eq_of_actAlikeNearOne z k (ψ.surjective.comp g.surjective) ((α g).toRingEquiv.trans (A ψ).toRingEquiv) ((A φ).toRingEquiv.trans (α g).toRingEquiv) (ae_comp g.surjective (hA ψ) (ae_self α g) :)
      (by rw [show ⇑ψ ∘ ⇑g = ⇑g ∘ ⇑φ from funext e]; exact (ae_comp φ.surjective (ae_self α g) (hA φ) :))
end ProPGrothendieck.Birational₂
