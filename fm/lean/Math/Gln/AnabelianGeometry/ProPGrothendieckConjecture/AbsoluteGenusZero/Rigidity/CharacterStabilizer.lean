import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.CharacterEigenspace

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
theorem mulAut_inv_mem_of_finiteIndex {P : Type} [Group P] (O : Subgroup P) [O.FiniteIndex] (a : MulAut P) (u : ∀ x ∈ O, a x ∈ O) {y} (m : y ∈ O) : a⁻¹ y ∈ O := by
  have l : O.map a.toMonoidHom ≤ O := Subgroup.map_le_iff_le_comap.2 u
  have i : (O.map a.toMonoidHom).index = O.index := O.index_map_equiv a
  have e := Subgroup.relIndex_mul_index l
  rw [i, mul_eq_right₀ Subgroup.FiniteIndex.index_ne_zero, Subgroup.relIndex_eq_one] at e
  obtain ⟨x, n, rfl⟩ := e m
  simpa using n
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] [Pf P] (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) {O : OpenSubgroup P} (χ : O →* ℂ_[p])
def characterStabilizer₃ : Subgroup (CuspidalAut S) where
  carrier := {α | ∀ x : O, ∃ y : O, y.1 = α.1.1 x ∧ χ y = χ x}
  one_mem' x := ⟨x, rfl, rfl⟩
  mul_mem' {α β} u v x := by
    obtain ⟨y, e, f⟩ := v x
    obtain ⟨z, e', f'⟩ := u y
    exact ⟨z, by rw [e', e]; rfl, f'.trans f⟩
  inv_mem' {α} u x := by
    have : O.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have m := mulAut_inv_mem_of_finiteIndex O.toSubgroup α.1.1 (fun z m => by obtain ⟨y, e, -⟩ := u ⟨z, m⟩; exact e ▸ y.2) x.2
    obtain ⟨y, e, f⟩ := u ⟨_, m⟩
    obtain rfl : y = x := Subtype.ext (by simpa using e)
    exact ⟨⟨_, m⟩, rfl, f.symm⟩
theorem characterStabilizer_apply_mem (α : characterStabilizer₃ S χ) (x : O) : α.1.1.1 x ∈ O := by obtain ⟨y, e, -⟩ := α.2 x; exact e ▸ y.2
def characterStabilizerAction : characterStabilizer₃ S χ →* MulAut O where
  toFun α :=
    { toFun := fun x => ⟨_, characterStabilizer_apply_mem S χ α x⟩
      invFun := fun x => ⟨_, characterStabilizer_apply_mem S χ α⁻¹ x⟩
      left_inv := fun x => Subtype.ext (α.1.1.1.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (α.1.1.1.apply_symm_apply x.1)
      map_mul' := fun x y => Subtype.ext (map_mul α.1.1.1 x.1 y.1) }
  map_one' := rfl
  map_mul' _ _ := rfl
theorem character_characterStabilizerAction (α : characterStabilizer₃ S χ) (x : O) : χ (characterStabilizerAction S χ α x) = χ x := by
  obtain ⟨y, e, f⟩ := α.2 x
  exact (congrArg χ (Subtype.ext e.symm)).trans f
omit [Pf P] in
theorem cuspidalAut_mem_sUnion_cuspidalInertiaGroups (α : CuspidalAut S) {x} (m : x ∈ ⋃₀ CuspidalInertiaGroups S) : α.1.1 x ∈ ⋃₀ CuspidalInertiaGroups S := by
  obtain ⟨_, rfl | ⟨i, q, rfl⟩, m⟩ := m
  · exact ⟨_, Or.inl rfl, by rw [m]; exact map_one _⟩
  · obtain ⟨t, rfl⟩ := m
    have e := α.2.2.2 ⟨_, i, q, fun _ => rfl⟩ t.toAdd
    obtain ⟨j, w, f⟩ := (α.1.2.2 ⟨_, i, q, fun _ => rfl⟩).2
    exact ⟨_, Or.inr ⟨j, w, rfl⟩, _, (e.trans (f _)).symm⟩
end
theorem exists_geometric_restriction_of_le {k F : Type} [Field k] [Field F] [Algebra k F] {M Y : IntermediateField k F} (l : M ≤ Y) (s : Ge Y) : ∃ s' : Ge M, ∀ z, s.1 z = s'.1 z :=
  ⟨⟨{ s.1.toRingEquiv with commutes' := fun x => s.1.commutes ⟨x.1, l x.2⟩ }, (_root_.mem_fixingSubgroup_iff _).2 fun y m => (_root_.mem_fixingSubgroup_iff _).1 s.2 y m⟩, fun _ => rfl⟩
theorem exists_linearEquiv_curveHomProduct {p : ℕ} [Fact p.Prime] {k F N : Type} [Field k] [Field F] [Algebra k F] [Group N] [TopologicalSpace N] (Y : IntermediateField k F) (T : Set N) (f : Ge Y → N)
    (b : Set.BijOn (· ∘ f) (PadicComplexHoms p T) (PadicComplexHoms p (MaxProPUnramifiedKernel Y ∅ p : Set (Ge Y)))) : ∃ Ψ : continuousAdditiveSubmodule p T ≃ₗ[ℂ_[p]] CurveHomProduct p fun _ : Fin 1 => Y, ∀ l s, (l 0).1 s = (Ψ.symm l).1 (f s) := by
  let g : continuousAdditiveSubmodule p T →ₗ[ℂ_[p]] CurveHomProduct p fun _ : Fin 1 => Y :=
    { toFun := fun l _ => ⟨l.1 ∘ f, (mem_span_padicComplexHoms_iff p _).2 (b.1 l.2)⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have i : Function.Bijective g := ⟨fun l l' e => Subtype.ext (b.2.1 l.2 l'.2 (congrArg (fun v => (v 0).1) e)), fun v => by
    obtain ⟨l, m, e⟩ := b.2.2 ((mem_span_padicComplexHoms_iff p _).1 (v 0).2)
    exact ⟨⟨l, m⟩, funext fun j => by obtain rfl := Subsingleton.elim j 0; exact Subtype.ext e⟩⟩
  refine ⟨LinearEquiv.ofBijective g i, fun l s => ?_⟩
  obtain ⟨l, rfl⟩ := (LinearEquiv.ofBijective g i).surjective l
  rw [LinearEquiv.symm_apply_apply]
  rfl
theorem rigidityCharacterPart_of_cappedLevel (di : CappedLevelCompleteCurve) : RigidityCharacterPart := by
  intro p _ n P _ _ _ S F _ _ _ M C h p2 mc O χ Y θ q₀ lc le hs hq hn
  obtain ⟨Z, rfl⟩ : ∃ Z, Y = fun _ => Z := ⟨Y 0, funext fun j => congrArg Y (Subsingleton.elim j 0)⟩
  obtain ⟨cv, f, -, hf, b⟩ := di p n P S F M C h p2 mc Z χ.ker (O.toSubgroup.subtype.comp χ.ker.subtype)
    (O.isOpen.isOpenEmbedding_subtypeVal.comp (lc.isOpen_fiber 1).isOpenEmbedding_subtypeVal) le hs
  obtain ⟨Ψ, hΨ⟩ := exists_linearEquiv_curveHomProduct Z {x : χ.ker | x.1.1 ∈ ⋃₀ CuspidalInertiaGroups S} f b
  obtain ⟨H, η, τ, Φ, a1, a2, a3, a4, a5, a6⟩ := character_part_of_additive_maps_on_ker χ _ (characterStabilizerAction S χ) (fun α => (α.1.2.1.comp continuous_subtype_val).subtype_mk _) (character_characterStabilizerAction S χ)
    (fun α x m => cuspidalAut_mem_sUnion_cuspidalInertiaGroups S α.1 m) Ψ θ q₀ hq hn
  refine ⟨cv, characterStabilizer₃ S χ, H, η, τ, Φ, fun _ => Iff.rfl, a1, fun α l x y e => a2 α l x y (Subtype.ext e), a3, a4, fun δ e => a5 δ fun q => Subtype.ext (e q.1), fun α γ x l s t e => ?_⟩
  obtain ⟨s', u⟩ := exists_geometric_restriction_of_le le s
  obtain ⟨t', v⟩ := exists_geometric_restriction_of_le le t
  rw [hΨ, hΨ]
  refine a6 α l _ _ (Subtype.ext ((hf t t' v).trans ((x.2 s' t' fun z => by rw [← u, ← v, e]).trans ?_)))
  rw [← hf s s' u]
  rfl
end ProPGrothendieck.AbsoluteGenusZero
