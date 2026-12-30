import Mathlib

namespace ArtinSoluble.C.Zeta.MixedLevelCochains
open Function
variable {X F : Type} [Field F]

theorem projective_of_injective {D L : Type} [AddCommGroup D] [AddCommGroup L] [Module.Projective ℤ L] (f : D →+ L)
    (hf : Injective f) : Module.Projective ℤ D := by
  obtain ⟨π, sur⟩ : ∃ π : (D →₀ ℤ) →+ D, Surjective π :=
    ⟨(Finsupp.linearCombination ℤ id).toAddMonoidHom, Finsupp.linearCombination_id_surjective ℤ D⟩
  obtain ⟨j, inj⟩ : ∃ j : (D →₀ ℤ) →+ D → ℚ, Injective j :=
    ⟨.mk' (fun x d => x d) fun _ _ => by ext; simp, fun x y h => Finsupp.ext fun d => Int.cast_injective (congrFun h d)⟩
  let q := QuotientAddGroup.mk' (π.ker.map j)
  have sq : Surjective q := QuotientAddGroup.mk'_surjective _
  let _ : DivisibleBy (_ ⧸ π.ker.map j) ℤ := sq.divisibleBy q fun _ _ => map_zsmul q _ _
  obtain ⟨g, hg⟩ : ∃ g : D →+ _, ∀ x, g (π x) = q (j x) :=
    ⟨π.liftOfSurjective sur ⟨q.comp j, fun x h => (QuotientAddGroup.eq_zero_iff _).2 ⟨x, h, rfl⟩⟩, by simp⟩
  obtain ⟨g, rfl⟩ := (Module.Baer.of_divisible _).extension_property_addMonoidHom f hf g
  obtain ⟨G, hG⟩ := Module.projective_lifting_property q.toIntLinearMap g.toIntLinearMap sq
  have (d : D) : ∃ x, j x = G (f d) ∧ π x = d := by
    obtain ⟨x, rfl⟩ := sur d
    obtain ⟨y, h : π y = 0, e⟩ := QuotientAddGroup.eq.1 ((LinearMap.congr_fun hG (f (π x))).trans (hg x)).symm
    exact ⟨x + y, by simp [e], by simp [h]⟩
  choose s h1 h2 using this
  exact .of_split (AddMonoidHom.mk' s fun a b => inj (by simp [h1])).toIntLinearMap π.toIntLinearMap (LinearMap.ext h2)

theorem projective (D : AddSubgroup (X → ℤ)) (h : ∀ a ∈ D, (Set.range a).Finite) : Module.Projective ℤ D := by
  have : Module.Free ℤ (LocallyConstant (Ultrafilter X) ℤ) := LocallyConstant.freeOfProfinite (Profinite.of (Ultrafilter X))
  have (a : D) : ∃ l : LocallyConstant (Ultrafilter X) ℤ, ∀ x, l (pure x) = a.1 x := by
    have := (h a a.2).to_subtype
    exact ⟨⟨_, (IsLocallyConstant.iff_continuous _).2 (continuous_ultrafilter_extend (Set.rangeFactorization a.1)).subtype_val⟩,
      by simp⟩
  choose l hl using this
  refine projective_of_injective (.mk' l fun a b => DFunLike.coe_injective <|
    denseRange_pure.equalizer (l _).continuous (l a + l b).continuous (by ext; simp [hl])) fun a b (e : l a = l b) => ?_
  ext; rw [← hl, e, hl]

open TensorProduct in
theorem exists_linear [CharZero F] {D : AddSubgroup (X → ℤ)} (E : D →+ F) :
    ∃ L : (X → F) →ₗ[F] F, ∀ a : D, L (fun x => a.1 x) = E a := by
  classical
  obtain ⟨E, rfl⟩ := (Module.Baer.of_divisible F).extension_property_addMonoidHom
    (((Int.castAddHom ℚ).compLeft X).comp D.subtype) (Int.cast_injective.comp_left.comp Subtype.val_injective) E
  let i := piScalarRightHom ℚ F F X
  let b := Module.Free.chooseBasis ℚ F
  have : ∀ t j x, equivFinsuppOfBasisLeft (N := X → ℚ) b t j x = b.repr (i t x) j := fun t j x => by
    induction t <;> simp_all [i, mul_comm]
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun s t e =>
    (equivFinsuppOfBasisLeft b).injective (by ext; rw [this, this, e]))
  refine ⟨E.toRatLinearMap.liftBaseChange F ∘ₗ r, fun a => ?_⟩
  rw [show (fun x => (a.1 x : F)) = i (1 ⊗ₜ fun x => (a.1 x : ℚ)) by simp [i], LinearMap.comp_apply, ← r.comp_apply, hr]
  simp; rfl

open Classical in
noncomputable def isVal (c x : F) : ℤ := if x = c ∧ c ≠ 0 then 1 else 0

@[simp] theorem isVal_zero (c : F) : isVal c 0 = 0 := if_neg fun h => h.2 h.1.symm

theorem sum_isVal {φ : X → F} (h : (Set.range φ).Finite) (z : X) : ∑ c ∈ h.toFinset, c * isVal c (φ z) = φ z := by
  rw [Finset.sum_eq_single_of_mem (φ z) (by simp) fun c _ e => by simp [isVal, e.symm]]
  by_cases e : φ z = 0 <;> simp [isVal, e]

theorem apply_eq_sum {F' : Type} [Field F'] (ι : F →+* F') (L : (X → F') →ₗ[F'] F') {φ : X → F} (h : (Set.range φ).Finite) :
    L (ι ∘ φ) = ∑ c ∈ h.toFinset, ι c * L fun z => isVal c (φ z) := by
  simp only [← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1; ext z; simpa using congr(ι $(sum_isVal h z)).symm

theorem finite_of_code {Y Q : Type} [Finite Q] {s : Set X} {f : X → Y} (c : X → Q)
    (h : ∀ x ∈ s, ∀ y ∈ s, c x = c y → f x = f y) : (f '' s).Finite := by
  refine (Set.finite_iUnion (f := fun q => f '' {x ∈ s | c x = q}) fun q => Set.Subsingleton.finite ?_).subset ?_
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact h x hx.1 y hy.1 (hx.2.trans hy.2.symm)
  · rintro _ ⟨x, hx, rfl⟩; exact Set.mem_iUnion.2 ⟨_, x, ⟨hx, rfl⟩, rfl⟩

open Filter in
theorem exists_glue {V : Type} [AddCommGroup V] [Module F V] (L : ℕ → V →ₗ[F] F) :
    ∃ Z : V →ₗ[F] F, ∀ v c, (∀ᶠ j in atTop, L j v = c) → Z v = c := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero (α := Germ (atTop : Filter ℕ) F))
  refine ⟨l ∘ₗ ⟨⟨Germ.ofFun, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ LinearMap.pi L, fun v c h => ?_⟩
  exact (congrArg l (a₂ := c • 1) (Germ.coe_eq.2 (h.mono fun j e => by simpa))).trans (by simp [hl])

end ArtinSoluble.C.Zeta.MixedLevelCochains
