import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.StageFunctors
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiscComplexOpenFace
open CategoryTheory Limits ArtinAllFields.EF.Sh

variable {A : Type} [CommRing A]

theorem isSplit_ker {Y Z : ArtinAllFields.CyclicPatchedModules.Cx A} {r : Y ⟶ Z} (h : ∀ k, IsSplitEpi (r.f k)) : ArtinAllFields.CyclicPatchedModules.IsSplit (kernel.ι r) r :=
  ⟨kernel.condition r, fun k =>
    have t := (h k).exists_splitEpi.some
    have s := ShortComplex.Splitting.ofExactOfSection _ ((ShortComplex.exact_kernel r).map (HomologicalComplex.eval _ _ k)) t.section_
      t.id ((HomologicalComplex.eval _ _ k).map_mono (kernel.ι r))
    ⟨s.r, s.s, s.f_r, s.s_g, s.id⟩⟩

theorem ker_injective {Y Z : ArtinAllFields.CyclicPatchedModules.Cx A} (r : Y ⟶ Z) (k : ℤ) : Function.Injective ((kernel.ι r).f k).hom :=
  (ModuleCat.mono_iff_injective _).1 ((HomologicalComplex.eval _ _ k).map_mono (kernel.ι r))

theorem ker_exact {Y Z : ArtinAllFields.CyclicPatchedModules.Cx A} (r : Y ⟶ Z) (k : ℤ) {z : Y.X k} (hz : (r.f k).hom z = 0) : ∃ y, ((kernel.ι r).f k).hom y = z :=
  (ShortComplex.moduleCat_exact_iff _).1 ((ShortComplex.exact_kernel r).map (HomologicalComplex.eval _ _ k)) z hz

theorem ker_comp {Y Z : ArtinAllFields.CyclicPatchedModules.Cx A} (r : Y ⟶ Z) (k : ℤ) (y) : (r.f k).hom (((kernel.ι r).f k).hom y) = 0 := by
  have := congrArg (fun f : _ ⟶ _ => (f.f k).hom y) (kernel.condition r)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, HomologicalComplex.zero_f_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at this
  exact this

theorem betti_unit {Y : ArtinAllFields.OperatorCalculus.Cx A} {u c : A} (hc : IsUnit c) {r : ℤ → ℕ} (h : Betti (u * c) Y r) : Betti u Y r := fun i =>
  (h i).imp fun k hk => ArtinAllFields.OperatorCalculus.RankAt.of_smul (a := c ^ k) (by rwa [smul_smul, ← mul_pow, mul_comm]) (by simpa using hc.pow k)

theorem ends_of {Zu Zb Znb Z0 : ArtinAllFields.CyclicPatchedModules.Cx A} (r₁ : Zu ⟶ Znb) (rb : Zu ⟶ Zb) (r₀ : Zb ⟶ Z0) (r₀' : Znb ⟶ Z0)
    (sq : rb ≫ r₀ = r₁ ≫ r₀') (s₁ : ∀ k, IsSplitEpi (r₁.f k)) (s₀ : ∀ k, IsSplitEpi (r₀.f k))
    (inj : ∀ k z, (r₁.f k).hom z = 0 → (rb.f k).hom z = 0 → z = 0)
    (surj : ∀ k w, (r₀.f k).hom w = 0 → ∃ z, (r₁.f k).hom z = 0 ∧ (rb.f k).hom z = w)
    {u c : A} (hc : IsUnit c) (bt : ∃ r, Betti (u * c) (kernel r₀) r) :
    (∃ r, Betti u (kernel r₁) r) ∧ ArtinAllFields.CyclicPatchedModules.IsSplit (kernel.ι r₁) r₁ ∧ ArtinAllFields.CyclicPatchedModules.IsSplit (kernel.ι r₁ ≫ rb) r₀ := by
  have sqk : ∀ k z, (r₀.f k).hom ((rb.f k).hom z) = (r₀'.f k).hom ((r₁.f k).hom z) := fun k z => by
    have := congrArg (fun f : _ ⟶ _ => (f.f k).hom z) sq
    simpa using this
  have fi : ∀ k, Function.Injective ((kernel.ι r₁ ≫ rb).f k).hom := fun k => by
    rw [injective_iff_map_eq_zero]
    intro y hy
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hy
    exact ker_injective r₁ k (by rw [inj k _ (ker_comp r₁ k y) hy, map_zero])
  have fe : ∀ k, Function.Exact ((kernel.ι r₁ ≫ rb).f k).hom (r₀.f k).hom := fun k w => by
    constructor
    · intro hw
      obtain ⟨z, h₁, hb⟩ := surj k w hw
      obtain ⟨y, rfl⟩ := ker_exact r₁ k h₁
      exact ⟨y, by simpa using hb⟩
    · rintro ⟨y, rfl⟩
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
      rw [sqk, ker_comp, map_zero]
  refine ⟨?_, isSplit_ker s₁, ArtinAllFields.EF.BlockStep₂.PatchedFunctors.isSplit_of fun k => ArtinAllFields.EF.BlockStep₂.PatchedFunctors.Spl.of (fi k) (fe k) ?_⟩
  · obtain ⟨r, h⟩ := bt
    let ψ : kernel r₁ ⟶ kernel r₀ := kernel.lift r₀ (kernel.ι r₁ ≫ rb) (by rw [Category.assoc, sq, ← Category.assoc, kernel.condition, zero_comp])
    have hψ : ∀ k y, ((kernel.ι r₀).f k).hom ((ψ.f k).hom y) = ((kernel.ι r₁ ≫ rb).f k).hom y := fun k y => by
      have := congrArg (fun f : _ ⟶ _ => (f.f k).hom y) (kernel.lift_ι r₀ (kernel.ι r₁ ≫ rb) (by rw [Category.assoc, sq, ← Category.assoc, kernel.condition, zero_comp]))
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at this
      exact this
    have bij : ∀ k, Function.Bijective (ψ.f k).hom := fun k => by
      refine ⟨fun y y' e => fi k (by rw [← hψ, ← hψ, e]), fun y' => ?_⟩
      obtain ⟨y, hy⟩ := ((fe k) (((kernel.ι r₀).f k).hom y')).1 (ker_comp r₀ k y')
      exact ⟨y, ker_injective r₀ k (by rw [hψ, hy])⟩
    have : ∀ k, IsIso (ψ.f k) := fun k => (LinearEquiv.ofBijective _ (bij k)).toModuleIso.isIso_hom
    have : IsIso ψ := HomologicalComplex.Hom.isIso_of_components ψ
    exact ⟨r, betti_unit hc (Betti.retract h (f := inv ψ) (g := ψ) (k := 0) ⟨Homotopy.ofEq (by simp)⟩)⟩
  · obtain ⟨t⟩ := (s₀ k).exists_splitEpi
    exact ⟨t.section_.hom, by rw [← ModuleCat.hom_comp, t.id, ModuleCat.hom_id]⟩

end ArtinAllFieldsProofs.DiscComplexOpenFace
