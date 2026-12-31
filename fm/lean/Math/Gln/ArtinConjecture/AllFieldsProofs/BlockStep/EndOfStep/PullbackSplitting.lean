import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinAllFieldsProofs.DiscComplexOpenFace
open CategoryTheory Limits

section Pb
variable {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞] [Category 𝒟] [Preadditive 𝒟]

structure KernelSplittingData {U Nb Bb Z : 𝒞} (r₁ : U ⟶ Nb) (rb : U ⟶ Bb) (r₀ : Bb ⟶ Z) where
  s₁ : Nb ⟶ U
  s₀ : Z ⟶ Bb
  θ : Bb ⟶ U
  h₁ : s₁ ≫ r₁ = 𝟙 _
  h₀ : s₀ ≫ r₀ = 𝟙 _
  i : (𝟙 _ - r₀ ≫ s₀) ≫ θ ≫ r₁ = 0
  ii : (𝟙 _ - r₀ ≫ s₀) ≫ θ ≫ rb = 𝟙 _ - r₀ ≫ s₀
  iii : (𝟙 _ - r₁ ≫ s₁) ≫ rb ≫ θ = 𝟙 _ - r₁ ≫ s₁

def KernelSplittingData.map (G : 𝒞 ⥤ 𝒟) [G.Additive] {U Nb Bb Z : 𝒞} {r₁ : U ⟶ Nb} {rb : U ⟶ Bb} {r₀ : Bb ⟶ Z} (d : KernelSplittingData r₁ rb r₀) :
    KernelSplittingData (G.map r₁) (G.map rb) (G.map r₀) where
  s₁ := G.map d.s₁
  s₀ := G.map d.s₀
  θ := G.map d.θ
  h₁ := by rw [← G.map_comp, d.h₁, G.map_id]
  h₀ := by rw [← G.map_comp, d.h₀, G.map_id]
  i := by
    have := congrArg G.map d.i
    simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] using this
  ii := by
    have := congrArg G.map d.ii
    simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id] using this
  iii := by
    have := congrArg G.map d.iii
    simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id] using this
end Pb

theorem KernelSplittingData.inj {R : Type} [CommRing R] {U Nb Bb Z : ModuleCat R} {r₁ : U ⟶ Nb} {rb : U ⟶ Bb} {r₀ : Bb ⟶ Z} (d : KernelSplittingData r₁ rb r₀)
    (z : U) (h₁ : r₁.hom z = 0) (hb : rb.hom z = 0) : z = 0 := by
  have := congrArg (fun f : U ⟶ U => f.hom z) d.iii
  simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, h₁, map_zero, sub_zero, hb] at this
  exact this.symm

theorem KernelSplittingData.surj {R : Type} [CommRing R] {U Nb Bb Z : ModuleCat R} {r₁ : U ⟶ Nb} {rb : U ⟶ Bb} {r₀ : Bb ⟶ Z} (d : KernelSplittingData r₁ rb r₀)
    (w : Bb) (h₀ : r₀.hom w = 0) : ∃ z, r₁.hom z = 0 ∧ rb.hom z = w := by
  have e1 := congrArg (fun f : Bb ⟶ Nb => f.hom w) d.i
  have e2 := congrArg (fun f : Bb ⟶ Bb => f.hom w) d.ii
  simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply, h₀, map_zero, sub_zero] at e1 e2
  exact ⟨d.θ.hom w, e1, e2⟩

theorem kernelSplittingData_of {R : Type} [CommRing R] {U Nb Bb Z Z' : ModuleCat R} (r₁ : U ⟶ Nb) (rb : U ⟶ Bb) (r₀ : Bb ⟶ Z) (r₀' : Nb ⟶ Z')
    (sq : ∀ z, r₀.hom (rb.hom z) = 0 ↔ r₀'.hom (r₁.hom z) = 0) (s₁ : IsSplitEpi r₁) (s₀ : IsSplitEpi r₀)
    (inj : ∀ z, r₁.hom z = 0 → rb.hom z = 0 → z = 0) (surj : ∀ w, r₀.hom w = 0 → ∃ z, r₁.hom z = 0 ∧ rb.hom z = w) :
    Nonempty (KernelSplittingData r₁ rb r₀) := by
  obtain ⟨t₁⟩ := s₁.exists_splitEpi
  obtain ⟨t₀⟩ := s₀.exists_splitEpi
  have id₁ : ∀ v, r₁.hom (t₁.section_.hom v) = v := fun v => by
    have := congrArg (fun f : Nb ⟶ Nb => f.hom v) t₁.id
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at this
    exact this
  have id₀ : ∀ v, r₀.hom (t₀.section_.hom v) = v := fun v => by
    have := congrArg (fun f : Z ⟶ Z => f.hom v) t₀.id
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at this
    exact this
  let K₁ := LinearMap.ker r₁.hom
  let K₀ := LinearMap.ker r₀.hom
  have mapsTo : ∀ z ∈ K₁, rb.hom z ∈ K₀ := fun z hz => by
    simp only [K₁, K₀, LinearMap.mem_ker] at hz ⊢
    exact (sq z).2 (by rw [hz, map_zero])
  let ψ : K₁ →ₗ[R] K₀ := rb.hom.restrict mapsTo
  have hψ : Function.Bijective ψ := by
    refine ⟨fun a a' e => ?_, fun w => ?_⟩
    · have : a.1 - a'.1 = 0 := inj _ (by rw [map_sub, a.2, a'.2, sub_zero]) (by
        have := congrArg Subtype.val e
        simp only [ψ, LinearMap.restrict_apply] at this
        rw [map_sub, this, sub_self])
      exact Subtype.ext (sub_eq_zero.1 this)
    · obtain ⟨z, h₁, hb⟩ := surj w.1 w.2
      exact ⟨⟨z, h₁⟩, Subtype.ext (by simpa [ψ] using hb)⟩
  let e := LinearEquiv.ofBijective ψ hψ
  let P₀ : Bb →ₗ[R] Bb := LinearMap.id - t₀.section_.hom ∘ₗ r₀.hom
  have P₀mem : ∀ w, P₀ w ∈ K₀ := fun w => by
    simp [P₀, K₀, id₀]
  let θ : Bb →ₗ[R] U := K₁.subtype ∘ₗ e.symm.toLinearMap ∘ₗ P₀.codRestrict K₀ P₀mem
  have P₀fix : ∀ w ∈ K₀, P₀ w = w := fun w hw => by
    simp only [K₀, LinearMap.mem_ker] at hw
    simp [P₀, hw]
  have θK : ∀ w, θ w ∈ K₁ := fun w => (e.symm _).2
  have rbθ : ∀ w, rb.hom (θ w) = P₀ w := fun w => by
    have := congrArg Subtype.val (e.apply_symm_apply (P₀.codRestrict K₀ P₀mem w))
    exact this
  refine ⟨⟨t₁.section_, t₀.section_, ModuleCat.ofHom θ, t₁.id, t₀.id, ?_, ?_, ?_⟩⟩
  · ext w
    have := LinearMap.mem_ker.1 (θK (w - t₀.section_.hom (r₀.hom w)))
    simpa using this
  · ext w
    simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, ModuleCat.hom_ofHom]
    rw [rbθ]
    exact P₀fix _ (P₀mem w)
  · ext z
    simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, ModuleCat.hom_ofHom]
    have hz : z - t₁.section_.hom (r₁.hom z) ∈ K₁ := by simp [K₁, id₁]
    have hP : P₀ (rb.hom (z - t₁.section_.hom (r₁.hom z))) = ψ ⟨_, hz⟩ := P₀fix _ (mapsTo _ hz)
    have : P₀.codRestrict K₀ P₀mem (rb.hom (z - t₁.section_.hom (r₁.hom z))) = e ⟨_, hz⟩ := Subtype.ext hP
    simp only [θ, LinearMap.comp_apply, this, LinearEquiv.coe_coe, e.symm_apply_apply, Submodule.subtype_apply]

theorem piMod_apply {I : Type} {R : I → Type} [∀ i, CommRing (R i)] {M N : ∀ i, ModuleCat (R i)} (f : ∀ i, M i ⟶ N i) (y : ArtinAllFields.OperatorCalculus.piMod.obj M) (i : I) :
    (ArtinAllFields.OperatorCalculus.piMod.map f).hom y i = (f i).hom (y i) := rfl

def KernelSplittingData.pi {I : Type} {R : I → Type} [∀ i, CommRing (R i)] {U Nb Bb Z : ∀ i, ModuleCat (R i)} {r₁ : ∀ i, U i ⟶ Nb i}
    {rb : ∀ i, U i ⟶ Bb i} {r₀ : ∀ i, Bb i ⟶ Z i} (d : ∀ i, KernelSplittingData (r₁ i) (rb i) (r₀ i)) :
    KernelSplittingData (ArtinAllFields.OperatorCalculus.piMod.map r₁ : ArtinAllFields.OperatorCalculus.piMod.obj U ⟶ ArtinAllFields.OperatorCalculus.piMod.obj Nb) (ArtinAllFields.OperatorCalculus.piMod.map rb) (ArtinAllFields.OperatorCalculus.piMod.map r₀) where
  s₁ := ArtinAllFields.OperatorCalculus.piMod.map fun i => (d i).s₁
  s₀ := ArtinAllFields.OperatorCalculus.piMod.map fun i => (d i).s₀
  θ := ArtinAllFields.OperatorCalculus.piMod.map fun i => (d i).θ
  h₁ := by
    ext y; funext i
    have := congrArg (fun f => ModuleCat.Hom.hom f (y i)) (d i).h₁
    simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply] at this ⊢
    exact this
  h₀ := by
    ext y; funext i
    have := congrArg (fun f => ModuleCat.Hom.hom f (y i)) (d i).h₀
    simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply] at this ⊢
    exact this
  i := by
    ext y; funext i
    have := congrArg (fun f => ModuleCat.Hom.hom f (y i)) (d i).i
    simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply] at this ⊢
    exact this
  ii := by
    ext y; funext i
    have := congrArg (fun f => ModuleCat.Hom.hom f (y i)) (d i).ii
    simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply] at this ⊢
    exact this
  iii := by
    ext y; funext i
    have := congrArg (fun f => ModuleCat.Hom.hom f (y i)) (d i).iii
    simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply] at this ⊢
    exact this

end ArtinAllFieldsProofs.DiscComplexOpenFace
