import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.EndOfStep.SplitRestrictions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiscComplexOpenFace.EndsBetti2X
open CategoryTheory Limits ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

theorem betti_iso {A : Type} [CommRing A] {u : A} {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {r : ℤ → ℕ} (h : Betti u Y r) (E : Y ≅ Y') : Betti u Y' r :=
  Betti.retract h (f := E.hom) (g := E.inv) (k := 0) ⟨Homotopy.ofEq (by simp)⟩

theorem betti_ker_coeff {A A' : Type} [CommRing A] [CommRing A'] {φ : A →+* A'} (C : ArtinAllFields.OperatorCalculus.Coeff φ) {Y Z : ArtinAllFields.OperatorCalculus.Cx A} (f : Y ⟶ Z)
    (hs : ∀ k, IsSplitEpi (f.f k)) {u : A} {r : ℤ → ℕ} (h : Betti u (kernel f) r) : Betti (φ u) (kernel (C.cx.map f)) r := by
  have hC : C.cx.map (kernel.ι f) ≫ C.cx.map f = 0 := by rw [← Functor.map_comp, kernel.condition, Functor.map_zero]
  let ψ : C.cx.obj (kernel f) ⟶ kernel (C.cx.map f) := kernel.lift _ (C.cx.map (kernel.ι f)) hC
  have hψ : ∀ k y, ((kernel.ι (C.cx.map f)).f k).hom ((ψ.f k).hom y) = ((C.cx.map (kernel.ι f)).f k).hom y := fun k y => by
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg (fun g => HomologicalComplex.Hom.f g k) (kernel.lift_ι _ (C.cx.map (kernel.ι f)) hC))) y
    simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] using this
  have bij : ∀ k, Function.Bijective (ψ.f k).hom := fun k => by
    obtain ⟨-, sp⟩ := isSplit_ker hs
    obtain ⟨ρ, σ, h1, -, h3⟩ := sp k
    let ρ' : (C.cx.obj Y).X k ⟶ (C.cx.obj (kernel f)).X k := C.F.map ρ
    let σ' : (C.cx.obj Z).X k ⟶ (C.cx.obj Y).X k := C.F.map σ
    have E1 : (C.cx.map (kernel.ι f)).f k ≫ ρ' = 𝟙 _ := by
      change C.F.map ((kernel.ι f).f k) ≫ C.F.map ρ = 𝟙 _
      rw [← C.F.map_comp, h1, C.F.map_id]
    have E3 : ρ' ≫ (C.cx.map (kernel.ι f)).f k + (C.cx.map f).f k ≫ σ' = 𝟙 _ := by
      change C.F.map ρ ≫ C.F.map ((kernel.ι f).f k) + C.F.map (f.f k) ≫ C.F.map σ = 𝟙 _
      rw [← C.F.map_comp, ← C.F.map_comp, ← C.F.map_add, h3, C.F.map_id]
    have e1 : ∀ y, ρ'.hom (((C.cx.map (kernel.ι f)).f k).hom y) = y := fun y => by
      have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom E1) y
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] using this
    have e3 : ∀ y, ((C.cx.map (kernel.ι f)).f k).hom (ρ'.hom y) + σ'.hom (((C.cx.map f).f k).hom y) = y := fun y => by
      have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom E3) y
      simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] using this
    refine ⟨fun y y' e => ?_, fun z => ?_⟩
    · have := congrArg ρ'.hom (congrArg ((kernel.ι (C.cx.map f)).f k).hom e)
      rwa [hψ, hψ, e1, e1] at this
    · have hz : ((C.cx.map f).f k).hom (((kernel.ι (C.cx.map f)).f k).hom z) = 0 := ker_comp (C.cx.map f) k z
      refine ⟨ρ'.hom (((kernel.ι (C.cx.map f)).f k).hom z), ker_injective _ k ?_⟩
      rw [hψ]
      have := e3 (((kernel.ι (C.cx.map f)).f k).hom z)
      rwa [hz, map_zero, add_zero] at this
  have : ∀ k, IsIso (ψ.f k) := fun k => (LinearEquiv.ofBijective _ (bij k)).toModuleIso.isIso_hom
  have : IsIso ψ := HomologicalComplex.Hom.isIso_of_components ψ
  exact betti_iso (h.coeff C) (asIso ψ)

theorem betti_kernel_patch_comp {A A' : Type} [CommRing A] [CommRing A'] {R : ℕ → Type} [∀ j, CommRing (R j)] (x : StageRingProduct R →+* A) (g : A →+* A')
    {Y Z : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (φ : Y ⟶ Z) (hs : ∀ k, IsSplitEpi (((patchingFunctor x).map φ).f k)) {u : A} {r : ℤ → ℕ}
    (h : Betti u (kernel ((patchingFunctor x).map φ)) r) : Betti (g u) (kernel ((patchingFunctor (g.comp x)).map φ)) r := by
  obtain ⟨e⟩ := ArtinAllFields.EF.Sh.Tot.tens_comp x g
  have h' := betti_ker_coeff (ArtinAllFields.OperatorCalculus.tens g) _ hs h
  exact betti_iso h' (kernel.mapIso _ _ (e.app _) (e.app _) (e.hom.naturality (ArtinAllFields.OperatorCalculus.piMap φ)))

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [ArtinAllFields.IsCoef p W]
  {C : Ctx F W} {𝔯 : Rings p W} {𝔒 : Type} [CommRing 𝔒]

theorem openFace_baseChange_betti (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) (b : Bool) {u : 𝔡.w.rings.Λ} {r : ℤ → ℕ}
    (h : Betti u (kernel ((patchRes _ _ 𝔡.w.rings.x _ (fun _ => allow_le _ _ (Set.empty_subset {b}))).app (𝔡.test P.π) :
      (C.D.bcx 𝔡.w.rings.x (C.D.faces n 1 C.S {b}) (𝔡.w.datum P.y) (up P.B)).obj (𝔡.test P.π) ⟶
        (C.D.bcx 𝔡.w.rings.x (C.D.faces n 1 C.S ∅) (𝔡.w.datum P.y) (up P.B)).obj (𝔡.test P.π))) r) :
    Betti (𝔡.g u) (kernel ((patchRes _ _ (𝔡.g.comp 𝔡.w.rings.x) _ (fun _ => allow_le _ _ (Set.empty_subset {b}))).app (𝔡.test P.π) :
      (C.D.bcx (𝔡.g.comp 𝔡.w.rings.x) (C.D.faces n 1 C.S {b}) (𝔡.w.datum P.y) (up P.B)).obj (𝔡.test P.π) ⟶
        (C.D.bcx (𝔡.g.comp 𝔡.w.rings.x) (C.D.faces n 1 C.S ∅) (𝔡.w.datum P.y) (up P.B)).obj (𝔡.test P.π))) r := by
  have hs : ∀ k, IsSplitEpi (((patchRes _ _ 𝔡.w.rings.x _ (fun _ => allow_le _ _ (Set.empty_subset {b}))).app (𝔡.test P.π) :
      (C.D.bcx 𝔡.w.rings.x (C.D.faces n 1 C.S {b}) (𝔡.w.datum P.y) (up P.B)).obj (𝔡.test P.π) ⟶
        (C.D.bcx 𝔡.w.rings.x (C.D.faces n 1 C.S ∅) (𝔡.w.datum P.y) (up P.B)).obj (𝔡.test P.π)).f k) := fun k => by
    have := piMod_splitEpi _ fun i => isSplitEpi_stageRestriction P 𝔡 (Set.empty_subset {b}) i k
    exact (inferInstance : IsSplitEpi ((ArtinAllFields.OperatorCalculus.tens 𝔡.w.rings.x).F.map (ArtinAllFields.OperatorCalculus.piMod.map fun i => (stageRestriction 𝔡 P.B P.y P.π (Set.empty_subset {b}) i).f k)))
  exact betti_kernel_patch_comp 𝔡.w.rings.x 𝔡.g _ hs h

end ArtinAllFieldsProofs.DiscComplexOpenFace.EndsBetti2X
