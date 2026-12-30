import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedTensorProduct.Statements
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedTensorProduct.LocalizedBifunctorShift
section
open CategoryTheory Limits Pretriangulated CochainComplex
noncomputable section
namespace EtaleDuality.B
namespace TriangleFromShortExact

theorem mono_inr_id {C : Type*} [Category* C] [Abelian C] (X : CochainComplex C ℤ) :
    Mono (mappingCone.inr (𝟙 X)) := by
  have : ∀ n, Mono ((mappingCone.inr (𝟙 X)).f n) := fun n =>
    mono_of_mono_fac (mappingCone.inr_f_snd_v (𝟙 X) n)
  exact HomologicalComplex.mono_of_mono_f _ this

theorem isZero_Q_cone_id {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (X : CochainComplex C ℤ) : IsZero (DerivedCategory.Q.obj (mappingCone (𝟙 X))) := by
  refine Triangle.isZero₃_of_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished (𝟙 X)) ?_
  change IsIso (DerivedCategory.Q.map (𝟙 X))
  rw [CategoryTheory.Functor.map_id]
  infer_instance

theorem isIso_Q_fst {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (Y Z : CochainComplex C ℤ) (hZ : IsZero (DerivedCategory.Q.obj Z)) :
    IsIso (DerivedCategory.Q.map (biprod.fst : Y ⊞ Z ⟶ Y)) := by
  refine ⟨DerivedCategory.Q.map biprod.inl, ?_, ?_⟩
  · rw [← CategoryTheory.Functor.map_comp]
    have h : (biprod.fst : Y ⊞ Z ⟶ Y) ≫ biprod.inl = 𝟙 _ - biprod.snd ≫ biprod.inr := by
      rw [← biprod.total]; abel
    rw [h, CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_id]
    have : DerivedCategory.Q.map (biprod.snd : Y ⊞ Z ⟶ Z) = 0 := hZ.eq_of_tgt _ _
    rw [this]; simp
  · rw [← CategoryTheory.Functor.map_comp, biprod.inl_fst, CategoryTheory.Functor.map_id]

theorem exists_shortExact_of_distinguished {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (R : Pretriangulated.Triangle (DerivedCategory C))
    (hR : R ∈ Pretriangulated.distinguishedTriangles) :
    ∃ (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact),
      Nonempty (R ≅ DerivedCategory.triangleOfSES hS) := by
  obtain ⟨X, Y, f, ⟨e⟩⟩ := (DerivedCategory.mem_distTriang_iff R).1 hR
  have hi := mono_inr_id X
  let f' : X ⟶ Y ⊞ mappingCone (𝟙 X) := biprod.lift f (mappingCone.inr (𝟙 X))
  have hf' : Mono f' := mono_of_mono_fac (biprod.lift_snd f (mappingCone.inr (𝟙 X)))
  let S : ShortComplex (CochainComplex C ℤ) :=
    ShortComplex.mk f' (cokernel.π f') (cokernel.condition f')
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel f'
      mono_f := hf'
      epi_g := inferInstanceAs (Epi (cokernel.π f')) }
  have hfst := isIso_Q_fst Y _ (isZero_Q_cone_id X)
  let ea : Arrow.mk (DerivedCategory.Q.map f') ≅ Arrow.mk (DerivedCategory.Q.map f) :=
    Arrow.isoMk (Iso.refl _) (asIso (DerivedCategory.Q.map biprod.fst)) (by
      dsimp
      rw [← CategoryTheory.Functor.map_comp, biprod.lift_fst]
      simp)
  obtain ⟨e', -, -⟩ := exists_iso_of_arrow_iso _ _
    (DerivedCategory.mappingCone_triangle_distinguished f)
    (DerivedCategory.triangleOfSES_distinguished hS) ea.symm
  exact ⟨S, hS, ⟨e ≪≫ e'⟩⟩

end TriangleFromShortExact
end EtaleDuality.B
end
end
section
open CategoryTheory Limits DerivedCategory EtaleCohomologyTheory ZeroObject
noncomputable section
namespace EtaleDuality.B
namespace AcyclicUniversalArrow
variable {C : Type*} [Category* C] [Abelian C]

theorem ext_null {A B I : CochainComplex C ℤ} (j : A ⟶ B) (hj : ∀ n, Mono (j.f n)) (hI : ∀ n, Injective (I.X n))
    (g : A ⟶ I) (H : Homotopy g 0) : ∃ h : B ⟶ I, j ≫ h = g := by
  refine ⟨Homotopy.nullHomotopicMap' (fun i k _ => Injective.factorThru (H.hom i k) (j.f i)), ?_⟩
  ext n
  have h1 : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
  have h2 : (ComplexShape.up ℤ).Rel n (n + 1) := by simp
  rw [HomologicalComplex.comp_f, Homotopy.nullHomotopicMap'_f h1 h2, H.comm n, dNext_eq _ h2, prevD_eq _ h1]
  simp only [Preadditive.comp_add, HomologicalComplex.Hom.comm_assoc, Injective.comp_factorThru,
    Injective.comp_factorThru_assoc, HomologicalComplex.zero_f, add_zero]

variable {Φ R : CochainComplex C ℤ ⥤ CochainComplex C ℤ} (adj : Φ ⊣ R) [Φ.Additive]
  (hm : ∀ {A B : CochainComplex C ℤ} (f : A ⟶ B), Mono f → Mono (Φ.map f))

include hm in
theorem key {I : CochainComplex C ℤ} (hI : ∀ n, Injective (I.X n)) {M : CochainComplex C ℤ} (f : M ⟶ R.obj I)
    (H : Homotopy ((adj.homEquiv _ _).symm f) 0) : Nonempty (Homotopy f 0) := by
  have hc : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j := fun j => ⟨j - 1, by simp⟩
  let i := HomologicalComplex.homotopyCofiber.inr (𝟙 M)
  have : Mono i := by
    have : ∀ n, Mono (i.f n) := fun n => by
      have := HomologicalComplex.homotopyCofiber.inrX_sndX (𝟙 M) n
      exact mono_of_mono_fac this
    exact HomologicalComplex.mono_of_mono_f _ this
  have hmi : Mono (Φ.map i) := hm i this
  obtain ⟨h, hh⟩ := ext_null (Φ.map i) (fun n => (HomologicalComplex.eval _ _ n).map_mono _) hI _ H
  have e : i ≫ adj.homEquiv _ _ h = f := by
    rw [← adj.homEquiv_naturality_left, hh, Equiv.apply_symm_apply]
  refine ⟨Homotopy.trans (Homotopy.ofEq ?_)
    (((HomologicalComplex.homotopyCofiber.inrCompHomotopy (𝟙 M) hc).compRight (adj.homEquiv _ _ h)).trans
      (Homotopy.ofEq (by simp)))⟩
  rw [← e]; simp [i]

include adj hm in
theorem isKInjective_rightAdjoint (hac : ∀ M : CochainComplex C ℤ, M.Acyclic → (Φ.obj M).Acyclic) (I : CochainComplex C ℤ)
    (hI : ∀ n, Injective (I.X n)) [I.IsKInjective] : (R.obj I).IsKInjective :=
  ⟨fun f hM => key adj hm hI f (CochainComplex.IsKInjective.homotopyZero _ (hac _ hM))⟩

omit [Φ.Additive] in
theorem acyc_map (hq : ∀ {K K' : CochainComplex C ℤ} (f : K ⟶ K'), QuasiIso f → QuasiIso (Φ.map f))
    (hZ : ∀ Z : CochainComplex C ℤ, IsZero Z → IsZero (Φ.obj Z))
    (M : CochainComplex C ℤ) (hM : M.Acyclic) : (Φ.obj M).Acyclic := by
  have z : IsZero (0 : CochainComplex C ℤ) := isZero_zero _
  have h0 : QuasiIso (0 : M ⟶ 0) :=
    ⟨fun i => (quasiIsoAt_iff_exactAt' _ i (HomologicalComplex.acyclic_of_isZero (K := (0 : CochainComplex C ℤ)) z i)).2 (hM i)⟩
  have := hq _ h0
  intro i
  exact (quasiIsoAt_iff_exactAt' (Φ.map (0 : M ⟶ 0)) i
    (HomologicalComplex.acyclic_of_isZero (K := Φ.obj 0) (hZ _ z) i)).1 inferInstance

variable [HasDerivedCategory C]

include hm in
theorem univ_gen (E' : DerivedCategory C ⥤ DerivedCategory C)
    (θ : ∀ M, E'.obj (Q.obj M) ≅ Q.obj (Φ.obj M))
    (hθ : ∀ {M M'} (a : M ⟶ M'), E'.map (Q.map a) ≫ (θ M').hom = (θ M).hom ≫ Q.map (Φ.map a))
    (I : CochainComplex C ℤ) (hI : ∀ n, Injective (I.X n)) [I.IsKInjective] [(R.obj I).IsKInjective] :
    Univ E' ((θ (R.obj I)).hom ≫ Q.map (adj.counit.app I)) := by
  have fac : ∀ {M} (g : M ⟶ R.obj I), E'.map (Q.map g) ≫ (θ (R.obj I)).hom ≫ Q.map (adj.counit.app I) =
      (θ M).hom ≫ Q.map ((adj.homEquiv _ _).symm g) := by
    intro M g
    rw [← Category.assoc, hθ, Category.assoc, ← Q.map_comp, Adjunction.homEquiv_counit]
  refine univ_of_essSurj _ Q (fun M₀ => ⟨fun b₁ b₂ hb => ?_, fun y => ?_⟩)
  · obtain ⟨g₁, rfl⟩ := exists_Q_map_eq_of_isKInjective (L := R.obj I) b₁
    obtain ⟨g₂, rfl⟩ := exists_Q_map_eq_of_isKInjective (L := R.obj I) b₂
    dsimp only at hb
    rw [fac, fac, cancel_epi] at hb
    obtain ⟨H⟩ := homotopy_of_Q_map_eq_of_isKInjective hb
    have e : (adj.homEquiv _ _).symm (g₁ - g₂) = (adj.homEquiv _ _).symm g₁ - (adj.homEquiv _ _).symm g₂ := by
      simp only [Adjunction.homEquiv_counit, Functor.map_sub, Preadditive.sub_comp]
    obtain ⟨K⟩ := key adj hm hI (g₁ - g₂) (Homotopy.trans (Homotopy.ofEq e) (Homotopy.equivSubZero H))
    exact Q_map_eq_of_homotopy (h := Homotopy.equivSubZero.symm K)
  · obtain ⟨c, hc⟩ := exists_Q_map_eq_of_isKInjective (L := I) ((θ M₀).inv ≫ y)
    refine ⟨Q.map (adj.homEquiv _ _ c), ?_⟩
    dsimp only
    rw [fac, Equiv.symm_apply_apply, hc]
    simp

end AcyclicUniversalArrow
end EtaleDuality.B
end
end
section
open CategoryTheory Limits
noncomputable section
namespace EtaleDuality.B
namespace ConjugateShortExact
variable {C : Type*} [Category* C] [Abelian C]
  {Φ₁ Φ₂ Φ₃ R₁ R₂ R₃ : CochainComplex C ℤ ⥤ CochainComplex C ℤ}
  (adj₁ : Φ₁ ⊣ R₁) (adj₂ : Φ₂ ⊣ R₂) (adj₃ : Φ₃ ⊣ R₃) (α : Φ₁ ⟶ Φ₂) (β : Φ₂ ⟶ Φ₃)

theorem conj_symm {M I : CochainComplex C ℤ} (u : M ⟶ R₂.obj I) :
    (adj₁.homEquiv _ _).symm (u ≫ (conjugateEquiv adj₂ adj₁ α).app I) =
      α.app M ≫ (adj₂.homEquiv _ _).symm u := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Φ₁.map_comp, Category.assoc,
    conjugateEquiv_counit, ← Category.assoc, α.naturality, Category.assoc]

variable [Φ₁.Additive] [Φ₂.Additive] [Φ₃.Additive]

theorem symm_zero {Φ R : CochainComplex C ℤ ⥤ CochainComplex C ℤ} [Φ.Additive] (adj : Φ ⊣ R)
    {M I : CochainComplex C ℤ} : (adj.homEquiv M I).symm 0 = 0 := by
  rw [Adjunction.homEquiv_counit, Φ.map_zero, zero_comp]

theorem shortExact_conjugate_of_injective (hz : ∀ M, α.app M ≫ β.app M = 0) (hS : ∀ M, (ShortComplex.mk _ _ (hz M)).ShortExact)
    (hc : ∀ W : CochainComplex C ℤ, Nonempty (Homotopy (𝟙 W) 0) → Nonempty (Homotopy (𝟙 (Φ₁.obj W)) 0))
    (I : CochainComplex C ℤ) (hI : ∀ n, Injective (I.X n)) :
    ∃ hz' : (conjugateEquiv adj₃ adj₂ β).app I ≫ (conjugateEquiv adj₂ adj₁ α).app I = 0,
      (ShortComplex.mk _ _ hz').ShortExact := by
  set cβ := (conjugateEquiv adj₃ adj₂ β).app I
  set cα := (conjugateEquiv adj₂ adj₁ α).app I
  have hz' : cβ ≫ cα = 0 := by
    apply (adj₁.homEquiv _ _).symm.injective
    rw [conj_symm, symm_zero, ← Category.id_comp cβ, conj_symm, ← Category.assoc, hz, zero_comp]
  have hm : Mono cβ := by
    refine Preadditive.mono_of_cancel_zero _ (fun {P} g hg => ?_)
    have := (hS P).epi_g
    have h1 : β.app P ≫ (adj₃.homEquiv _ _).symm g = 0 := by
      rw [← conj_symm, hg, symm_zero]
    have h2 : (adj₃.homEquiv _ _).symm g = 0 := by
      rw [← cancel_epi (β.app P), h1, comp_zero]
    exact (adj₃.homEquiv _ _).symm.injective (h2.trans (symm_zero adj₃).symm)
  have he : Epi cα := by
    refine EpiOfLifting.epi_of_lift _ (fun W hW g => ?_)
    obtain ⟨H⟩ := hc W hW
    have := (hS W).mono_f
    obtain ⟨h, hh⟩ := AcyclicUniversalArrow.ext_null (α.app W) (fun n => (HomologicalComplex.eval _ _ n).map_mono _) hI
      ((adj₁.homEquiv _ _).symm g)
      (Homotopy.trans (Homotopy.ofEq (Category.id_comp _).symm)
        ((H.compRight ((adj₁.homEquiv _ _).symm g)).trans (Homotopy.ofEq zero_comp)))
    refine ⟨adj₂.homEquiv _ _ h, (adj₁.homEquiv _ _).symm.injective ?_⟩
    rw [conj_symm, Equiv.symm_apply_apply, hh]
  refine ⟨hz', ?_⟩
  have hex : (ShortComplex.mk _ _ hz').Exact := by
    refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ (fun {P} g hg => ?_))
    have h0 : α.app P ≫ (adj₂.homEquiv _ _).symm g = 0 := by
      rw [← conj_symm]; exact (congrArg _ hg).trans (symm_zero adj₁)
    let d := CokernelCofork.IsColimit.desc' (hS P).gIsCokernel _ h0
    refine ⟨adj₃.homEquiv _ _ d.1, (adj₂.homEquiv _ _).symm.injective ?_⟩
    show (adj₂.homEquiv _ _).symm (adj₃.homEquiv _ _ d.1 ≫ cβ) = _
    rw [conj_symm, Equiv.symm_apply_apply]
    exact d.2
  exact ⟨hex⟩

end ConjugateShortExact
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace DerivedTensorBounds

theorem lsaft {C D : Type*} [Category* C] [Category* D] [Abelian C] [IsGrothendieckAbelian.{0} C]
    [LocallySmall.{0} D] (F : C ⥤ D) [PreservesColimitsOfSize.{0,0} F] : F.IsLeftAdjoint := by
  let eC := ShrinkHoms.equivalence.{0} C
  let eD := ShrinkHoms.equivalence.{0} D
  let F' : ShrinkHoms C ⥤ ShrinkHoms D := eC.inverse ⋙ F ⋙ eD.functor
  have : PreservesColimits F' := inferInstance
  have : F'.IsLeftAdjoint :=
    isLeftAdjoint_of_preservesColimits_of_isSeparating.{0} (isSeparator_separator _) _
  have h2 : (F ⋙ eD.functor).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso (F := eC.functor ⋙ F')
      (Functor.isoWhiskerRight eC.unitIso.symm (F ⋙ eD.functor))
  exact Functor.isLeftAdjoint_of_iso (F := (F ⋙ eD.functor) ⋙ eD.inverse)
    (Functor.isoWhiskerLeft F eD.unitIso.symm ≪≫ Functor.rightUnitor F)

variable {Λ : Type} [Field Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X}

theorem dle (hT : ComplexBifunctorProperties T) (e : DerivedBifunctorLift T) (X : SmallScheme₂) (K L : D Λ X) (a b : ℤ) (hK : K.IsLE a) (hL : L.IsLE b) :
    (((e.E X).obj K).obj L).IsLE (a + b) := by
  obtain ⟨K₀, hK₀, ⟨eK⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE K a
  obtain ⟨L₀, hL₀, ⟨eL⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE L b
  have := hT.le X K₀ L₀ a b hK₀ hL₀
  have : (DerivedCategory.Q.obj (((T X).obj K₀).obj L₀)).IsLE (a + b) := inferInstance
  exact DerivedCategory.TStructure.t.isLE_of_iso
    ((((e.E X).mapIso eK).app L ≪≫ ((e.E X).obj _).mapIso eL ≪≫ e.θ K₀ L₀).symm) (a + b)

theorem derivedBifunctor_isGE_add (hT : ComplexBifunctorProperties T) (e : DerivedBifunctorLift T) (X : SmallScheme₂) (K L : D Λ X) (a b : ℤ) (hK : K.IsGE a) (hL : L.IsGE b) :
    (((e.E X).obj K).obj L).IsGE (a + b) := by
  obtain ⟨K₀, hK₀, ⟨eK⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE K a
  obtain ⟨L₀, hL₀, ⟨eL⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE L b
  have := hT.ge X K₀ L₀ a b hK₀ hL₀
  have : (DerivedCategory.Q.obj (((T X).obj K₀).obj L₀)).IsGE (a + b) := inferInstance
  exact DerivedCategory.TStructure.t.isGE_of_iso
    ((((e.E X).mapIso eK).app L ≪≫ ((e.E X).obj _).mapIso eL ≪≫ e.θ K₀ L₀).symm) (a + b)

end DerivedTensorBounds
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory DerivedCategory
noncomputable section
namespace EtaleDuality.B
namespace UniversalArrowUniqueness
variable {Λ : Type} [Field Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X}

theorem univ_trans {A : Type*} [Category* A] (G : A ⥤ A ⥤ A) {F B B' ω : A} (e : B ≅ B')
    {π : (G.flip.obj B').obj F ⟶ ω} (h : Univ (G.flip.obj B') π) :
    Univ (G.flip.obj B) ((G.obj F).map e.hom ≫ π) := by
  intro N
  have hN := h N
  have eq : (fun b : N ⟶ F => (G.flip.obj B).map b ≫ (G.obj F).map e.hom ≫ π) =
      (fun y => (G.obj N).map e.hom ≫ y) ∘ (fun b : N ⟶ F => (G.flip.obj B').map b ≫ π) := by
    funext b
    simp only [Functor.flip_obj_map, Function.comp_apply, ← Category.assoc]
    congr 1
    exact ((G.map b).naturality e.hom).symm
  rw [eq]
  refine Function.Bijective.comp ?_ hN
  exact ⟨fun x y hxy => (cancel_epi _).1 hxy,
    fun y => ⟨(G.obj N).map e.inv ≫ y, by simp [← Functor.map_comp_assoc]⟩⟩

theorem aux_existence_result (hT : ComplexBifunctorProperties T) (hq : PreservesQuasiIsoEachVariable T) (e : DerivedBifunctorLift T) (X : SmallScheme₂) (ω B : D Λ X) (hω : Bdd ω) :
    ∃ (F : D Λ X) (π : ((e.E X).flip.obj B).obj F ⟶ ω), Univ ((e.E X).flip.obj B) π := by
  obtain ⟨a, ha⟩ := hω
  obtain ⟨K₀, _, ⟨eω⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE ω a
  obtain ⟨I, i, _, hI, _⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K₀ a
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I a
  let L := Q.objPreimage B
  let Φ := (T X).flip.obj L
  have := hT.bil.a₁ X L
  have := hT.exa.c₁ X L
  have := hT.exa.f₁ X L
  have : Φ.IsLeftAdjoint := DerivedTensorBounds.lsaft Φ
  let adj := Adjunction.ofIsLeftAdjoint Φ
  have hm : ∀ {A B : Ch Λ X} (f : A ⟶ B), Mono f → Mono (Φ.map f) := fun f _ => inferInstance
  have hac := AcyclicUniversalArrow.acyc_map (Φ := Φ) (fun f hf => hq.1 X f L hf) (fun Z hZ => Φ.map_isZero hZ)
  have : (Φ.rightAdjoint.obj I).IsKInjective := AcyclicUniversalArrow.isKInjective_rightAdjoint adj hm hac I hI
  have hu := AcyclicUniversalArrow.univ_gen adj hm ((e.E X).flip.obj (Q.obj L)) (fun M => e.θ M L)
    (fun a => e.θ₁ a L) I hI
  exact ⟨_, _, univ_trans (e.E X) (Q.objObjPreimageIso B).symm
    (univ_comp_iso _ hu ((asIso (Q.map i)).symm ≪≫ eω.symm))⟩

theorem univ_iso {A A' : Type*} [Category* A] [Category* A'] (G : A ⥤ A') {L L' : A} {K : A'}
    {φ : G.obj L ⟶ K} {φ' : G.obj L' ⟶ K} (h : Univ G φ) (h' : Univ G φ') :
    ∃ u : L ≅ L', G.map u.hom ≫ φ' = φ := by
  obtain ⟨u, hu⟩ := (h' L).2 φ
  obtain ⟨v, hv⟩ := (h L').2 φ'
  dsimp only at hu hv
  refine ⟨⟨u, v, (h L).1 ?_, (h' L').1 ?_⟩, hu⟩
  · dsimp only; rw [G.map_comp, Category.assoc, hv, hu, G.map_id, Category.id_comp]
  · dsimp only; rw [G.map_comp, Category.assoc, hu, hv, G.map_id, Category.id_comp]

theorem dualsAndAmplitudes_of_triangle (hT : ComplexBifunctorProperties T) (hq : PreservesQuasiIsoEachVariable T) (e : DerivedBifunctorLift T)
    (htri : ∀ X (ω : D Λ X), Bdd ω → ∀ (R : Pretriangulated.Triangle (D Λ X)),
      R ∈ Pretriangulated.distinguishedTriangles →
      ∀ (F₁ F₂ F₃ : D Λ X) (π₁ : ((e.E X).flip.obj R.obj₁).obj F₁ ⟶ ω) (π₂ : ((e.E X).flip.obj R.obj₂).obj F₂ ⟶ ω)
        (π₃ : ((e.E X).flip.obj R.obj₃).obj F₃ ⟶ ω), Univ ((e.E X).flip.obj _) π₁ → Univ ((e.E X).flip.obj _) π₂ →
        Univ ((e.E X).flip.obj _) π₃ → ∃ (a : F₃ ⟶ F₂) (b : F₂ ⟶ F₁) (c : F₁ ⟶ F₃⟦(1 : ℤ)⟧),
          Pretriangulated.Triangle.mk a b c ∈ Pretriangulated.distinguishedTriangles ∧
          ((e.E X).map a).app _ ≫ π₂ = ((e.E X).obj F₃).map R.mor₂ ≫ π₃ ∧
          ((e.E X).map b).app _ ≫ π₁ = ((e.E X).obj F₂).map R.mor₁ ≫ π₂) : DualsAndAmplitudes e.E :=
  ⟨fun X K L a b hK hL => DerivedTensorBounds.dle hT e X K L a b hK hL,
   fun X K L a b hK hL => DerivedTensorBounds.derivedBifunctor_isGE_add hT e X K L a b hK hL,
   fun X ω B h => aux_existence_result hT hq e X ω B h, htri⟩

end UniversalArrowUniqueness
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory DerivedCategory Pretriangulated
noncomputable section
namespace EtaleDuality.B
namespace DualTriangleLemmas
variable {Λ : Type} [Field Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X}

theorem side (hT : ComplexBifunctorProperties T) (hq : PreservesQuasiIsoEachVariable T) (e : DerivedBifunctorLift T) (X : SmallScheme₂) (I : Ch Λ X) (hI : ∀ n, Injective (I.X n))
    [I.IsKInjective] {ω : D Λ X} (ι : Q.obj I ≅ ω) (B : D Λ X) (L : Ch Λ X) (eB : B ≅ Q.obj L) :
    ∃ (R : Ch Λ X ⥤ Ch Λ X) (adj : (T X).flip.obj L ⊣ R), Univ ((e.E X).flip.obj B)
      (((e.E X).obj (Q.obj (R.obj I))).map eB.hom ≫ (e.θ (R.obj I) L).hom ≫ Q.map (adj.counit.app I) ≫ ι.hom) := by
  let Φ := (T X).flip.obj L
  have := hT.bil.a₁ X L
  have := hT.exa.c₁ X L
  have := hT.exa.f₁ X L
  have : Φ.IsLeftAdjoint := DerivedTensorBounds.lsaft Φ
  let adj := Adjunction.ofIsLeftAdjoint Φ
  have hm : ∀ {A B : Ch Λ X} (f : A ⟶ B), Mono f → Mono (Φ.map f) := fun f _ => inferInstance
  have hac := AcyclicUniversalArrow.acyc_map (Φ := Φ) (fun f hf => hq.1 X f L hf) (fun Z hZ => Φ.map_isZero hZ)
  have : (Φ.rightAdjoint.obj I).IsKInjective := AcyclicUniversalArrow.isKInjective_rightAdjoint adj hm hac I hI
  have hu := AcyclicUniversalArrow.univ_gen adj hm ((e.E X).flip.obj (Q.obj L)) (fun M => e.θ M L)
    (fun a => e.θ₁ a L) I hI
  refine ⟨_, adj, ?_⟩
  have := UniversalArrowUniqueness.univ_trans (e.E X) eB (univ_comp_iso _ hu ι)
  simpa only [Category.assoc] using this

theorem core (e : DerivedBifunctorLift T) (X : SmallScheme₂) {L L' : Ch Λ X} (g : L ⟶ L') {R R' : Ch Λ X ⥤ Ch Λ X}
    (adj : (T X).flip.obj L ⊣ R) (adj' : (T X).flip.obj L' ⊣ R') (I : Ch Λ X) :
    ((e.E X).map (Q.map ((conjugateEquiv adj' adj ((T X).flip.map g)).app I))).app (Q.obj L) ≫
      (e.θ (R.obj I) L).hom ≫ Q.map (adj.counit.app I) =
    ((e.E X).obj (Q.obj (R'.obj I))).map (Q.map g) ≫ (e.θ (R'.obj I) L').hom ≫ Q.map (adj'.counit.app I) := by
  rw [← Category.assoc, e.θ₁, ← Category.assoc, e.θ₂, Category.assoc, Category.assoc, ← Q.map_comp,
    ← Q.map_comp]
  congr 2
  exact conjugateEquiv_counit adj' adj ((T X).flip.map g) I

end DualTriangleLemmas
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory DerivedCategory Pretriangulated
noncomputable section
namespace EtaleDuality.B
namespace DualTriangle
variable {Λ : Type} [Field Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X}

theorem tri (hT : ComplexBifunctorProperties T) (hq : PreservesQuasiIsoEachVariable T) (e : DerivedBifunctorLift T) (X : SmallScheme₂) (ω : D Λ X) (hω : Bdd ω)
    (R : Pretriangulated.Triangle (D Λ X)) (hR : R ∈ Pretriangulated.distinguishedTriangles)
    (F₁ F₂ F₃ : D Λ X) (π₁ : ((e.E X).flip.obj R.obj₁).obj F₁ ⟶ ω) (π₂ : ((e.E X).flip.obj R.obj₂).obj F₂ ⟶ ω)
    (π₃ : ((e.E X).flip.obj R.obj₃).obj F₃ ⟶ ω) (h₁ : Univ ((e.E X).flip.obj _) π₁)
    (h₂ : Univ ((e.E X).flip.obj _) π₂) (h₃ : Univ ((e.E X).flip.obj _) π₃) :
    ∃ (a : F₃ ⟶ F₂) (b : F₂ ⟶ F₁) (c : F₁ ⟶ F₃⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk a b c ∈ Pretriangulated.distinguishedTriangles ∧
      ((e.E X).map a).app _ ≫ π₂ = ((e.E X).obj F₃).map R.mor₂ ≫ π₃ ∧
      ((e.E X).map b).app _ ≫ π₁ = ((e.E X).obj F₂).map R.mor₁ ≫ π₂ := by
  obtain ⟨a₀, ha⟩ := hω
  obtain ⟨K₀, _, ⟨eω⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE ω a₀
  obtain ⟨I, i, _, hI, _⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K₀ a₀
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I a₀
  let ι : Q.obj I ≅ ω := (asIso (Q.map i)).symm ≪≫ eω.symm
  obtain ⟨S, hS, ⟨eR⟩⟩ := TriangleFromShortExact.exists_shortExact_of_distinguished R hR
  let e₁ : R.obj₁ ≅ Q.obj S.X₁ := Triangle.π₁.mapIso eR
  let e₂ : R.obj₂ ≅ Q.obj S.X₂ := Triangle.π₂.mapIso eR
  let e₃ : R.obj₃ ≅ Q.obj S.X₃ := Triangle.π₃.mapIso eR
  have c₁ : e₁.hom ≫ Q.map S.f = R.mor₁ ≫ e₂.hom := eR.hom.comm₁.symm
  have c₂ : e₂.hom ≫ Q.map S.g = R.mor₂ ≫ e₃.hom := eR.hom.comm₂.symm
  obtain ⟨R₁, adj₁, u₁⟩ := DualTriangleLemmas.side hT hq e X I hI ι _ _ e₁
  obtain ⟨R₂, adj₂, u₂⟩ := DualTriangleLemmas.side hT hq e X I hI ι _ _ e₂
  obtain ⟨R₃, adj₃, u₃⟩ := DualTriangleLemmas.side hT hq e X I hI ι _ _ e₃
  have := hT.bil.a₁ X S.X₁
  have := hT.bil.a₁ X S.X₂
  have := hT.bil.a₁ X S.X₃
  have hz : ∀ M, ((T X).flip.map S.f).app M ≫ ((T X).flip.map S.g).app M = 0 := fun M => by
    have := hT.bil.a₂ X M
    simp only [Functor.flip_map_app, ← Functor.map_comp, S.zero, Functor.map_zero]
  have hS' : ∀ M, (ShortComplex.mk _ _ (hz M)).ShortExact := fun M => by
    have := hT.bil.a₂ X M
    have := hT.exa.f₂ X M
    have := hT.exa.c₂ X M
    exact hS.map_of_exact ((T X).obj M)
  have hc : ∀ W : Ch Λ X, Nonempty (Homotopy (𝟙 W) 0) →
      Nonempty (Homotopy (𝟙 (((T X).flip.obj S.X₁).obj W)) 0) := by
    intro W hW
    obtain ⟨H⟩ := hT.hty X (𝟙 W) 0 S.X₁ hW
    have := hT.bil.a₀ X
    exact ⟨(Homotopy.ofEq (by simp)).trans (H.trans (Homotopy.ofEq (by simp)))⟩
  obtain ⟨hz', hE⟩ := ConjugateShortExact.shortExact_conjugate_of_injective adj₁ adj₂ adj₃ ((T X).flip.map S.f) ((T X).flip.map S.g) hz hS' hc I hI
  obtain ⟨v₁, hv₁⟩ := UniversalArrowUniqueness.univ_iso _ h₁ u₁
  obtain ⟨v₂, hv₂⟩ := UniversalArrowUniqueness.univ_iso _ h₂ u₂
  obtain ⟨v₃, hv₃⟩ := UniversalArrowUniqueness.univ_iso _ h₃ u₃
  set cβ := (conjugateEquiv adj₃ adj₂ ((T X).flip.map S.g)).app I
  set cα := (conjugateEquiv adj₂ adj₁ ((T X).flip.map S.f)).app I
  have k₂ : ((e.E X).map (Q.map cβ)).app R.obj₂ ≫ (((e.E X).obj (Q.obj (R₂.obj I))).map e₂.hom ≫
      (e.θ (R₂.obj I) S.X₂).hom ≫ Q.map (adj₂.counit.app I) ≫ ι.hom) =
      ((e.E X).obj (Q.obj (R₃.obj I))).map R.mor₂ ≫ (((e.E X).obj (Q.obj (R₃.obj I))).map e₃.hom ≫
      (e.θ (R₃.obj I) S.X₃).hom ≫ Q.map (adj₃.counit.app I) ≫ ι.hom) := by
    rw [← NatTrans.naturality_assoc, reassoc_of% (DualTriangleLemmas.core e X S.g adj₂ adj₃ I),
      ← Functor.map_comp_assoc, c₂, Functor.map_comp_assoc]
  have k₁ : ((e.E X).map (Q.map cα)).app R.obj₁ ≫ (((e.E X).obj (Q.obj (R₁.obj I))).map e₁.hom ≫
      (e.θ (R₁.obj I) S.X₁).hom ≫ Q.map (adj₁.counit.app I) ≫ ι.hom) =
      ((e.E X).obj (Q.obj (R₂.obj I))).map R.mor₁ ≫ (((e.E X).obj (Q.obj (R₂.obj I))).map e₂.hom ≫
      (e.θ (R₂.obj I) S.X₂).hom ≫ Q.map (adj₂.counit.app I) ≫ ι.hom) := by
    rw [← NatTrans.naturality_assoc, reassoc_of% (DualTriangleLemmas.core e X S.f adj₁ adj₂ I),
      ← Functor.map_comp_assoc, c₁, Functor.map_comp_assoc]
  refine ⟨v₃.hom ≫ Q.map cβ ≫ v₂.inv, v₂.hom ≫ Q.map cα ≫ v₁.inv,
    v₁.hom ≫ triangleOfSESδ hE ≫ (shiftFunctor _ (1 : ℤ)).map v₃.inv, ?_, ?_, ?_⟩
  · refine isomorphic_distinguished _ (triangleOfSES_distinguished hE) _
      (Triangle.isoMk _ _ v₃ v₂ v₁ ?_ ?_ ?_)
    · show (v₃.hom ≫ Q.map cβ ≫ v₂.inv) ≫ v₂.hom = v₃.hom ≫ Q.map cβ
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · show (v₂.hom ≫ Q.map cα ≫ v₁.inv) ≫ v₁.hom = v₂.hom ≫ Q.map cα
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · show (v₁.hom ≫ triangleOfSESδ hE ≫ (shiftFunctor _ (1 : ℤ)).map v₃.inv) ≫
        (shiftFunctor _ (1 : ℤ)).map v₃.hom = v₁.hom ≫ triangleOfSESδ hE
      simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
  · rw [← hv₂, ← hv₃]
    simp only [Functor.flip_obj_map]
    have w : (e.E X).map (v₃.hom ≫ Q.map cβ ≫ v₂.inv) ≫ (e.E X).map v₂.hom =
        (e.E X).map v₃.hom ≫ (e.E X).map (Q.map cβ) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← NatTrans.comp_app_assoc, w, NatTrans.comp_app_assoc, k₂, NatTrans.naturality_assoc]
  · rw [← hv₁, ← hv₂]
    simp only [Functor.flip_obj_map]
    have w : (e.E X).map (v₂.hom ≫ Q.map cα ≫ v₁.inv) ≫ (e.E X).map v₁.hom =
        (e.E X).map v₂.hom ≫ (e.E X).map (Q.map cα) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← NatTrans.comp_app_assoc, w, NatTrans.comp_app_assoc, k₁, NatTrans.naturality_assoc]

end DualTriangle
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B

theorem derivedTensorDualsAndAmplitudes_holds (Λ : Type) [Field Λ] : DerivedTensorDualsAndAmplitudes Λ := fun _ _ _ hT hq e =>
  UniversalArrowUniqueness.dualsAndAmplitudes_of_triangle hT hq e (DualTriangle.tri hT hq e)

end EtaleDuality.B
end
end
