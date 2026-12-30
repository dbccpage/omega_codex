import Mathlib
open CategoryTheory Limits Abelian
namespace EtaleCohomologyTheory
universe w w' w'' u u' u'' v v' v''
variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {E : Type u''} [Category.{v''} E] [Abelian E]

attribute [local instance] Ext.subsingleton_of_injective in
lemma exists_eq_comp_extClass_injective [HasExt.{w} C] [EnoughInjectives C] {A B : C} {n : ℕ}
    (x : Ext.{w} A B (n + 1)) :
    ∃ (I : InjectivePresentation B) (y : Ext.{w} A (cokernel I.f) n),
      x = y.comp (ShortComplex.ShortExact.extClass (S := ShortComplex.mk _ _ (cokernel.condition I.f))
        { exact := ShortComplex.exact_cokernel I.f }) rfl := by
  let I : InjectivePresentation B := Classical.arbitrary _
  let S := ShortComplex.mk _ _ (cokernel.condition I.f)
  have : Injective S.X₂ := I.injective
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ A hS x (by subsingleton) rfl
  exact ⟨I, y, hy.symm⟩

theorem ext_map_id [HasExt.{w} C] [EnoughInjectives C] {A B : C} {n : ℕ} (x : Ext.{w} A B n) :
    x.mapExactFunctor (𝟭 C) = x := by
  induction n generalizing B with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective A B).2 x
    rw [Ext.mapExactFunctor_mk₀]; rfl
  | succ n ih =>
    obtain ⟨I, y, rfl⟩ := exists_eq_comp_extClass_injective x
    rw [Ext.mapExactFunctor_comp, ih, Ext.mapExactFunctor_extClass]

theorem ext_map_comp [HasExt.{w} C] [HasExt.{w'} D] [HasExt.{w''} E] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {A B : C} {n : ℕ} (x : Ext.{w} A B n) :
    x.mapExactFunctor (F ⋙ G) = ((x.mapExactFunctor F).mapExactFunctor G : Ext.{w''} _ _ n) := by
  induction n generalizing B with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective A B).2 x
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]; rfl
  | succ n ih =>
    obtain ⟨I, y, rfl⟩ := exists_eq_comp_extClass_injective x
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    rw [Ext.mapExactFunctor_comp, ih, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    exact congrArg (fun z => Ext.comp _ z rfl)
      (Ext.mapExactFunctor_extClass G (hS.map_of_exact F)).symm

theorem ext_map_nat [HasExt.{w} C] [HasExt.{w'} D] [EnoughInjectives C]
    {F G : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : F ⟶ G)
    {A B : C} {n : ℕ} (x : Ext.{w} A B n) :
    (Ext.mk₀ (τ.app A)).comp (x.mapExactFunctor G) (zero_add n) =
      (x.mapExactFunctor F).comp (Ext.mk₀ (τ.app B)) (add_zero n) := by
  induction n generalizing B with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective A B).2 x
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
      τ.naturality]
  | succ n ih =>
    obtain ⟨I, y, rfl⟩ := exists_eq_comp_extClass_injective x
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have key := ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact F) (hS.map_of_exact G)
      (S.mapNatTrans τ)
    let eF : Ext.{w'} (F.obj (cokernel I.f)) (F.obj B) 1 := (hS.map_of_exact F).extClass
    let eG : Ext.{w'} (G.obj (cokernel I.f)) (G.obj B) 1 := (hS.map_of_exact G).extClass
    have key' : eF.comp (Ext.mk₀ (τ.app B)) (add_zero 1) =
        (Ext.mk₀ (τ.app (cokernel I.f))).comp eG (zero_add 1) := key
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_extClass]
    change (Ext.mk₀ (τ.app A)).comp ((y.mapExactFunctor G).comp eG rfl) (zero_add (n + 1)) =
      ((y.mapExactFunctor F).comp eF rfl).comp (Ext.mk₀ (τ.app B)) (add_zero (n + 1))
    calc _ = ((Ext.mk₀ (τ.app A)).comp (y.mapExactFunctor G) (zero_add n)).comp eG rfl :=
          (Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega)).symm
      _ = ((y.mapExactFunctor F).comp (Ext.mk₀ (τ.app (cokernel I.f))) (add_zero n)).comp eG rfl := by
          rw [ih]
      _ = (y.mapExactFunctor F).comp ((Ext.mk₀ (τ.app (cokernel I.f))).comp eG (zero_add 1)) rfl :=
          Ext.comp_assoc_of_second_deg_zero _ _ _ _
      _ = (y.mapExactFunctor F).comp (eF.comp (Ext.mk₀ (τ.app B)) (add_zero 1)) rfl := by rw [key']
      _ = _ := (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

end EtaleCohomologyTheory
