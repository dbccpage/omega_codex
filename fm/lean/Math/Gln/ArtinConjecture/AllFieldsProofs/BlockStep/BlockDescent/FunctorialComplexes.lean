import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockDescent.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KoszulConeDescent
open CategoryTheory ArtinAllFields.CyclicPatchedModules

variable {A : Type} [CommRing A] {r : ℕ} {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞]

structure FunctorialDescentData (A : Type) [CommRing A] (𝒞 : Type 1) [Category.{0} 𝒞] [Preadditive 𝒞] (r : ℕ) where
  (E B W X : 𝒞 ⥤ Cx A)
  [aE : E.Additive] [aB : B.Additive] [aW : W.Additive] [aX : X.Additive]
  incl : B ⟶ W
  proj : W ⟶ X
  zB : B ⟶ B
  zW : W ⟶ W
  zX : X ⟶ X
  ϖ : A
  g : ℤ
  t : Fin r → A
  φ : ∀ V, Finset (Fin r) → Mat (B.obj V) (E.obj V)
  ε : ∀ V, Finset (Fin r) → ArtinAllFields.EF.BlockStep₂.DegreewiseAddEnd (E.obj V)
attribute [instance] FunctorialDescentData.aE FunctorialDescentData.aB FunctorialDescentData.aW FunctorialDescentData.aX

structure FunctorialDescentData.Ok (Y : FunctorialDescentData A 𝒞 r) : Prop where
  z_incl : Y.zB ≫ Y.incl = Y.incl ≫ Y.zW
  z_proj : Y.zW ≫ Y.proj = Y.proj ≫ Y.zX
  above : ∀ Φ ∈ [Y.E, Y.B, Y.W, Y.X], ∀ V, ∀ i > 0, Subsingleton ((Φ.obj V).X i)
  small : ∀ a, Y.ϖ ∣ Y.t a
  kos : ∀ V, ArtinAllFields.EF.BlockStep₂.IsKos Y.g Y.t (Y.φ V)
  φ_nat : ∀ V V' (f : V ⟶ V') J i j y, Y.φ V' J i j (((Y.B.map f).f i).hom y) = ((Y.E.map f).f j).hom (Y.φ V J i j y)
  ε_nat : ∀ V V' (f : V ⟶ V') J i v, Y.ε V' J i (((Y.E.map f).f i).hom v) = ((Y.E.map f).f i).hom (Y.ε V J i v)
  epsilon_isChain_linear : ∀ V J, (Y.ε V J).IsChainEndomorphism ∧ (Y.ε V J).Lin Y.ϖ
  ε_kos : ∀ V J a i v, Y.ε V J i (Y.t a • v) = Y.t a • Y.ε V (insert a J) i v

namespace FunctorialDescentData
variable (Y : FunctorialDescentData A 𝒞 r)

theorem hzi (h : Y.Ok) (V : 𝒞) : Y.incl.app V ≫ Y.zW.app V = Y.zB.app V ≫ Y.incl.app V := (NatTrans.congr_app h.z_incl V).symm

def bd (V : 𝒞) : BlockDescentData A r := ⟨Y.E.obj V, Y.B.obj V, Y.W.obj V, Y.X.obj V, Y.incl.app V, Y.proj.app V, Y.zB.app V, Y.zW.app V,
  Y.zX.app V, Y.ϖ, Y.g, Y.t, Y.φ V, Y.ε V⟩

theorem bd_ok_of_ok (h : Y.Ok) (V : 𝒞) : (Y.bd V).Ok where
  hzi := Y.hzi h V
  hzp := NatTrans.congr_app h.z_proj V
  small := h.small
  kos := h.kos V
  ch J := (h.epsilon_isChain_linear V J).1
  lin J := (h.epsilon_isChain_linear V J).2
  ek := h.ε_kos V

def ConeFunctor : 𝒞 ⥤ Cx A where
  obj V := cone (Y.incl.app V)
  map f := coneMap (Y.B.map f) (Y.W.map f) (Y.incl.naturality f).symm
  map_id V := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun c => Prod.ext (funext fun m => ?_) ?_)
    · show ((Y.B.map (𝟙 V)).f m.1).hom (c.1 m) = c.1 m
      simp
    · show ((Y.W.map (𝟙 V)).f n).hom c.2 = c.2
      simp
  map_comp f f' := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun c => Prod.ext (funext fun m => ?_) ?_)
    · show ((Y.B.map (f ≫ f')).f m.1).hom (c.1 m) = ((Y.B.map f').f m.1).hom (((Y.B.map f).f m.1).hom (c.1 m))
      simp
    · show ((Y.W.map (f ≫ f')).f n).hom c.2 = ((Y.W.map f').f n).hom (((Y.W.map f).f n).hom c.2)
      simp

instance : Y.ConeFunctor.Additive where
  map_add {V V' f f'} := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun c => Prod.ext (funext fun m => ?_) ?_)
    · show ((Y.B.map (f + f')).f m.1).hom (c.1 m) = ((Y.B.map f).f m.1).hom (c.1 m) + ((Y.B.map f').f m.1).hom (c.1 m)
      simp
    · show ((Y.W.map (f + f')).f n).hom c.2 = ((Y.W.map f).f n).hom c.2 + ((Y.W.map f').f n).hom c.2
      simp
end FunctorialDescentData

namespace FunctorialDescentData
variable (Y : FunctorialDescentData A 𝒞 r)

def KoszulTensorFunctor : 𝒞 ⥤ Cx A where
  obj V := kos (Y.E.obj V) Y.g Y.t
  map f := kosMap (Y.E.map f)
  map_id V := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun (v : KX r _ Y.g n) => funext fun J => funext fun m => ?_)
    show ((Y.E.map (𝟙 V)).f m.1).hom (v J m) = v J m
    simp
  map_comp f f' := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun (v : KX r _ Y.g n) => funext fun J => funext fun m => ?_)
    show ((Y.E.map (f ≫ f')).f m.1).hom (v J m) = ((Y.E.map f').f m.1).hom (((Y.E.map f).f m.1).hom (v J m))
    simp

instance : Y.KoszulTensorFunctor.Additive where
  map_add {V V' f f'} := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun (v : KX r _ Y.g n) => funext fun J => funext fun m => ?_)
    show ((Y.E.map (f + f')).f m.1).hom (v J m) = ((Y.E.map f).f m.1).hom (v J m) + ((Y.E.map f').f m.1).hom (v J m)
    simp

def ShiftFunctor₃ : 𝒞 ⥤ Cx A where
  obj V := sh (Y.B.obj V)
  map f := shMap (Y.B.map f)
  map_id V := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun (c : ShiftedTerm _ n) => funext fun m => ?_)
    show ((Y.B.map (𝟙 V)).f m.1).hom (c m) = c m
    simp
  map_comp f f' := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun (c : ShiftedTerm _ n) => funext fun m => ?_)
    show ((Y.B.map (f ≫ f')).f m.1).hom (c m) = ((Y.B.map f').f m.1).hom (((Y.B.map f).f m.1).hom (c m))
    simp

instance : Y.ShiftFunctor₃.Additive where
  map_add {V V' f f'} := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun (c : ShiftedTerm _ n) => funext fun m => ?_)
    show ((Y.B.map (f + f')).f m.1).hom (c m) = ((Y.B.map f).f m.1).hom (c m) + ((Y.B.map f').f m.1).hom (c m)
    simp

variable {Y} (h : Y.Ok)

def zConeNatTrans : Y.ConeFunctor ⟶ Y.ConeFunctor where
  app V := coneMap (Y.zB.app V) (Y.zW.app V) (Y.hzi h V)
  naturality V V' f := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun c => Prod.ext (funext fun m => ?_) ?_)
    · show ((Y.zB.app V').f m.1).hom (((Y.B.map f).f m.1).hom (c.1 m)) = ((Y.B.map f).f m.1).hom (((Y.zB.app V).f m.1).hom (c.1 m))
      exact congr((($(Y.zB.naturality f)).f m.1).hom (c.1 m))
    · show ((Y.zW.app V').f n).hom (((Y.W.map f).f n).hom c.2) = ((Y.W.map f).f n).hom (((Y.zW.app V).f n).hom c.2)
      exact congr((($(Y.zW.naturality f)).f n).hom c.2)

def zShiftNatTrans : Y.ShiftFunctor₃ ⟶ Y.ShiftFunctor₃ where
  app V := shMap (Y.zB.app V)
  naturality V V' f := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun (c : ShiftedTerm _ n) => funext fun m => ?_)
    show ((Y.zB.app V').f m.1).hom (((Y.B.map f).f m.1).hom (c m)) = ((Y.B.map f).f m.1).hom (((Y.zB.app V).f m.1).hom (c m))
    exact congr((($(Y.zB.naturality f)).f m.1).hom (c m))

def ιN : Y.W ⟶ Y.ConeFunctor where
  app V := ι (Y.incl.app V)
  naturality V V' f := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun w => Prod.ext (funext fun m => ?_) rfl)
    show (0 : ShiftedTerm (Y.B.obj V') n) m = ((Y.B.map f).f m.1).hom ((0 : ShiftedTerm (Y.B.obj V) n) m)
    simp

def coneToShiftNatTrans : Y.ConeFunctor ⟶ Y.ShiftFunctor₃ where
  app V := pr (Y.incl.app V)
  naturality _ _ _ := rfl

def ΨN : Y.ShiftFunctor₃ ⟶ Y.KoszulTensorFunctor where
  app V := Ψ (Y.φ V) (h.kos V)
  naturality V V' f := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun (c : ShiftedTerm _ n) => funext fun J => funext fun m => ?_)
    show Y.φ V' J (n + 1) m.1 (((Y.B.map f).f (n + 1)).hom (c ⟨n + 1, rfl⟩)) = ((Y.E.map f).f m.1).hom (Y.φ V J (n + 1) m.1 (c ⟨n + 1, rfl⟩))
    exact h.φ_nat V V' f J (n + 1) m.1 _

def ΘN : Y.ConeFunctor ⟶ Y.KoszulTensorFunctor := Y.coneToShiftNatTrans ≫ Y.ΨN h

theorem coneIncl_comp_coneToShiftNatTrans : Y.ιN ≫ Y.coneToShiftNatTrans = 0 := by ext V : 2; exact ι_pr _
end FunctorialDescentData

end ArtinAllFieldsProofs.KoszulConeDescent
