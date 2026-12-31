import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.Amalgam
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.AdditiveFunctions
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.SmallValues
import Gln.GaussianModel.Ramanujan.LengthCategory.Homology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u v w
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory Limits RamanujanBound Opposite Hall
open scoped RamanujanBound.Freyd

structure Big where of ::
  V : Type w
  [category : Category.{w} V]
  [abelian : Abelian V]
  [linear : Linear ℚ V]
  [length : Length V]

attribute [instance] Big.category Big.abelian Big.linear Big.length

variable {M : Type u} [Category.{v} M] [Preadditive M] [HasCokernels M] {c : M → ℝ} {X Y : M}

structure IsSylvester (c : M → ℝ) : Prop where
  mono {X Y : M} (f : X ⟶ Y) : Epi f → c Y ≤ c X
  zero {X : M} : IsZero X → c X = 0
  comp {N X Y : M} (f : N ⟶ X) (g : X ⟶ Y) : c Y + c (cokernel f) ≤ c X + c (cokernel (f ≫ g))

structure Lifts {V : Type*} [Category V] [Abelian V] [SemiLength V] (H : M ⥤ V) (c : M → ℝ) : Prop where
  additive : H.Additive
  len (X : M) : len (H.obj X) = c X
  rank {X Y : M} (f : X ⟶ Y) : rank (H.map f) = c Y - c (cokernel f)

namespace Lifts
variable {V W : Type*} [Category V] [Abelian V] [SemiLength V] [Category W] [Abelian W] [SemiLength W] {H : M ⥤ V} (h : Lifts H c)
include h

theorem coker (f : X ⟶ Y) : RamanujanBound.len (cokernel (H.map f)) = c (cokernel f) := by rw [len_cokernel, h.len, h.rank, sub_sub_cancel]

theorem map [Linear ℚ V] [Linear ℚ W] (J : LenFunctor ℚ V W 1) : Lifts (H ⋙ J.toFunctor) c :=
  have := h.1
  ⟨inferInstance, fun X => (len_obj J.toFunctor _).trans (by simp [h.len]), fun f => (rank_map J.toFunctor _).trans (by simp [h.rank])⟩

end Lifts

namespace IsSylvester
variable (h : IsSylvester c)
include h

theorem congr (e : X ≅ Y) : c X = c Y := (h.mono e.inv inferInstance).antisymm (h.mono e.hom inferInstance)

theorem coker {f : X ⟶ Y} {k : CokernelCofork f} (l : IsColimit k) : c (cokernel f) = c k.pt := h.congr ((cokernelIsCokernel f).coconePointUniqueUpToIso l)

theorem le_add (f : X ⟶ Y) : c Y ≤ c X + c (cokernel f) := by
  have := h.comp (𝟙 X) f
  rwa [h.zero (isZero_cokernel_of_epi (𝟙 X)), add_zero, Category.id_comp] at this

theorem sum [HasBinaryBiproducts M] (X Y : M) : c (X ⊞ Y) = c X + c Y := by
  have e : _ = c Y := h.coker (biprod.isCokernelInlCokernelFork X Y)
  have := h.comp (biprod.inl : X ⟶ X ⊞ Y) biprod.fst
  rw [biprod.inl_fst, h.zero (isZero_cokernel_of_epi (𝟙 X))] at this
  linarith [h.le_add (biprod.inl : X ⟶ X ⊞ Y)]

theorem comap {M' : Type*} [Category M'] [Preadditive M'] [HasCokernels M'] (F : M' ⥤ M) [F.Additive] [PreservesFiniteColimits F] :
    IsSylvester (c <| F.obj ·) := ⟨fun f _ => h.mono (F.map f) inferInstance, fun z => h.zero (F.map_isZero z), fun f g => by
  rw [h.congr (PreservesCokernel.iso F f), h.congr (PreservesCokernel.iso F _ ≪≫ cokernelIsoOfEq (F.map_comp ..))]; exact h.comp ..⟩

theorem lifts_comp {M' V : Type*} [Category M'] [Preadditive M'] [HasCokernels M'] [Category V] [Abelian V] [SemiLength V] {H : M ⥤ V} (l : Lifts H c)
    (F : M' ⥤ M) [F.Additive] [PreservesFiniteColimits F] : Lifts (F ⋙ H) (c <| F.obj ·) :=
  have := l.1
  ⟨inferInstance, fun _ => l.len _, fun f => (l.rank _).trans (congrArg _ (h.congr (PreservesCokernel.iso F f).symm))⟩

theorem exists_lift [HasFiniteProducts M] [Linear ℚ M] : ∃ (V : Big.{max u v}) (H : M ⥤ V.V), Lifts H c := by
  have : HasFiniteBiproducts M := .of_hasFiniteProducts
  have := hasBinaryBiproducts_of_finite_biproducts M
  have : HasCoequalizers M := Preadditive.hasCoequalizers_of_hasCokernels
  obtain ⟨χ, add, e⟩ := Freyd.exists_additive (fun X : Mᵒᵖ => c X.unop) (fun i => (h.congr i.unop).symm)
    fun X Y => (h.congr (biprod.opIso X.unop Y.unop).unop).trans (h.sum ..)
  have ker {X Y : Mᵒᵖ} (f : X ⟶ Y) : c (kernel f).unop = c (cokernel f.unop) :=
    h.congr ((CokernelCofork.IsColimit.ofπOp _ (cokernel.condition _) (cokernelIsCokernel f.unop)).conePointUniqueUpToIso (kernelIsKernel f)).unop
  let _ : SemiLength (Freyd.Ker M) := ⟨(χ ·.unop), fun X => by
    rw [Freyd.additive_eq add, e, e, e, ker]; linarith [h.le_add X.unop.rel.unop], fun S k => (add _ k.unop).trans (add_comm ..)⟩
  have l X : len ((Freyd.of Mᵒᵖ).rightOp.obj X) = c X := e (op X)
  have := preservesFiniteColimits_rightOp (Freyd.of Mᵒᵖ)
  refine ⟨.of (NullSerreQuotient (Freyd.Ker M)), (Freyd.of Mᵒᵖ).rightOp ⋙ NullSerreQuotient.Q _, inferInstance, l, fun f => ?_⟩
  rw [← l, ← l, len_congr (PreservesCokernel.iso _ f), len_cokernel, sub_sub_cancel]; exact NullSerreQuotient.rank_map _

end IsSylvester

theorem len_formula {P V : Type*} [Category P] [Preadditive P] [HasBinaryBiproducts P] [Category V] [Abelian V] [SemiLength V] (H : P ⥤ V) [H.Additive]
    {N X Z : P} (a : N ⟶ X) (b : N ⟶ Z) :
    len (cokernel (subformula H a b)) = len (cokernel (H.map (biprod.lift a b))) - len (cokernel (H.map b)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts H
  simp only [len_cokernel, rank_subformula, len_congr (H.mapBiprod X Z), len_biprod]; ring

end FormsAsCovers.Summit.Far.Lift
