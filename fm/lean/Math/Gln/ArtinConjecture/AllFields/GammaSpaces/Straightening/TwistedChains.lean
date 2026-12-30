import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.LongExactSequence
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.Cone
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
import Gln.ArtinConjecture.AllFields.GammaSpaces.TateEquivalence.TwistedChains
open CategoryTheory Limits Simplicial Opposite
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.SphereStraightening

section
variable {A R : Type} [CommGroup A] [CommRing R] (χ : A →* R)

def scalars : ModuleCat.{0} R ⥤ SingleObj A ⥤ ModuleCat.{0} R where
  obj M :=
    { obj _ := M
      map (a : A) := χ a • 𝟙 M
      map_id _ := (congrArg (· • 𝟙 M) χ.map_one).trans (one_smul _ _)
      map_comp (a b : A) := (congrArg (· • 𝟙 M) (χ.map_mul b a)).trans (mul_smul _ _ _) }
  map f := ⟨fun _ => f, fun _ _ (a : A) => ModuleCat.hom_ext (LinearMap.ext (f.hom.map_smul (χ a)))⟩

def coinvAdj : coinv χ ⊣ scalars χ where
  unit :=
    { app V := ⟨fun _ => ModuleCat.ofHom (coinvRel χ V).mkQ, fun _ _ a => ModuleCat.hom_ext <| LinearMap.ext fun x =>
        (Submodule.Quotient.eq (coinvRel χ V)).2 (Submodule.subset_span ⟨(a, x), rfl⟩)⟩
      naturality _ _ _ := rfl }
  counit :=
    { app M := ModuleCat.ofHom ((coinvRel χ ((scalars χ).obj M)).liftQ .id (Submodule.span_le.2 (by
        rintro _ ⟨x, rfl⟩; exact sub_self (χ x.1 • x.2))))
      naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext (by rintro ⟨x⟩; rfl)) }
  left_triangle_components _ := ModuleCat.hom_ext (LinearMap.ext (by rintro ⟨x⟩; rfl))
  right_triangle_components _ := rfl

instance preservesColimits_twistedChains : PreservesColimitsOfSize.{0, 0} (tch χ) := by
  have := (coinvAdj χ).isLeftAdjoint
  have k (F : GSp ⥤ ChainComplex (ModuleCat.{0} R) ℕ) [PreservesColimitsOfSize.{0, 0} F] :
      PreservesColimitsOfSize.{0, 0} (each _ F ⋙ pack R _ _ ⋙ (coinv χ).mapHomologicalComplex _) :=
    ⟨fun {J} _ => HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n =>
      (inferInstance : PreservesColimitsOfShape J (each _ (F ⋙ HomologicalComplex.eval _ _ n) ⋙ coinv χ))⟩
  exact k _

lemma isSplitMono_whiskerRight_stableChain {J : Type} [Groupoid.{0} J] {X Y : J ⥤ GSp} (f : X ⟶ Y) [Mono f] (n : SimplexCategoryᵒᵖ) :
    IsSplitMono (Functor.whiskerRight f (stableSimplicialChains R ⋙ (evaluation _ _).obj n)) := by
  let m {U V : GSp} (u : U ⟶ V) := BarCell.map (u.app n) (n := n.unop.len)
  have h (j) : Function.Injective (m (f.app j)) := by
    rintro ⟨σ, x, k⟩ ⟨τ, y, l⟩ e
    obtain rfl : σ = τ := congrArg Sigma.fst e
    obtain ⟨e, rfl : k = l⟩ := Prod.ext_iff.1 (eq_of_heq (Sigma.ext_iff.1 e).2)
    rw [show x = y from (GSp.mono_iff (f.app j)).1 inferInstance n _ e]
  have nat {i j} (a : i ⟶ j) (c) : m (f.app j) (m (X.map a) c) = m (Y.map a) (m (f.app i) c) := congrArg (m · c) (f.naturality a)
  have mk {U V : GSp} (u : U ⟶ V) (c) : ((stableSimplicialChains R).map u).app n (stableChainMk R c) = stableChainMk R (m u c) := map_app_stableChainMk R u c
  have this (j) : ∃ r : ((stableSimplicialChains R).obj (Y.obj j)).obj n ⟶ ((stableSimplicialChains R).obj (X.obj j)).obj n,
      ∀ c, r (stableChainMk R c) = Function.extend (m (f.app j)) (stableChainMk R) 0 c := ⟨ModuleCat.ofHom (stableChainDesc R _), stableChainDesc_mk R _⟩
  choose r hr using this
  have k1 (j) : ((stableSimplicialChains R).map (f.app j)).app n ≫ r j = 𝟙 _ := stableChain_hom_ext_mk fun c => by
    rw [ConcreteCategory.comp_apply, mk, hr, (h j).extend_apply, ConcreteCategory.id_apply]
  have k2 (i j) (a : i ⟶ j) : ((stableSimplicialChains R).map (Y.map a)).app n ≫ r j = r i ≫ ((stableSimplicialChains R).map (X.map a)).app n := stableChain_hom_ext_mk fun c => by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, mk, hr, hr]
    by_cases e : ∃ b, m (f.app i) b = c
    · obtain ⟨b, rfl⟩ := e
      rw [← nat, (h j).extend_apply, (h i).extend_apply, mk]
    · rw [Function.extend_apply' _ _ _ e, Function.extend_apply', Pi.zero_apply, Pi.zero_apply, map_zero]
      rintro ⟨b, hb⟩
      refine e ⟨m (X.map (inv a)) b, ?_⟩
      rw [nat, hb]
      exact congrArg (m · c) (Y.map_hom_inv a)
  exact .mk' ⟨⟨r, k2⟩, NatTrans.ext (funext k1)⟩

instance preservesMono_twistedChains : (tch χ).PreservesMonomorphisms := by
  refine ⟨fun f _ => HomologicalComplex.mono_of_mono_f _ fun n => ?_⟩
  have := isSplitMono_whiskerRight_stableChain (R := R) f (op ⦋n⦌)
  unfold tch ch
  generalize stableSimplicialChains R = F at this ⊢
  exact (inferInstance : Mono ((coinv χ).map (Functor.whiskerRight f (F ⋙ (evaluation _ _).obj (op ⦋n⦌)))))
end

open StableRange in
lemma acyclic_cone (R : Type) [CommRing R] (X : GSp) : Acyclic R (P.obj X) := fun i => by
  let b : Bool →o Fin 2 := ⟨fun x => bif x then 1 else 0, by decide⟩
  have T : SimplicialObjectHomotopy (IntervalEndofunctor.π.app X ≫ β X ≫ ιP.app X) (𝟙 _) :=
    ⟨fun _ α => contrAt X (SSet.stdSimplex.objMk (b.comp α)), fun θ _ => (contrAt_map X _ θ).symm,
      fun _ => contrAt_zero X, fun _ => contrAt_one X⟩
  have e := T.H_eq R i
  have z : IsZero ((H R i).obj (base.obj X)) := acyclic_cst R ((level .nil).obj X) i
  rw [IsZero.iff_id_eq_zero, ← (H R i).map_id, ← e, Functor.map_comp, z.eq_zero_of_tgt ((H R i).map _), zero_comp]

lemma exists_cone {𝒞 : Type*} [Category* 𝒞] (X : 𝒞 ⥤ GSp) :
    ∃ (C : _) (c : X ⟶ C), Mono c ∧ ∀ (R : Type) [CommRing R] (c), Acyclic R (C.obj c) :=
  ⟨X ⋙ StableRange.P, X.whiskerLeft StableRange.ιP, (NatTrans.mono_iff_mono_app _).2 fun c => (inferInstance : Mono (StableRange.ιP.app (X.obj c))),
    fun R _ _ => acyclic_cone R _⟩

variable {p : ℕ} [Fact p.Prime] {κ I R : Type} [Field κ] [SmallCategory I] [CommRing R] {χ : κˣ →* R}

scoped instance isEquivalence_curry {A B C : Type*} [Category* A] [Category* B] [Category* C] :
    (Functor.curry : (A × B ⥤ C) ⥤ _).IsEquivalence := Functor.currying.isEquivalence_inverse

instance preservesColimits_twistedChainDiagram : PreservesColimitsOfSize.{0, 0} (diagramTwistedChains χ I) := by unfold diagramTwistedChains; infer_instance
instance preservesMono_twistedChainDiagram : (diagramTwistedChains χ I).PreservesMonomorphisms := by unfold diagramTwistedChains; infer_instance

variable [CharP κ p] [PerfectRing κ p]

lemma isIso_homologyMap_twistedChainDiagram (hχ : IsTeich p χ) {X Y : KSp κ I} {f : X ⟶ Y} (h : stableHomologyEquivalences p _ f) (c : I) (i : ℕ) :
    IsIso (HomologicalComplex.homologyMap (((diagramTwistedChains χ I).map f).app c) i) :=
  have : QuasiIso (((diagramTwistedChains χ I).map f).app c) := hχ.quasiIso (f := (Functor.curry.map f).app c) (quasiIso_twistedChainDiagram_map h c)
  inferInstance

lemma isZero_homology_twistedChainDiagram (hχ : IsTeich p χ) {X : KSp κ I} (h : ∀ c, Acyclic (ZMod p) (X.obj c)) (c : I) (i : ℕ) :
    IsZero ((((diagramTwistedChains χ I).obj X).obj c).homology i) := by
  obtain ⟨O, ⟨o⟩⟩ : ∃ O : KSp κ I, Nonempty (IsInitial O) := ⟨_, ⟨initialIsInitial⟩⟩
  have := isIso_homologyMap_twistedChainDiagram hχ (f := o.to X) (fun c => (isEqv_iff_isIso _ _).2 fun i =>
    ((o.isInitialObj ((evaluation _ _).obj c)).isInitialObj (H (ZMod p) i)).isZero.isIso (h c i) _) c i
  exact IsZero.of_epi (HomologicalComplex.homologyMap (((diagramTwistedChains χ I).map (o.to X)).app c) i)
    ((HomologicalComplex.homologyFunctor _ _ i).map_isZero ((o.isInitialObj (diagramTwistedChains χ I)).isZero.obj c))

end ArtinAllFields.GammaSpaceModel.SphereStraightening
