import Gln.ArtinConjecture.AllFields.GammaSpaces.FibrantReplacement.CechNerve
import Gln.ArtinConjecture.AllFields.GammaSpaces.FibrantReplacement.ReducedGroups
import Gln.ArtinConjecture.AllFields.GammaSpaces.GammaTor.Comparison
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
namespace FibrantReplacement
open Cross (freeM fm freeModuleLift freeModuleLift_generator freeModule_hom_ext freeGammaModule_map_generator freeGammaModule_app_generator T torIso GammaModule)
variable (R : Type) [CommRing R] {X Y : GammaSet₂} {G : FinPt ⥤ GrpCat.{0}} {K L : FinPt}

lemma eqv_disc_iff (f : X ⟶ Y) : IsEqv R (disc.map f) ↔ ∀ i, IsIso ((T R i).map ((freeM R).map f)) :=
  eqv_iff.trans (forall_congr' fun i => NatIso.isIso_map_iff (torIso R i) f)

lemma sm (X : GammaSet₂) {M} (f : K ⟶ L) (g : L ⟶ M) (x) : X.map g (X.map f x) = X.map (f ≫ g) x := by rw [X.map_comp]; rfl

def ofBase (X : GammaSet₂) : (Functor.const _).obj (X.obj .nil) ⟶ X where
  app K := X.map (FinPt.null _ K)
  naturality K _ f := X.map_comp (FinPt.null .nil K) f
def toBase (X : GammaSet₂) : X ⟶ (Functor.const _).obj (X.obj .nil) where
  app K := X.map (FinPt.null K _)
  naturality _ _ f := (X.map_comp _ _).symm.trans (congrArg X.map (comp_null f))
def eps (X : GammaSet₂) : X ⟶ X := toBase X ≫ ofBase X

lemma T_eps (X : GammaSet₂) (i) : (T R i).map ((freeM R).map (eps X)) = 0 := by
  have : IsZero ((T R i).obj ((freeM R).obj ((Functor.const _).obj (X.obj .nil)))) :=
    (acyclic_cst R ((Functor.const _).obj (X.obj .nil)) i).of_iso ((torIso R i).app ((Functor.const _).obj (X.obj .nil))).symm
  rw [eps, Functor.map_comp, Functor.map_comp, this.eq_zero_of_src ((T R i).map _), comp_zero]

lemma free_ext {M : GammaModule R} {f g : (freeM R).obj X ⟶ M} (h : ∀ K x, f.app K (fm R x) = g.app K (fm R x)) : f = g :=
  NatTrans.ext (funext fun K => ModuleCat.hom_ext (freeModule_hom_ext (h K)))

lemma freeModule_map_sub_app (f g : X ⟶ Y) (x : X.obj K) :
    ((freeM R).map f - (freeM R).map g).app K (fm R x) = fm R (f.app K x) - fm R (g.app K x) :=
  congrArg₂ (· - ·) (freeGammaModule_app_generator R f x) (freeGammaModule_app_generator R g x)

def pr (x : X.obj K) (g : G.obj K) : ((freeM R).obj (X ⊗ und G)).obj K := fm R (X := X ⊗ und G) (x, g)

def act (g : G.obj K) : Module.End R (((freeM R).obj (X ⊗ und G)).obj K) :=
  freeModuleLift (X := X ⊗ und G) fun x : X.obj K × G.obj K => pr R x.1 (g * x.2)
lemma act_pairGenerator (g h : G.obj K) (x : X.obj K) : act R g (pr R x h) = pr R x (g * h) := freeModuleLift_generator _ _
lemma map_pr (f : K ⟶ L) (g : G.obj K) (x : X.obj K) :
    ((freeM R).obj (X ⊗ und G)).map f (pr R x g) = pr R (X.map f x) (G.map f g) := freeGammaModule_map_generator R f _
lemma pairGenerator_hom_ext {V : Type} [AddCommGroup V] [Module R V] (a b : ((freeM R).obj (X ⊗ und G)).obj K →ₗ[R] V)
    (h : ∀ x g, a (pr R x g) = b (pr R x g)) : a = b := freeModule_hom_ext fun x => h x.1 x.2

def rho (X : GammaSet₂) (G : FinPt ⥤ GrpCat.{0}) (K) : Representation R (G.obj K) (((freeM R).obj (X ⊗ und G)).obj K) where
  toFun := act R
  map_one' := pairGenerator_hom_ext R _ _ fun x g => by rw [act_pairGenerator, one_mul]; rfl
  map_mul' a b := pairGenerator_hom_ext R _ _ fun x g => by simp only [Module.End.mul_apply, act_pairGenerator, mul_assoc]

def unitPt (G : FinPt ⥤ GrpCat.{0}) : 𝟙_ GammaSet₂ ⟶ und G where
  app K := ↾fun _ => (1 : G.obj K)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ => (map_one (G.map f).hom).symm

def ph (φ : X ⟶ und G) (x : X.obj K) : G.obj K := φ.app K x
lemma map_freeGroupLift (φ : X ⟶ und G) (f : K ⟶ L) (x) : G.map f (ph φ x) = ph φ (X.map f x) := by
  have := ConcreteCategory.congr_hom (φ.naturality f) x
  exact this.symm

def edge (φ : X ⟶ und G) : X ⊗ und G ⟶ und G where
  app K := ↾fun x : X.obj K × G.obj K => (x.2 * ph φ x.1 : G.obj K)
  naturality K _ f := ConcreteCategory.hom_ext _ _ fun x : X.obj K × G.obj K => by
    show G.map f x.2 * ph φ (X.map f x.1) = G.map f (x.2 * ph φ x.1)
    rw [map_mul, map_freeGroupLift]

lemma cayley {P V S : Type} [Group P] [AddCommGroup V] {s : S → P} (hs : ∀ g, g ∈ Subgroup.closure (Set.range s)) (a b : P → V)
    (h1 : a 1 = b 1) (h : ∀ g x, a (g * s x) - a g = b (g * s x) - b g) (g) : a g = b g := by
  induction hs g using Subgroup.closure_induction_right with
  | one => exact h1
  | mul_right g _ _ hy ih => obtain ⟨x, rfl⟩ := hy; simpa [ih] using h g x
  | mul_inv_cancel g _ _ hy ih => obtain ⟨x, rfl⟩ := hy; simpa [ih] using h (g * (s x)⁻¹) x

theorem isEqv_of_foxDerivative (φ : X ⟶ und G) (hG : ∀ g : G.obj .nil, g = 1)
    (hs : ∀ K (g : G.obj K), g ∈ Subgroup.closure (Set.range (ph φ)))
    (hd : ∀ K, ∃ d : G.obj K → ((freeM R).obj (X ⊗ und G)).obj K, d 1 = 0 ∧
      ∀ g x, d (g * ph φ x) - d g = act R g (pr R x 1 - pr R ((eps X).app K x) 1)) : IsEqv R (disc.map φ) := by
  choose d d1 hd using hd
  simp only [map_sub, act_pairGenerator, mul_one] at hd
  have pb (K y) : ph φ (X.map (FinPt.null .nil K) y) = 1 := by rw [← map_freeGroupLift, hG (ph φ y), map_one]
  have pe (K x) : ph φ ((eps X).app K x) = 1 := pb K _
  have dn {K L} (f : K ⟶ L) : ∀ g, d L (G.map f g) = ((freeM R).obj (X ⊗ und G)).map f (d K g) :=
    cayley (hs K) _ _ (by rw [map_one, d1, d1, map_zero]) fun g x => by
      rw [← map_sub, map_mul, map_freeGroupLift, hd, hd, map_sub, map_pr, map_pr, NatTrans.naturality_apply]
  obtain ⟨δ, hδ⟩ : ∃ δ : (freeM R).obj (und G) ⟶ (freeM R).obj (X ⊗ und G), ∀ K g, δ.app K (fm R g) = d K g := by
    refine ⟨⟨fun K => ModuleCat.ofHom (freeModuleLift (X := und G) (d K)), fun K L f => ModuleCat.hom_ext (freeModule_hom_ext fun g => ?_)⟩,
      fun K g => freeModuleLift_generator _ _⟩
    show freeModuleLift (X := und G) (d L) (((freeM R).obj (und G)).map f (fm R g)) =
      ((freeM R).obj (X ⊗ und G)).map f (freeModuleLift (X := und G) (d K) (fm R g))
    rw [freeGammaModule_map_generator, freeModuleLift_generator, freeModuleLift_generator]
    exact dn f g
  let j : X ⟶ X ⊗ und G := lift (𝟙 _) (toUnit _ ≫ unitPt G)
  let β := (freeM R).map (edge φ) - (freeM R).map (snd X (und G))
  have e1 : (freeM R).map φ ≫ δ = (freeM R).map j - (freeM R).map (eps X ≫ j) := free_ext R fun K x => by
    have := hd K 1 x
    rw [one_mul, d1, sub_zero] at this
    rw [freeModule_map_sub_app, NatTrans.comp_app, ConcreteCategory.comp_apply, freeGammaModule_app_generator, hδ]
    exact this
  have e2 : δ ≫ β = (freeM R).map (𝟙 _) - (freeM R).map (eps _) := free_ext R fun K g => by
    let e (g : G.obj K) := fm R (X := und G) g
    have hβ (x g) : β.app K (pr R x g) = e (g * ph φ x) - e g := freeModule_map_sub_app R _ _ _
    have h1 : (eps (und G)).app K g = (1 : G.obj K) := (congrArg (G.map (FinPt.null .nil K)) (hG _)).trans (map_one _)
    rw [freeModule_map_sub_app, NatTrans.comp_app, ConcreteCategory.comp_apply, hδ, h1]
    refine cayley (hs K) (fun g => β.app K (d K g)) (fun g => e g - e 1) (by simp only [d1, map_zero, sub_self]) (fun g x => ?_) g
    beta_reduce
    rw [← map_sub, hd, map_sub, hβ, hβ, pe, mul_one]
    abel
  obtain ⟨P, l, r, s⟩ : ∃ (P : _) (l : _ ⟶ P) (r : _), IsPushout (ofBase X) (lift (𝟙 _) (toUnit _ ≫ unitPt G)) l r :=
    ⟨_, _, _, .of_hasPushout _ _⟩
  obtain ⟨w, hl, hr⟩ := s.exists_desc j (ofBase X ▷ und G) rfl
  have hb : (ofBase X).app .nil = 𝟙 _ := (congrArg X.map (FinPt.hom_ext fun k : Empty => k.elim)).trans (X.map_id .nil)
  have hw := isEqv_pushout_prod R _ _ (hb ▸ Function.bijective_id) ⟨fun a b => (hG a).trans (hG b).symm⟩ s w hl hr
  have e3 : (freeM R).map w ≫ β = (freeM R).map w ≫ ((freeM R).map (fst _ _ ≫ φ) - (freeM R).map (fst _ _ ≫ eps X ≫ φ)) := by
    refine free_ext R fun K p => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, freeGammaModule_app_generator, freeModule_map_sub_app, freeModule_map_sub_app]
    let e (g : G.obj K) := fm R (X := und G) g
    have key (x : X.obj K × G.obj K) (h : x.2 = 1 ∨ ph φ x.1 = 1) :
        e (x.2 * ph φ x.1) - e x.2 = e (ph φ x.1) - e (ph φ ((eps X).app K x.1)) := by
      rcases h with h | h <;> simp only [h, pe, one_mul, mul_one, sub_self]
    refine key (w.app K p) ?_
    rcases Types.eq_or_eq_of_isPushout (s.map ((evaluation _ _).obj K)) p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · have := ConcreteCategory.congr_hom (NatTrans.congr_app hl K) x
      exact .inl (congrArg _root_.Prod.snd this)
    · have := ConcreteCategory.congr_hom (NatTrans.congr_app hr K) x
      exact .inr ((congrArg (fun x : X.obj K × G.obj K => ph φ x.1) this).trans (pb K _))
  rw [eqv_disc_iff] at hw ⊢
  intro i
  have := hw i
  have e4 : (freeM R).map (j ≫ fst _ _) = (freeM R).map (𝟙 _) := rfl
  apply_fun (T R i).map at e1 e2 e3 e4
  simp only [Functor.map_comp, Functor.map_sub, CategoryTheory.Functor.map_id, T_eps, zero_comp, comp_zero, sub_zero, cancel_epi]
    at e1 e2 e3 e4
  exact ⟨(T R i).map δ ≫ (T R i).map ((freeM R).map (fst _ _)), by rw [← Category.assoc, e1, e4], by rw [Category.assoc, ← e3, e2]⟩

lemma Dat.exists_cocycle (E : Dat) {V : Type} [AddCommGroup V] [Module R V] (ρ : Representation R E.P V) (c : E.C → V)
    (h : ∀ x y, E.rel x y → c x = 0) : ∃ d : E.P → V, d 1 = 0 ∧ ∀ g x, d (g * E.gen x) - d g = ρ g (c x) := by
  let _ : MulDistribMulAction E.P (Multiplicative V) :=
    { smul g v := .ofAdd (ρ g v.toAdd)
      one_smul v := LinearMap.congr_fun (map_one ρ) v.toAdd
      mul_smul a b v := LinearMap.congr_fun (map_mul ρ a b) v.toAdd
      smul_mul g a b := map_add (ρ g) a.toAdd b.toAdd
      smul_one g := map_zero (ρ g) }
  let l : E.P →* Multiplicative V ⋊[MulDistribMulAction.toMulAut E.P _] E.P :=
    E.lift (SemidirectProduct.inr.comp E.inl) (fun x => ⟨.ofAdd (c x), E.gen x⟩) fun x y e =>
      SemidirectProduct.ext (h x y e) (E.gen_eq e)
  have h1 : SemidirectProduct.rightHom.comp l = .id _ := E.ext (fun _ => rfl) fun x => by simp [l]
  have h2 (g) : (l g).right = g := DFunLike.congr_fun h1 g
  refine ⟨fun g => (l g).left.toAdd, by simp, fun g x => ?_⟩
  simp only [map_mul, SemidirectProduct.mul_left, toAdd_mul, add_sub_cancel_left, h2]
  rw [Dat.lift_gen]; rfl

theorem isEqv_toFreeSet (X : GammaSet₂) : IsEqv R (disc.map (toFreeSet X)) := by
  let G := freeDat.obj X ⋙ Dat.grp
  refine isEqv_of_foxDerivative R (G := G) (toFreeSet X) (free_nil X) (fun K => ?_) fun K => ?_
  · refine (freeObj X K).ind (p := (· ∈ Subgroup.closure (Set.range (freeObj X K).gen))) (fun y => ?_)
      (fun x => Subgroup.subset_closure ⟨x, rfl⟩) (fun _ _ => mul_mem) fun _ => inv_mem
    rw [show y = 1 from rfl, map_one]; exact one_mem _
  · refine (freeObj X K).exists_cocycle R (rho R X G K) (fun x => pr R x 1 - pr R ((eps X).app K x) 1) ?_
    rintro _ _ ⟨y, rfl⟩
    have : (eps X).app K (X.map (FinPt.null _ K) y) = X.map (FinPt.null _ K) y := by
      show X.map (FinPt.null .nil K) (X.map (FinPt.null K .nil) (X.map (FinPt.null _ K) y)) = _
      rw [sm, sm]; rfl
    beta_reduce
    rw [this, sub_self]
end FibrantReplacement

theorem exists_fibrant_terms : ∃ (Q : GSp ⥤ SimplicialGammaGroup) (η : 𝟭 GSp ⟶ Q ⋙ ofGrp), ∀ X, Special (ofGrp.obj (Q.obj X)) ∧
    ∀ n, IsEqv ℤ (disc.map ((η.app X).app n)) := by
  obtain ⟨Q, η, h⟩ := FibrantReplacement.exists_special
  refine ⟨Q, FibrantReplacement.toFree ≫ Functor.whiskerRight η ofGrp, fun X => ⟨(h X).1, fun n => ?_⟩⟩
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp]
  exact FibrantReplacement.eqv_comp (FibrantReplacement.isEqv_toFreeSet ℤ (X.obj n)) ((h X).2 n)

theorem FibrantReplacement.exists_fibrant' : ∃ (Q : GSp ⥤ SimplicialGammaGroup) (η : 𝟭 GSp ⟶ Q ⋙ ofGrp), ∀ X, Special (ofGrp.obj (Q.obj X)) ∧ IsEqv ℤ (η.app X) := by
  obtain ⟨Q, η, h⟩ := exists_fibrant_terms
  exact ⟨Q, η, fun X => ⟨(h X).1, isEqv_of_terms ℤ _ (h X).2⟩⟩

end ArtinAllFields.GammaSpaceModel
