import Gln.ArtinConjecture.AllFields.GammaSpaces.FibrantReplacement.SpecialGroups
import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.Coefficients
open CategoryTheory Limits Opposite AlgebraicTopology Function
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
variable (R : Type) [CommRing R] {J : Type} (l : Filter J)

def eventuallyZeroSubmodule (M : J → ModuleCat.{0} R) : Submodule R (∀ j, M j) where
  carrier := {x | ∀ᶠ j in l, x j = 0}
  zero_mem' := Filter.Eventually.of_forall fun _ => rfl
  add_mem' h h' := (Filter.Eventually.and h h').mono fun j e => by simp [e.1, e.2]
  smul_mem' _ _ h := Filter.Eventually.mono h fun j e => by simp [e]

def reducedProductModule : (J → ModuleCat.{0} R) ⥤ ModuleCat.{0} R where
  obj M := .of R (_ ⧸ eventuallyZeroSubmodule R l M)
  map f := ModuleCat.ofHom (Submodule.mapQ _ _ (.pi fun j => (f j).hom ∘ₗ .proj j) fun _ h => Filter.Eventually.mono h fun j e => by simp [e])
  map_id _ := ConcreteCategory.hom_ext _ _ (by rintro ⟨x⟩; rfl)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ (by rintro ⟨x⟩; rfl)

def reducedProductSimplicialModule : (J → SimplicialObject (ModuleCat.{0} R)) ⥤ SimplicialObject (ModuleCat.{0} R) := famFlip J _ _ ⋙ each _ (reducedProductModule R l)

section
variable {R} (M : J → SimplicialObject (ModuleCat.{0} R))
def reducedProductMk (n) : (∀ j, (M j).obj n) →ₗ[R] ((reducedProductSimplicialModule R l).obj M).obj n := (eventuallyZeroSubmodule R l fun j => (M j).obj n).mkQ
lemma reducedProductMk_surjective (n) : Surjective (reducedProductMk l M n) := Submodule.mkQ_surjective _
lemma reducedProductMk_eq (n x y) : reducedProductMk l M n x = reducedProductMk l M n y ↔ ∀ᶠ j in l, x j = y j :=
  (Submodule.Quotient.eq _).trans (Filter.eventually_congr (.of_forall fun _ => sub_eq_zero))
lemma reducedProductMk_face {n m} (θ : n ⟶ m) (x) : ((reducedProductSimplicialModule R l).obj M).map θ (reducedProductMk l M n x) = reducedProductMk l M m fun j => (M j).map θ (x j) := rfl
lemma reducedProductMk_map {N} (f : M ⟶ N) (n x) : ((reducedProductSimplicialModule R l).map f).app n (reducedProductMk l M n x) = reducedProductMk l N n fun j => (f j).app n (x j) := rfl

lemma reducedProductMk_d (n : ℕ) (x) : ((alternatingFaceMapComplex _).obj ((reducedProductSimplicialModule R l).obj M)).d (n + 1) n (reducedProductMk l M (op (.mk (n + 1))) x) =
    reducedProductMk l M (op (.mk n)) fun j => ((alternatingFaceMapComplex _).obj (M j)).d (n + 1) n (x j) := by
  have e : (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • fun j => (M j).δ i (x j)) = fun j => ((alternatingFaceMapComplex _).obj (M j)).d (n + 1) n (x j) :=
    funext fun j => (Finset.sum_apply _ _ _).trans (Moore.alternatingFaceMapComplex_d_apply (M j) n (x j)).symm
  refine (Moore.alternatingFaceMapComplex_d_apply _ n _).trans (Eq.trans ?_ (congrArg (reducedProductMk l M _) e))
  simp only [map_sum, map_zsmul]; rfl

open HomologicalComplex Moore in
lemma Moore.quasiIso_rprod {P Q N : ChainComplex (ModuleCat.{0} R) ℕ} {L : J → ChainComplex (ModuleCat.{0} R) ℕ} (q : P ⟶ Q) (π : ∀ j, P ⟶ L j)
    (c : Q ⟶ N) (m : ∀ n, (∀ j, (L j).X n) →ₗ[R] N.X n) (ms : ∀ n, Surjective (m n)) (me : ∀ n x y, m n x = m n y ↔ ∀ᶠ j in l, x j = y j)
    (md : ∀ n x, N.d (n + 1) n (m _ x) = m n fun j => (L j).d (n + 1) n (x j)) (w : ∀ n x, c.f n (q.f n x) = m n fun j => (π j).f n x)
    (hπ : ∀ i, Surjective fun x j => homologyMap (π j) i x)
    (hq : ∀ i, Surjective (homologyMap q i) ∧ ∀ x, homologyMap q i x = 0 ↔ ∀ᶠ j in l, homologyMap (π j) i x = 0) : QuasiIso c := by
  refine (quasiIso_iff _).2 fun i => (quasiIsoAt_iff_isIso_homologyMap _ _).2 <| (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero (homologyMap c i).hom).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := (hq i).1 x
    obtain ⟨x, rfl⟩ := homologyπ_surj P i x
    rw [(hq i).2]
    simp only [map_homologyπ, homologyπ_eq_zero, iCycles_map, w, (ms _).exists, md, me] at hx ⊢
    exact hx.elim fun y h => h.mono fun j e => ⟨_, e⟩
  · obtain ⟨z, rfl⟩ := homologyπ_surj N i y
    obtain ⟨y, hy⟩ := ms i (N.iCycles i z)
    have : ∀ᶠ j in l, ∃ t, (L j).iCycles i t = y j := by
      rcases i with _ | i
      · exact .of_forall fun j => exists_cycles _ _ (by simp)
      · have h0 : 0 = m i fun _ => 0 := by simpa using w i 0
        have := d_iCycles N (i + 1) i z
        rw [← hy, md, h0, me] at this
        exact this.mono fun j e => exists_cycles _ _ (by simpa using e)
    obtain ⟨t, ht⟩ := Filter.skolem.1 this
    obtain ⟨x, hx⟩ := (hπ i).comp (homologyπ_surj P i) fun j => (L j).homologyπ i (t j)
    have hx j : homologyMap (π j) i (P.homologyπ i x) - (L j).homologyπ i (t j) = 0 := sub_eq_zero.2 (congrFun hx j)
    refine ⟨homologyMap q i (P.homologyπ i x), sub_eq_zero.1 ?_⟩
    simp only [map_homologyπ, ← map_sub, homologyπ_eq_zero] at hx ⊢
    choose b hb using hx
    refine ⟨m _ b, ?_⟩
    simp only [md, hb, map_sub, iCycles_map, w, ← hy]
    rw [← map_sub, me]
    exact ht.mono fun j e => by simp [e]
end

abbrev stableChainFamily : (J → GSp) ⥤ (J → SimplicialObject (ModuleCat.{0} R)) where
  obj X j := (stableSimplicialChains R).obj (X j)
  map f j := (stableSimplicialChains R).map (f j)
  map_id X := funext fun j => (stableSimplicialChains R).map_id (X j)
  map_comp f g := funext fun j => (stableSimplicialChains R).map_comp (f j) (g j)

lemma surjective_stableChain_toReducedProduct (X : J → GSp) (n) : Surjective (((stableSimplicialChains R).map ((toReducedProduct l).app X)).app n) := by
  refine LinearMap.range_eq_top.1 (top_le_iff.1 ((stableChainBasis R _ n).span_eq.ge.trans (Submodule.span_le.2 ?_)))
  rintro _ ⟨⟨σ, ⟨x⟩, k⟩, rfl⟩
  exact ⟨stableChainMk R (X := (pi J).obj X) ⟨σ, x, k⟩, (map_app_stableChainMk R _ _).trans (stableChainBasis_apply R _).symm⟩

lemma exists_stableChainReducedProduct : ∃ c : rprod l ⋙ stableSimplicialChains R ⟶ stableChainFamily R ⋙ reducedProductSimplicialModule R l, ∀ X n x, (c.app X).app n (((stableSimplicialChains R).map ((toReducedProduct l).app X)).app n x) =
    reducedProductMk l (fun j => (stableSimplicialChains R).obj (X j)) n fun j => ((stableSimplicialChains R).map (piProj X j)).app n x := by
  have gen (F : GSp ⥤ SimplicialObject (ModuleCat.{0} R)) (s : ∀ X n, Surjective ((F.map ((toReducedProduct l).app X)).app n))
      (h : ∀ X n, ∃ c : _ ⟶ ((reducedProductSimplicialModule R l).obj fun j => F.obj (X j)).obj n, (F.map ((toReducedProduct l).app X)).app n ≫ c =
        ModuleCat.ofHom (reducedProductMk l (fun j => F.obj (X j)) n ∘ₗ .pi fun j => ((F.map (piProj X j)).app n).hom)) :
      ∃ c : rprod l ⋙ F ⟶ Functor.pi (fun _ => F) ⋙ reducedProductSimplicialModule R l, ∀ X n x, (c.app X).app n ((F.map ((toReducedProduct l).app X)).app n x) =
        reducedProductMk l (fun j => F.obj (X j)) n fun j => (F.map (piProj X j)).app n x := by
    choose c h using h
    have e X n x : c X n ((F.map ((toReducedProduct l).app X)).app n x) = reducedProductMk l (fun j => F.obj (X j)) n fun j => (F.map (piProj X j)).app n x :=
      ConcreteCategory.congr_hom (h X n) x
    have sq {A B C E : GSp} {f : A ⟶ B} {g : B ⟶ E} {u : A ⟶ C} {v : C ⟶ E} (w : f ≫ g = u ≫ v) n x :
      (F.map g).app n ((F.map f).app n x) = (F.map v).app n ((F.map u).app n x) := by simpa using congrArg (fun t => (F.map t).app n x) w
    have n1 X n m (θ : n ⟶ m) x : c X m ((F.obj _).map θ x) = ((reducedProductSimplicialModule R l).obj _).map θ (c X n x) := by
      obtain ⟨x, rfl⟩ := s X n x
      rw [← NatTrans.naturality_apply, e, e, reducedProductMk_face]
      simp only [NatTrans.naturality_apply]
    have n2 X Y (f : X ⟶ Y) n x : c Y n ((F.map ((rprod l).map f)).app n x) =
        ((reducedProductSimplicialModule R l).map (X := fun j => F.obj (X j)) (Y := fun j => F.obj (Y j)) fun j => F.map (f j)).app n (c X n x) := by
      obtain ⟨x, rfl⟩ := s X n x
      rw [← sq ((toReducedProduct l).naturality f), e, e]
      exact congrArg (reducedProductMk l _ n) (funext fun j => sq (show (pi J).map f ≫ piProj Y j = piProj X j ≫ f j from rfl) n x)
    exact ⟨⟨fun X => ⟨c X, fun n m θ => ConcreteCategory.hom_ext _ _ (n1 X n m θ)⟩,
      fun X Y f => NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ (n2 X Y f n))⟩, e⟩
  refine gen (stableSimplicialChains R) (surjective_stableChain_toReducedProduct R l) fun X n => ?_
  let v (c : BarCell (((rprod l).obj X).obj n) n.unop.len) :=
    reducedProductMk l (fun j => (stableSimplicialChains R).obj (X j)) n fun j => stableChainMk R (X := X j) ⟨c.1, Quot.out c.2.1 j, c.2.2⟩
  refine ⟨ModuleCat.ofHom (stableChainDesc R v), stableChain_hom_ext_mk fun c => ?_⟩
  refine (congrArg (stableChainDesc R v) (map_app_stableChainMk R ((toReducedProduct l).app X) c)).trans ?_
  refine (stableChainDesc_mk R _ _).trans ((reducedProductMk_eq l _ n _ _).2 (Filter.Eventually.mono (Quotient.mk_out (s := l.productSetoid _) c.2.1) fun j e => ?_))
  exact (congrArg (fun t => stableChainMk R (X := X j) (n := n) ⟨c.1, t, c.2.2⟩) e).trans (map_app_stableChainMk R (piProj X j) c).symm

def stableChainReducedProduct : rprod l ⋙ stableSimplicialChains R ⟶ stableChainFamily R ⋙ reducedProductSimplicialModule R l := (exists_stableChainReducedProduct R l).choose

lemma stableChainReducedProduct_apply (X n x) : ((stableChainReducedProduct R l).app X).app n (((stableSimplicialChains R).map ((toReducedProduct l).app X)).app n x) =
    reducedProductMk l (fun j => (stableSimplicialChains R).obj (X j)) n fun j => ((stableSimplicialChains R).map (piProj X j)).app n x := (exists_stableChainReducedProduct R l).choose_spec X n x

lemma quasiIso_stableChainReducedProduct_of (X : J → GSp) (hπ : ∀ i, Surjective fun x j => (H R i).map (piProj X j) x)
    (hq : ∀ i, Surjective ((H R i).map ((toReducedProduct l).app X)) ∧ ∀ x, (H R i).map ((toReducedProduct l).app X) x = 0 ↔ ∀ᶠ j in l, (H R i).map (piProj X j) x = 0) :
    QuasiIso ((alternatingFaceMapComplex _).map ((stableChainReducedProduct R l).app X)) :=
  Moore.quasiIso_rprod l ((ch R).map ((toReducedProduct l).app X)) (fun j => (ch R).map (piProj X j)) _ (fun n => reducedProductMk l (fun j => (stableSimplicialChains R).obj (X j)) (op (.mk n)))
    (fun _ => reducedProductMk_surjective l _ _) (fun n => reducedProductMk_eq l (fun j => (stableSimplicialChains R).obj (X j)) (op (.mk n)))
    (reducedProductMk_d l fun j => (stableSimplicialChains R).obj (X j)) (fun _ => stableChainReducedProduct_apply R l X _) hπ hq

theorem quasiIso_stableChainReducedProduct (p a : ℕ) [Fact p.Prime] (G : J → SimplicialGammaGroup) (hG : ∀ j, Special (ofGrp.obj (G j))) :
    QuasiIso ((alternatingFaceMapComplex _).map ((stableChainReducedProduct (ZMod (p ^ a)) l).app fun j => ofGrp.obj (G j))) :=
  quasiIso_stableChainReducedProduct_of _ l _ (fun i => (bijective_H_pi p a G hG i).2) (homology_reducedProduct p a l G hG)

end ArtinAllFields.GammaSpaceModel
