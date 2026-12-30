import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.LinearRange
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.DegreeShift
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.SequentialColimits
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.StableRange

open HomologicalComplex
variable (R : Type) [CommRing R]

def qC (G : GammaSet₂) : (ModuleCat.free R).obj (G.obj .one) ⟶ (redLin R).obj G := ModuleCat.ofHom (redLinRel R G).mkQ
@[simp] lemma toReducedLinear_freeMk (G : GammaSet₂) (x) : qC R G (ModuleCat.freeMk x) = reducedLinearMk R x := rfl

lemma isIso_free_map_comp_toReducedLinear {G : GammaSet₂} {B : Type} (c : B ⟶ G.obj .one) (g : G.obj .one → (ModuleCat.free R).obj B) (h₁ : ∀ b, g (c b) = ModuleCat.freeMk b)
    (h₂ : ∀ b, g (G.map (FinPt.null _ _) (c b)) = 0) (h₃ : ∀ x, ∃ b, x = c b ∨ x = G.map (FinPt.null _ _) (c b)) :
    IsIso ((ModuleCat.free R).map c ≫ qC R G) :=
  ⟨rDesc R g, ModuleCat.free_hom_ext (by simp [h₁, h₂]), r_ext R fun x => by obtain ⟨b, rfl | rfl⟩ := h₃ x <;> simp [h₁, h₂]⟩

structure RedPart {C : Type*} [Category* C] [Abelian C] (U : SSet.{0} ⥤ C) (V : GSp ⥤ C) where
  q (X) : U.obj ((level .one).obj X) ⟶ V.obj X
  s (X) : V.obj X ⟶ U.obj ((level .one).obj X)
  q_nat {X Y} (f : X ⟶ Y) : U.map ((level .one).map f) ≫ q Y = q X ≫ V.map f
  s_nat {X Y} (f : X ⟶ Y) : s X ≫ U.map ((level .one).map f) = V.map f ≫ s Y
  s_q (X) : s X ≫ q X = 𝟙 _
  total (X) : q X ≫ s X + U.map ((levelMap (FinPt.null .one .nil)).app X) ≫ U.map ((levelMap (FinPt.null .nil .one)).app X) = 𝟙 _
  free (B) : IsIso (U.map (copy (some ()) B) ≫ q (free.obj B))

namespace RedPart
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D] {U : SSet.{0} ⥤ C} {V : GSp ⥤ C} (r : RedPart U V)

def map (F : C ⥤ D) [F.Additive] : RedPart (U ⋙ F) (V ⋙ F) where
  q X := F.map (r.q X)
  s X := F.map (r.s X)
  q_nat f := map_sq F (r.q_nat f)
  s_nat f := map_sq F (r.s_nat f)
  s_q X := by have := F.congr_map (r.s_q X); rwa [F.map_comp, F.map_id] at this
  total X := by have := F.congr_map (r.total X); rwa [F.map_add, F.map_comp, F.map_comp, F.map_id] at this
  free B := by have := @Functor.map_isIso _ _ _ _ _ _ F _ (r.free B); rwa [F.map_comp] at this

include r

lemma isIso {X Y : GSp} (hX : Reduced X) (hY : Reduced Y) (f : X ⟶ Y) (h : IsIso (V.map f)) : IsIso (U.map ((level .one).map f)) := by
  have : IsIso ((level .nil).map f) := (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2
    ⟨fun _ _ _ => red_eq hX n _ _, fun _ => ⟨(hX n).some.default, red_eq hY n _ _⟩⟩
  have k {K L} (u : K ⟶ L) := map_sq U ((levelMap u).naturality f)
  refine ⟨r.q Y ≫ inv (V.map f) ≫ r.s X + U.map ((levelMap (FinPt.null .one .nil)).app Y) ≫ inv (U.map ((level .nil).map f)) ≫
    U.map ((levelMap (FinPt.null .nil .one)).app X), ?_, ?_⟩
  · rw [Preadditive.comp_add, reassoc_of% r.q_nat f, reassoc_of% k, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc, r.total]
  · simp only [Preadditive.add_comp, Category.assoc, r.s_nat, ← k, IsIso.inv_hom_id_assoc, r.total]

lemma isIso_map_assembly_of_isZero_point {X : GSp} (hX : Reduced X) (h : IsZero (U.obj ((Functor.const _).obj Unit))) : IsIso (V.map (assembly.app X)) := by
  have e : (level .nil).obj X ≅ (Functor.const _).obj Unit := NatIso.ofComponents (fun n => (@Equiv.equivPUnit _ (hX n).some).toIso) fun _ => rfl
  have t := r.total X
  rw [(h.of_iso (U.mapIso e)).eq_of_tgt (U.map _) 0, zero_comp, add_zero] at t
  have : IsIso (r.q X) := ⟨_, t, r.s_q X⟩
  have := r.free ((level .one).obj X)
  have k (a : GammaSpaceModel.free.obj ((level .one).obj X) ⟶ X) (ha : copy (some ()) _ ≫ (level .one).map a = 𝟙 _) : IsIso (V.map a) := by
    rw [← isIso_comp_left_iff (U.map (copy (some ()) _) ≫ r.q _), Category.assoc, ← r.q_nat, ← U.map_comp_assoc, ha]
    infer_instance
  exact k _ (copy_comp_level_map_assembly X)

omit r in
lemma of_terms {F : Type ⥤ C} {L : GammaSet₂ ⥤ C} (q : ∀ G : GammaSet₂, F.obj (G.obj .one) ⟶ L.obj G) (s : ∀ G : GammaSet₂, L.obj G ⟶ F.obj (G.obj .one))
    (hq : ∀ (G G' : GammaSet₂) (f : G ⟶ G'), F.map (f.app _) ≫ q G' = q G ≫ L.map f) (hs : ∀ (G G' : GammaSet₂) (f : G ⟶ G'), s G ≫ F.map (f.app _) = L.map f ≫ s G')
    (h₁ : ∀ G, s G ≫ q G = 𝟙 _) (h₂ : ∀ G, q G ≫ s G + F.map (G.map (FinPt.null .one .nil)) ≫ F.map (G.map (FinPt.null .nil .one)) = 𝟙 _)
    (h₃ : ∀ B n, IsIso (F.map ((copy (some ()) B).app n) ≫ q ((GammaSpaceModel.free.obj B).obj n))) : Nonempty (RedPart (each _ F) (each _ L)) :=
  ⟨fun X => ⟨fun _ => q _, fun _ _ θ => hq _ _ (X.map θ)⟩, fun X => ⟨fun _ => s _, fun _ _ θ => (hs _ _ (X.map θ)).symm⟩,
    fun f => NatTrans.ext (funext fun n => hq _ _ (f.app n)), fun f => NatTrans.ext (funext fun n => hs _ _ (f.app n)),
    fun X => NatTrans.ext (funext fun n => h₁ (X.obj n)), fun X => NatTrans.ext (funext fun n => h₂ (X.obj n)),
    fun B => (NatTrans.isIso_iff_isIso_app _).2 (h₃ B)⟩
end RedPart

lemma redPart (j : ℕ) : Nonempty (RedPart (SimplicialSetHomology R j) (ReducedLevelOneHomology R j)) := by
  obtain ⟨r⟩ := RedPart.of_terms (F := ModuleCat.free R) (qC R) (fun _ => rDesc R ModuleCat.freeMk) (fun _ _ _ => ModuleCat.free_hom_ext (by simp))
    (fun _ _ _ => r_ext R (by simp)) (fun _ => r_ext R (by simp)) (fun _ => ModuleCat.free_hom_ext (by gsimp [gammaSet_map_map]))
    fun B n => isIso_free_map_comp_toReducedLinear R _ (fun x => Option.elim x.2 0 fun _ => ModuleCat.freeMk x.1) (fun _ => rfl) (fun _ => rfl)
      (by rintro ⟨b, _ | _⟩; exacts [⟨b, .inr rfl⟩, ⟨b, .inl rfl⟩])
  exact ⟨r.map (SimplicialModuleHomology R j)⟩

theorem AddBelow.isIso_homology_assembly_of_additive_below {X : GSp} {c i : ℕ} (h : AddBelow R c X) (hX : Reduced X) (h0 : i ≠ 0) (hi : i + 1 < c) :
    IsIso ((H R i).map (assembly.app X)) :=
  (isIso_homology_map_iff_reducedLevelOne R (X := (level .one ⋙ free).obj X) (Y := (𝟭 _).obj X) 
    (addBelow_of_lin R (X := free.obj ((level .one).obj X)) (fun _ _ x => ⟨pnt x.2, (x.1, some ()), rfl⟩) c) h hi _).2 <|
    (redPart R i).some.isIso_map_assembly_of_isZero_point hX ((isZero_const _ i h0).of_iso ((SimplicialModuleHomology R i).mapIso (Functor.constComp _ Unit (ModuleCat.free R))))

def HsIso (j : ℕ) : SSet.homologyFunctor.{0} (ModuleCat.of R R) j ≅ SimplicialSetHomology R j :=
  have e : coyoneda.obj (op (ModuleCat.of R R)) ≅ forget _ :=
    NatIso.ofComponents (fun M => (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf R R M).toEquiv).toIso) fun _ => rfl
  Functor.isoWhiskerRight ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).mapIso
    (((sigmaConstAdj _).ofNatIsoRight e).leftAdjointUniq (ModuleCat.adj R))) (SimplicialModuleHomology R j)

theorem isIso_level {X Y : GSp} {c j : ℕ} {f : X ⟶ Y} (hf : IsEqv R f) (hX : Reduced X) (hY : Reduced Y) (aX : AddBelow R c X)
    (aY : AddBelow R c Y) (hj : j + 1 < c) : IsIso (SSet.homologyMap ((level .one).map f) (ModuleCat.of R R) j) :=
  (NatIso.isIso_map_iff (HsIso R j) _).2 ((redPart R j).some.isIso hX hY f ((isIso_homology_map_iff_reducedLevelOne R aX aY hj f).1 ((isEqv_iff_isIso R f).1 hf j)))

lemma quasiIso_glue {A B C D B' C' D' : ChainComplex (ModuleCat.{0} R) ℕ} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v} {f' : A ⟶ B'} {g' : A ⟶ C'}
    {u' : B' ⟶ D'} {v'} [Mono f] [Mono f'] (s : IsPushout f g u v) (s' : IsPushout f' g' u' v') {b c d} (h₁ : f ≫ b = f') (h₂ : g ≫ c = g')
    (h₃ : u ≫ d = b ≫ u') (h₄ : v ≫ d = c ≫ v') (z : ∀ i, IsZero ((B ⊞ C).homology i)) (z' : ∀ i, IsZero ((B' ⊞ C').homology i)) : QuasiIso d :=
  HomologySequence.quasiIso_τ₃ (S₁ := .mk (biprod.lift f (-g)) (biprod.desc u v) s.shortComplex.zero)
    (S₂ := .mk (biprod.lift f' (-g')) (biprod.desc u' v') s'.shortComplex.zero)
    ⟨𝟙 A, biprod.map b c, d, by apply biprod.hom_ext <;> simp [h₁, h₂], by apply biprod.hom_ext' <;> simp [h₃, h₄]⟩
    (Formal.shortExact_square s) (Formal.shortExact_square s') (inferInstance : QuasiIso (𝟙 A))
    ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ _).2 ((z i).isIso (z' i) _)⟩

lemma isEqv_glue {A B C D B' C' D' : GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v} {f' : A ⟶ B'} {g' : A ⟶ C'}
    {u' : B' ⟶ D'} {v'} (s : IsPushout f g u v) (s' : IsPushout f' g' u' v') (_ : Mono f) (_ : Mono f') {b c d}
    (h₃ : u ≫ d = b ≫ u') (h₄ : v ≫ d = c ≫ v') (h₁ : f ≫ b = f') (h₂ : g ≫ c = g')
    (hB : Acyclic R B) (hC : Acyclic R C) (hB' : Acyclic R B') (hC' : Acyclic R C') : IsEqv R d :=
  quasiIso_glue R (s.map (ch R)) (s'.map (ch R)) (by rw [← h₁, Functor.map_comp]) (by rw [← h₂, Functor.map_comp]) (map_sq _ h₃) (map_sq _ h₄)
    (fun i => isZero_biprod (hB i) (hC i)) fun i => isZero_biprod (hB' i) (hC' i)

lemma exists_raises (C : GSp ⥤ ChainComplex (ModuleCat.{0} R) ℕ) (h : ∃ τ : C ⋙ raise R ⟶ deloop ⋙ C, ∀ X, QuasiIso (τ.app X)) (N : ℕ) :
    ∃ τ : C ⋙ raises R N ⟶ iteratedDeloop N ⋙ C, ∀ X, QuasiIso (τ.app X) := by
  obtain ⟨τ, h⟩ := h
  induction N with
  | zero => exact ⟨𝟙 C, fun X => inferInstanceAs (QuasiIso (𝟙 (C.obj X)))⟩
  | succ N ih =>
    obtain ⟨σ, h'⟩ := ih
    exact ⟨Functor.whiskerRight σ (raise R) ≫ Functor.whiskerLeft (iteratedDeloop N) τ, fun X =>
      quasiIso_comp ((raise R).map (σ.app X)) (τ.app _) (hφ := quasiIso_raise _ (h' X)) (hφ' := h _)⟩

end ArtinAllFields.GammaSpaceModel.StableRange
