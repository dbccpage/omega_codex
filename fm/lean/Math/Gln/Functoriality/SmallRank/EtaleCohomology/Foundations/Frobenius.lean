import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
section
open CategoryTheory Limits Opposite
noncomputable section
namespace EtaleCohomologyTheory
section
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {F F' : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

lemma dNat_app_Q (τ : F ⟶ F') (K : CochainComplex A ℤ) :
    (dNat τ).app (DerivedCategory.Q.obj K) = F.mapDerivedCategoryFactors.hom.app K ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex τ _).app K) ≫
        F'.mapDerivedCategoryFactors.inv.app K :=
  Localization.liftNatTrans_app _ _ _ _ _ _ _ K

lemma cplx_single (τ : F ⟶ F') (G : A) :
    (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app G ≫
      (NatTrans.mapHomologicalComplex τ _).app ((HomologicalComplex.single A (.up ℤ) 0).obj G) ≫
        (HomologicalComplex.singleMapHomologicalComplex F' (.up ℤ) 0).hom.app G =
      (HomologicalComplex.single B (.up ℤ) 0).map (τ.app G) := by
  apply HomologicalComplex.to_single_hom_ext
  simp [HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self, HomologicalComplex.comp_f]

theorem dNat_single (τ : F ⟶ F') (G : A) :
    (dNat τ).app ((DerivedCategory.singleFunctor A 0).obj G) ≫
        (F'.mapDerivedCategorySingleFunctor 0).hom.app G =
      (F.mapDerivedCategorySingleFunctor 0).hom.app G ≫
        (DerivedCategory.singleFunctor B 0).map (τ.app G) := by
  rw [← cancel_epi ((F.mapDerivedCategorySingleFunctor 0).inv.app G), Iso.inv_hom_id_app_assoc]
  have e1 := F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app G
  have e2 := F'.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app G
  have h := dNat_app_Q τ ((HomologicalComplex.single A (.up ℤ) 0).obj G)
  have e3 := congrArg DerivedCategory.Q.map (cplx_single τ G)
  have gen : ∀ {a b c d e f : DerivedCategory B} (i : a ⟶ b) (j : b ⟶ c) (m : c ⟶ d) (k : d ⟶ e) (l : e ⟶ f),
      i ≫ (j ≫ m ≫ k) ≫ l = (i ≫ j) ≫ m ≫ (k ≫ l) := by intros; simp
  refine (congrArg (fun x => _ ≫ x ≫ _) h).trans ((gen _ _ _ _ _).trans ?_)
  refine (congrArg₂ (fun x y => x ≫ _ ≫ y) e1 e2).trans ?_
  exact (congrArg (_ ≫ ·) (DerivedCategory.Q.map_comp _ _).symm).trans
    ((DerivedCategory.Q.map_comp _ _).symm.trans e3)
end

section
variable {C : Type*} [Category* C] [HasShift C ℤ] {T₀ T : C ⥤ C} [T₀.CommShift ℤ] [T.CommShift ℤ]

theorem shift_swap (β : T₀ ⟶ T) [NatTrans.CommShift β ℤ] {P K : C} {n : ℤ} (c : ShiftedHom P K n)
    (iK : T₀.obj K ⟶ K) (iP : T₀.obj P ⟶ P) [IsIso iP] (a : T.obj K ⟶ K) (u : T.obj P ⟶ P) [IsIso u]
    (H : (c.map T₀).comp (ShiftedHom.mk₀ 0 rfl iK) (zero_add n) =
      (ShiftedHom.mk₀ 0 rfl iP).comp c (add_zero n))
    (h₁ : β.app K ≫ a = iK) (h₂ : β.app P ≫ u = iP) :
    (c.map T).comp (ShiftedHom.mk₀ 0 rfl a) (zero_add n) =
      (ShiftedHom.mk₀ 0 rfl u).comp c (add_zero n) := by
  have hb : IsIso (β.app P) := by
    have : β.app P = iP ≫ inv u := by rw [← h₂]; simp
    rw [this]; infer_instance
  have nat := c.map_naturality β
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at nat H ⊢
  rw [← cancel_epi (β.app P), ← Category.assoc, ← nat, Category.assoc, ← Functor.map_comp, h₁, H, ← h₂,
    Category.assoc]
end
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
noncomputable section
namespace EtaleCohomologyTheory
variable {V W : SmallScheme₂}

def qPow (R : Type) [CommRing R] (p r : ℕ) (hp : p.Prime) (h : (p : R) = 0) : R →+* R where
  toFun a := a ^ p ^ r
  map_one' := one_pow _
  map_mul' a b := mul_pow a b _
  map_zero' := zero_pow (pow_ne_zero _ hp.ne_zero)
  map_add' a b := by
    obtain ⟨c, hc⟩ := exists_add_pow_prime_pow_eq hp a b r
    rw [hc, h]; simp

variable (p r : ℕ) (hp : p.Prime) (V) (h : (p : Γ(V, ⊤)) = 0)
include h in
lemma natCast_char_section_eq_zero (U : V.Opens) : (p : Γ(V, U)) = 0 := by
  have := congrArg (V.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom h
  simpa using this

def frobeniusOnSections : V.presheaf ⟶ (TopCat.Presheaf.pushforward _ (𝟙 V.toTopCat)).obj V.presheaf where
  app U := CommRingCat.ofHom (qPow Γ(V, U.unop) p r hp (natCast_char_section_eq_zero V p h U.unop))
  naturality U U' a := by
    ext x
    exact (map_pow (V.presheaf.map a).hom x _).symm

def presheafedSpaceFrobenius : V.toPresheafedSpace.Hom V.toPresheafedSpace := ⟨𝟙 _, frobeniusOnSections V p r hp h⟩

lemma presheafedSpaceFrobenius_stalkMap (x : V) (y : V.presheaf.stalk x) : (presheafedSpaceFrobenius V p r hp h).stalkMap x y = y ^ p ^ r := by
  obtain ⟨U, hx, a, rfl⟩ := V.presheaf.exists_germ_eq y
  have := PresheafedSpace.stalkMap_germ_apply (presheafedSpaceFrobenius V p r hp h) U x hx a
  exact this.trans (map_pow (V.presheaf.germ U x hx).hom a _)

def frob : V ⟶ V := Scheme.Hom.mk ⟨presheafedSpaceFrobenius V p r hp h, fun x => ⟨fun y hy => by
  have h2 : IsUnit (y ^ p ^ r) := (presheafedSpaceFrobenius_stalkMap V p r hp h x y) ▸ hy
  exact (isUnit_pow_iff (pow_ne_zero _ hp.ne_zero)).1 h2⟩⟩

lemma frob_pt (x : V) : frob V p r hp h x = x := rfl

lemma frob_appLE (U : V.Opens) (e : U ≤ frob V p r hp h ⁻¹ᵁ U) (a : Γ(V, U)) :
    (frob V p r hp h).appLE U U e a = a ^ p ^ r := by
  have : (frob V p r hp h).appLE U U e = (frob V p r hp h).app U := by
    refine (congrArg (_ ≫ ·) (V.presheaf.map_id (op U))).trans (Category.comp_id _)
  rw [this]; rfl

variable {V}
lemma hom_ext' {f g : V ⟶ W} (hb : ∀ x, f x = g x)
    (hs : ∀ (U : W.Opens) (O : V.Opens) (e₁ : O ≤ f ⁻¹ᵁ U) (e₂ : O ≤ g ⁻¹ᵁ U) (a : Γ(W, U)),
      f.appLE U O e₁ a = g.appLE U O e₂ a) : f = g := by
  have hb' : f.base = g.base := by ext x; exact hb x
  refine Scheme.Hom.ext hb' fun U => ?_
  refine ((congrArg (· ≫ _) f.app_eq_appLE).trans (f.appLE_map _ _)).trans (Eq.trans ?_ g.appLE_eq_app)
  ext a
  exact hs _ _ _ _ a

theorem frob_sq (F : V ⟶ V) (G : W ⟶ W) (a : V ⟶ W) (q : ℕ) (h₁ : ∀ x, F x = x) (h₂ : ∀ x, G x = x)
    (h₃ : ∀ (U : V.Opens) (e : U ≤ F ⁻¹ᵁ U) (s : Γ(V, U)), F.appLE U U e s = s ^ q)
    (h₄ : ∀ (U : W.Opens) (e : U ≤ G ⁻¹ᵁ U) (s : Γ(W, U)), G.appLE U U e s = s ^ q) :
    F ≫ a = a ≫ G := by
  have eF : ∀ U : V.Opens, U ≤ F ⁻¹ᵁ U := fun U x hx => by
    show F x ∈ U
    rwa [h₁]
  have eG : ∀ U : W.Opens, U ≤ G ⁻¹ᵁ U := fun U x hx => by
    show G x ∈ U
    rwa [h₂]
  refine hom_ext' (fun x => ?_) fun U O e₁ e₂ s => ?_
  · simp [h₁, h₂]
  · have e₃ : O ≤ a ⁻¹ᵁ U := fun x hx => by
      have : a (F x) ∈ U := e₁ hx
      rwa [h₁] at this
    have A : (F ≫ a).appLE U O e₁ = a.appLE U O e₃ ≫ F.appLE O O (eF O) :=
      (Scheme.Hom.appLE_comp_appLE F a U O O e₃ (eF O)).symm
    have B : (a ≫ G).appLE U O e₂ = G.appLE U U (eG U) ≫ a.appLE U O e₃ :=
      (Scheme.Hom.appLE_comp_appLE a G U U O (eG U) e₃).symm
    rw [A, B]
    simp [h₃, h₄]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

section site
variable (Fr : X ⟶ X) (Φ : ∀ V : X.Etale, V.left ⟶ V.left)
  (hN : ∀ {V W : X.Etale} (a : V ⟶ W), Φ V ≫ a.left = a.left ≫ Φ W)
  (hS : ∀ V : X.Etale, Φ V ≫ eh V = eh V ≫ Fr)

include hS in
lemma etaleBaseChangeFst_frobenius_comm (V : X.Etale) :
    (etaleBaseChangeFst (𝟙 X) V ≫ Φ V) ≫ eh V = eh ((bcE (𝟙 X)).obj V) ≫ Fr := by
  have w : etaleBaseChangeFst (𝟙 X) V ≫ eh V = eh ((bcE (𝟙 X)).obj V) ≫ 𝟙 X := (etaleBaseChange_isPullback (𝟙 X) V).w
  rw [Category.assoc, hS, ← Category.assoc, w, Category.comp_id]

def etaleRelativeFrobenius (V : X.Etale) : (bcE (𝟙 X)).obj V ⟶ (bcE Fr).obj V :=
  etaleHomMk ((etaleBaseChange_isPullback Fr V).lift (etaleBaseChangeFst (𝟙 X) V ≫ Φ V) (eh ((bcE (𝟙 X)).obj V)) (etaleBaseChangeFst_frobenius_comm Fr Φ hS V))
    ((etaleBaseChange_isPullback Fr V).lift_snd _ _ _)

lemma etaleRelativeFrobenius_fst (V : X.Etale) : (etaleRelativeFrobenius Fr Φ hS V).left ≫ etaleBaseChangeFst Fr V = etaleBaseChangeFst (𝟙 X) V ≫ Φ V :=
  (etaleBaseChange_isPullback Fr V).lift_fst _ _ _

def relativeFrobeniusNatTrans : bcE (𝟙 X) ⟶ bcE Fr where
  app V := etaleRelativeFrobenius Fr Φ hS V
  naturality {V W} a := by
    apply e_ext; apply etaleBaseChange_hom_ext
    · simp only [e_comp_left, Category.assoc, etaleRelativeFrobenius_fst, etaleBaseChange_map_fst, etaleBaseChange_map_fst_assoc]
      rw [reassoc_of% (etaleRelativeFrobenius_fst Fr Φ hS V), hN a]
    · simp only [e_comp_left, Category.assoc, e_w]

def relPush : push Λ Fr ⟶ push Λ (𝟙 X) where
  app F := ⟨{ app := fun V => F.obj.map ((relativeFrobeniusNatTrans Fr Φ hN hS).app V.unop).op
              naturality := fun _ _ a =>
                map_two F.obj ((relativeFrobeniusNatTrans Fr Φ hN hS).naturality a.unop).symm }⟩
  naturality _ _ φ := Sheaf.hom_ext (NatTrans.ext (funext fun _ => (φ.hom.naturality _).symm))

def pullbackIdToPullbackFrobenius : pb Λ (𝟙 X) ⟶ pb Λ Fr :=
  (conjugateEquiv (etalePullbackPushAdj Λ Fr) (etalePullbackPushAdj Λ (𝟙 X))).symm (relPush (Λ := Λ) Fr Φ hN hS)

theorem pullbackIdToPullbackFrobenius_cst (N : ModuleCat.{0} Λ) :
    (pullbackIdToPullbackFrobenius (Λ := Λ) Fr Φ hN hS).app ((cst Λ X).obj N) ≫ (constantSheafPullbackIso Λ Fr).hom.app N =
      (constantSheafPullbackIso Λ (𝟙 X)).hom.app N := by
  have key : Functor.whiskerLeft (cst Λ X) (pullbackIdToPullbackFrobenius (Λ := Λ) Fr Φ hN hS) ≫ (constantSheafPullbackIso Λ Fr).hom =
      (constantSheafPullbackIso Λ (𝟙 X)).hom := by
    apply (conjugateEquiv (cstAdj Λ X) ((cstAdj Λ X).comp (etalePullbackPushAdj Λ (𝟙 X)))).injective
    rw [← conjugateEquiv_comp _ ((cstAdj Λ X).comp (etalePullbackPushAdj Λ Fr)), conjugateEquiv_whiskerLeft,
      conj_constantSheafPullbackIso, conj_constantSheafPullbackIso, pullbackIdToPullbackFrobenius, Equiv.apply_symm_apply]
    refine NatTrans.ext (funext fun F => ?_)
    simp [pushΓ_inv_app, Γ'_map]
    exact (F.obj.map_comp _ _).symm.trans
      (congrArg (fun a => F.obj.map (Quiver.Hom.op a)) ((topTerm X).hom_ext _ _))
  exact congr_app key N
end site

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace DerivedArrowOver
variable {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {J : D Λ W} {K K' : D Λ X} {L L' : D Λ Y} {M : D Λ Z}
theorem u_hom (f : X ⟶ Y) : (u (Λ := Λ) f).hom = ShiftedHom.mk₀ 0 rfl (uIso Λ f).hom := rfl
theorem act_comp_u (φ : DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) (h : m + n = k) :
    (φ.act c k).comp (u f) f k = φ.comp c f k := by
  rw [act_eq φ c h]
  refine (ofD_comp_hom _ (u f) (add_zero k)).trans ?_
  rw [u_hom, ShiftedHom.mk₀_comp, Iso.hom_inv_id_assoc]
  rfl
theorem act_inj (ef : W ⟶ Z) {b : ℤ} {x y : EtaleHypercohomology J b} (h : x.comp (u ef) ef b = y.comp (u ef) ef b) : x = y :=
  ((cst_isCartesianOfDegree (f := ef) _).bij (𝟙 W) ef (by simp) b b (add_zero b) J).1 h
theorem act_act (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) {ef} {a b d : ℤ} (h : e ≫ f = ef)
    (k₁ : m + n = a) (k₂ : k + a = b) (k₃ : k + m = d) :
    α.act (φ.act c a) b = (α.comp φ ef d).act c b := by
  apply act_inj ef
  have hu : u (Λ := Λ) ef = (u e).comp (u f) ef 0 := (cst_comp _ h).symm
  rw [act_comp_u _ _ (by omega), hu,
    ← comp_assoc (ef := e) (fg := ef) (efg := ef) (α.act (φ.act c a) b) (u e) (u f) (by simp) h h
      (add_zero b) (add_zero 0) (add_zero b),
    act_comp_u _ _ k₂, comp_assoc (ef := e) (fg := f) (efg := ef) α (φ.act c a) (u f) (by simp) (by simp) h k₂
      (add_zero a) (add_zero b),
    act_comp_u _ _ k₁, comp_assoc (ef := ef) (fg := f) (efg := ef) α φ c h (by simp) (by simp) k₃ k₁ (by omega)]
theorem act_id_map (φ : DerivedArrowOver (𝟙 X) m K K') (c : EtaleHypercohomology K' n) (h : m + n = k) : φ.act c k = φ.comp c (𝟙 X) k := by
  have := act_comp_u φ c h
  rw [u, cst_id, comp_id] at this
  exact this
theorem ofD_add' {K L : D Λ X} (a b : ShiftedHom L K n) : ofD (a + b) = ofD a + ofD b :=
  (ofDEquiv K L n).map_add a b
theorem ofD_smul' {K L : D Λ X} (r : Λ) (a : ShiftedHom L K n) : ofD (r • a) = r • ofD a :=
  (ofDEquiv K L n).map_smul r a
theorem add_act (φ φ' : DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) (h : m + n = k) : (φ + φ').act c k = φ.act c k + φ'.act c k := by
  rw [act_eq _ _ h, act_eq _ _ h, act_eq _ _ h, add_comp, ← ofD_add']
  congr 1
  exact Preadditive.comp_add _ _ _ _ _ _
theorem smul_act (r : Λ) (φ : DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) (h : m + n = k) : (r • φ).act c k = r • φ.act c k := by
  rw [act_eq _ _ h, act_eq _ _ h, smul_comp, ← ofD_smul']
  congr 1
  exact Linear.comp_smul _ _ _ _ _ _
theorem act_add (φ : DerivedArrowOver f m K L) (c c' : EtaleHypercohomology L n) (h : m + n = k) : φ.act (c + c') k = φ.act c k + φ.act c' k := by
  rw [act_eq _ _ h, act_eq _ _ h, act_eq _ _ h, comp_add, ← ofD_add']
  congr 1
  exact Preadditive.comp_add _ _ _ _ _ _
theorem act_smul (r : Λ) (φ : DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) (h : m + n = k) : φ.act (r • c) k = r • φ.act c k := by
  rw [act_eq _ _ h, act_eq _ _ h, comp_smul, ← ofD_smul']
  congr 1
  exact Linear.comp_smul _ _ _ _ _ _
def actLinearMap (φ : DerivedArrowOver f m K L) (n k : ℤ) (h : m + n = k := by omega) : EtaleHypercohomology L n →ₗ[Λ] EtaleHypercohomology K k where
  toFun c := φ.act c k
  map_add' c c' := act_add φ c c' h
  map_smul' r c := act_smul r φ c h
end DerivedArrowOver
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
class Tor (Λ : Type) [CommRing Λ] (n : outParam ℕ) : Prop where
  ne : n ≠ 0
  tor : (n : Λ) = 0
class Coef (Λ : Type) [CommRing Λ] (l k : outParam ℕ) : Prop where
  pr : l.Prime
  pos : 0 < k
  iso : Nonempty (Λ ≃+* ZMod (l ^ k))
instance {l k : ℕ} [h : Coef Λ l k] : Tor Λ (l ^ k) :=
  ⟨pow_ne_zero _ h.pr.ne_zero, by obtain ⟨e⟩ := h.iso; exact e.injective (by rw [map_natCast, map_zero, ZMod.natCast_self])⟩
def Inv (n : ℕ) (X : SmallScheme₂) : Prop := IsUnit (n : Γ(X, ⊤))
attribute [local instance] MvPolynomial.gradedAlgebra in
def IsProj {R : Type} [CommRing R] {X : SmallScheme₂} (f : X ⟶ Sp R) : Prop :=
  ∃ (M : ℕ) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)),
    IsFinite i ∧ i ≫ ProjSpace.π R M = f
def IsTr {c : X ⟶ Y} {P : D Λ Y} (φ : DerivedArrowOver c 0 (done Λ X) P) (τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P) : Prop :=
  ∀ ⦃T X' : SmallScheme₂⦄ ⦃g : T ⟶ Y⦄ ⦃g' : X' ⟶ X⦄ ⦃c' : X' ⟶ T⦄ ⦃P' : D Λ T⦄ (φ' : DerivedArrowOver c' 0 (done Λ X') P') (χ : DerivedArrowOver g 0 P' P),
    IsBC φ' φ (DerivedArrowOver.u g') χ → ∀ (ι : Type) [Fintype ι] (a : ι → (T ⟶ X')), (∀ j, a j ≫ c' = 𝟙 T) →
    (∀ x, ∃! j, x ∈ Set.range (a j)) → ∀ τ' : DerivedArrowOver (𝟙 T) 0 (done Λ T) P', τ'.comp χ g 0 = (DerivedArrowOver.u g).comp τ g 0 →
    ∀ (n : ℤ) (w : EtaleHypercohomology P' n), τ'.act w n = ∑ j, (DerivedArrowOver.u (a j)).act (φ'.act w n) n
def Perfect {e : ℤ} (t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ) : Prop :=
  ∀ (B : D Λ X) (a b : ℤ) [B.IsGE a] [B.IsLE b] (i j : ℤ) (h : j + i = e),
    Function.Bijective fun v : DerivedArrowOver (𝟙 X) j (done Λ X) B => (t ∘ₗ v.actLinearMap i e h : Module.Dual Λ (EtaleHypercohomology B i))
structure Good (Λ : Type) [CommRing Λ] (d : ℕ) {S : SmallScheme₂} (f : X ⟶ S) : Prop where
  sm : SmoothOfRelativeDimension d f
  pr : IsProper f
  pbc : UniversalPushforwardBaseChange Λ f
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace DerivedArrowOver
variable {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {J : D Λ W} {K K' : D Λ X} {L L' : D Λ Y} {M : D Λ Z}
theorem Acyc.comp {α : DerivedArrowOver e k J K} {φ : DerivedArrowOver f m K L} (h₁ : α.Acyc) (h₂ : φ.Acyc) {ef d} (h hk) :
    (α.comp φ ef d h hk).Acyc := by
  intro n' b hb
  have e' : (fun c : EtaleHypercohomology L n' => (α.comp φ ef d h hk).act c b) =
      (fun c' : EtaleHypercohomology K (m + n') => α.act c' b) ∘ fun c => φ.act c (m + n') := by
    funext c; exact (act_act α φ c h rfl (by omega) hk).symm
  rw [e']
  exact (h₁ (m + n') b (by omega)).comp (h₂ n' (m + n') rfl)
theorem Acyc.of_comp_left {α : DerivedArrowOver e k J K} {φ : DerivedArrowOver f m K L} {ef d} (h hk) (h₁ : (α.comp φ ef d h hk).Acyc)
    (h₂ : α.Acyc) : φ.Acyc := by
  intro n' a ha
  have e' : (fun c : EtaleHypercohomology L n' => (α.comp φ ef d h hk).act c (k + a)) =
      (fun c' : EtaleHypercohomology K a => α.act c' (k + a)) ∘ fun c => φ.act c a := by
    funext c; exact (act_act α φ c h ha rfl hk).symm
  have := h₁ n' (k + a) (by omega)
  rw [e'] at this
  exact (Function.Bijective.of_comp_iff' (h₂ a (k + a) rfl) _).1 this
theorem Acyc.of_comp_right {α : DerivedArrowOver e k J K} {φ : DerivedArrowOver f m K L} {ef d} (h hk) (h₁ : (α.comp φ ef d h hk).Acyc)
    (h₂ : φ.Acyc) : α.Acyc := by
  intro a b hb
  have e' : (fun c : EtaleHypercohomology L (a - m) => (α.comp φ ef d h hk).act c b) =
      (fun c' : EtaleHypercohomology K a => α.act c' b) ∘ fun c => φ.act c a := by
    funext c; exact (act_act α φ c h (by omega) hb hk).symm
  have := h₁ (a - m) b (by omega)
  rw [e'] at this
  exact (Function.Bijective.of_comp_iff _ (h₂ (a - m) a (by omega))).1 this
end DerivedArrowOver
theorem AcycMap.acyc {f : X ⟶ Y} (h : AcycMap Λ f) {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree)
    (hL : Bdd L) : φ.Acyc := by
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree f L).bij (𝟙 X) f (by simp) 0 0 (add_zero 0) K).2 φ
  dsimp only at hβ
  have hc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (by simp) (add_zero 0) (hβ ▸ hφ) (DerivedArrowOver.cart_isCartesianOfDegree f L)
  have hb : β.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree β).2 hc).acyc
  have := DerivedArrowOver.Acyc.comp (ef := f) (d := 0) hb (h L hL) (by simp) (add_zero 0)
  rwa [hβ] at this
theorem PullbackHypercohomologyAlong.res_res {K : D Λ X} {T T' T'' : SmallScheme₂} {a : T ⟶ X} {n : ℤ} (c : PullbackHypercohomologyAlong K a n) (b : T' ⟶ T) (a' : T' ⟶ X)
    (b' : T'' ⟶ T') (a'' : T'' ⟶ X) (h h') :
    (c.res b a' h).res b' a'' h' = c.res (b' ≫ b) a'' (by rw [Category.assoc, h, h']) := by
  have ht : (DerivedArrowOver.tr K b' a' a'' h').comp (DerivedArrowOver.tr K b a a' h) (b' ≫ b) 0 =
      DerivedArrowOver.tr K (b' ≫ b) a a'' (by rw [Category.assoc, h, h']) := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree a K).bij (b' ≫ b) a'' (by rw [Category.assoc, h, h']) 0 0 (add_zero 0) _).1
    dsimp only
    rw [DerivedArrowOver.comp_assoc (ef := b' ≫ b) (fg := a') (efg := a'') _ _ _ rfl h (by rw [Category.assoc, h, h']) (add_zero 0) (add_zero 0) (add_zero 0),
      DerivedArrowOver.tr_comp_cart_eq_cart, DerivedArrowOver.tr_comp_cart_eq_cart, DerivedArrowOver.tr_comp_cart_eq_cart]
  unfold PullbackHypercohomologyAlong.res
  rw [DerivedArrowOver.act_act _ _ _ rfl (zero_add n) (zero_add n) (add_zero 0), ht]
theorem PullbackHypercohomologyAlong.res_id {K : D Λ X} {T : SmallScheme₂} {a : T ⟶ X} {n : ℤ} (c : PullbackHypercohomologyAlong K a n) : c.res (𝟙 T) a = c := by
  have ht : DerivedArrowOver.tr K (𝟙 T) a a = DerivedArrowOver.id _ := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree a K).bij (𝟙 T) a (by simp) 0 0 (add_zero 0) _).1
    dsimp only
    rw [DerivedArrowOver.tr_comp_cart_eq_cart, DerivedArrowOver.id_comp]
  unfold PullbackHypercohomologyAlong.res
  rw [ht, DerivedArrowOver.act_id_map _ _ (zero_add n), DerivedArrowOver.id_comp]
theorem exists_isBC {X' S' S : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S} (sq : IsPullback g' p' p g)
    {n : ℤ} {K : D Λ X} {L : D Λ S} {K' : D Λ X'} {L' : D Λ S'} (φ : DerivedArrowOver p n K L) (ψ : DerivedArrowOver g' 0 K' K)
    (χ : DerivedArrowOver g 0 L' L) (h₁ : ψ.IsCartesianOfDegree) (h₂ : χ.IsCartesianOfDegree) : ∃ φ' : DerivedArrowOver p' n K' L', IsBC φ' φ ψ χ := by
  obtain ⟨φ', hφ'⟩ := (h₂.bij p' (g' ≫ p) sq.w.symm n n (add_zero n) K').2 (ψ.comp φ (g' ≫ p) n)
  exact ⟨φ', ⟨sq, h₁, h₂, hφ'⟩⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
open DerivedArrowOver

theorem IsBC.trans4i {X'' S'' X' S' S : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {p'' : X'' ⟶ S''} {g' : X' ⟶ X}
    {g : S' ⟶ S} {h' : X'' ⟶ X'} {h : S'' ⟶ S'} {n : ℤ} {K : D Λ X} {L : D Λ S} {K' : D Λ X'} {L' : D Λ S'}
    {K'' : D Λ X''} {L'' : D Λ S''} {φ'' : DerivedArrowOver p'' n K'' L''} {φ' : DerivedArrowOver p' n K' L'} {φ : DerivedArrowOver p n K L}
    {ψ' : DerivedArrowOver h' 0 K'' K'} {χ' : DerivedArrowOver h 0 L'' L'} {ψ : DerivedArrowOver g' 0 K' K} {χ : DerivedArrowOver g 0 L' L}
    (H2 : IsBC φ'' φ' ψ' χ') (H1 : IsBC φ' φ ψ χ) :
    IsBC φ'' φ (ψ'.comp ψ (h' ≫ g') 0) (χ'.comp χ (h ≫ g) 0) where
  sq := H2.sq.paste_horiz H1.sq
  c₁ := H2.c₁.comp H1.c₁ rfl (by omega)
  c₂ := H2.c₂.comp H1.c₂ rfl (by omega)
  w := by
    have e1 := H2.sq.w; have e2 := H1.sq.w
    rw [← DerivedArrowOver.comp_assoc φ'' χ' χ (ef := h' ≫ p') (a := n) (b := 0) (c := n) e1.symm rfl (by (try simp only [Category.assoc]) <;> first | rfl | exact congrArg (_ ≫ ·) e2 | exact congrArg (_ ≫ ·) e2.symm | exact congrArg (_ ≫ ·) e1 | exact congrArg (_ ≫ ·) e1.symm)
      (by omega) (by omega) (by omega)]
    rw [H2.w]
    rw [DerivedArrowOver.comp_assoc ψ' φ' χ (fg := g' ≫ p) (a := n) (b := n) (c := n) rfl e2.symm (by (try simp only [Category.assoc]) <;> first | rfl | exact congrArg (_ ≫ ·) e2 | exact congrArg (_ ≫ ·) e2.symm | exact congrArg (_ ≫ ·) e1 | exact congrArg (_ ≫ ·) e1.symm) (by omega) (by omega) (by omega)]
    rw [H1.w]
    rw [← DerivedArrowOver.comp_assoc ψ' ψ φ (a := 0) (b := n) (c := n) rfl rfl (by (try simp only [Category.assoc]) <;> first | rfl | exact congrArg (_ ≫ ·) e2 | exact congrArg (_ ≫ ·) e2.symm | exact congrArg (_ ≫ ·) e1 | exact congrArg (_ ≫ ·) e1.symm) (by omega) (by omega) (by omega)]

theorem IsBC.isCartesian_of_isBaseChange {X' S' S : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S} {n : ℤ}
    {K : D Λ X} {L : D Λ S} {K' : D Λ X'} {L' : D Λ S'} {φ' : DerivedArrowOver p' n K' L'} {φ : DerivedArrowOver p n K L}
    {ψ : DerivedArrowOver g' 0 K' K} {χ : DerivedArrowOver g 0 L' L} (H : IsBC φ' φ ψ χ) (hφ : φ.IsCartesianOfDegree) : φ'.IsCartesianOfDegree := by
  have : (φ'.comp χ (g' ≫ p) n H.sq.w.symm).IsCartesianOfDegree := by rw [H.w]; exact H.c₁.comp hφ rfl (by omega)
  exact IsCartesianOfDegree.of_comp (fg := g' ≫ p) (k := n) H.sq.w.symm (by omega) this H.c₂

theorem IsBC.descend4i {X'' S'' X' S' S : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {p'' : X'' ⟶ S''} {g' : X' ⟶ X}
    {g : S' ⟶ S} {k' : X'' ⟶ X'} {k : S'' ⟶ S'} {n : ℤ} {K : D Λ X} {L : D Λ S} {K' : D Λ X'} {L' : D Λ S'}
    {K'' : D Λ X''} {L'' : D Λ S''} {φ'' : DerivedArrowOver p'' n K'' L''} {φ' : DerivedArrowOver p' n K' L'} {φ : DerivedArrowOver p n K L}
    {ψ : DerivedArrowOver g' 0 K' K} {χ : DerivedArrowOver g 0 L' L} {Ψ : DerivedArrowOver (k' ≫ g') 0 K'' K} {Χ : DerivedArrowOver (k ≫ g) 0 L'' L}
    (H1 : IsBC φ' φ ψ χ) (sq : IsPullback k' p'' p' k) (H : IsBC φ'' φ Ψ Χ) :
    ∃ (ψ2 : DerivedArrowOver k' 0 K'' K') (χ2 : DerivedArrowOver k 0 L'' L'), IsBC φ'' φ' ψ2 χ2 := by
  obtain ⟨χ2, hχ2⟩ := (H1.c₂.bij k (k ≫ g) rfl 0 0 rfl L'').2 Χ
  obtain ⟨ψ2, hψ2⟩ := (H1.c₁.bij k' (k' ≫ g') rfl 0 0 rfl K'').2 Ψ
  simp only at hχ2 hψ2
  have e1 := sq.w; have e2 := H1.sq.w; have e3 := H.sq.w
  refine ⟨ψ2, χ2, sq, IsCartesianOfDegree.of_comp (fg := k' ≫ g') (k := 0) rfl (by omega) (hψ2 ▸ H.c₁) H1.c₁,
    IsCartesianOfDegree.of_comp (fg := k ≫ g) (k := 0) rfl (by omega) (hχ2 ▸ H.c₂) H1.c₂, ?_⟩
  apply (H1.c₂.bij (k' ≫ p') ((k' ≫ p') ≫ g) rfl n n (by omega) K'').1
  simp only
  rw [DerivedArrowOver.comp_assoc φ'' χ2 χ (fg := k ≫ g) (a := n) (b := 0) (c := n) e1.symm rfl (by (try simp only [Category.assoc]) <;> first | rfl | exact congrArg (_ ≫ ·) e2 | exact congrArg (_ ≫ ·) e2.symm | exact congrArg (_ ≫ ·) e1 | exact congrArg (_ ≫ ·) e1.symm) (by omega) (by omega) (by omega), hχ2]
  have := H.w
  rw [DerivedArrowOver.comp_assoc ψ2 φ' χ (fg := g' ≫ p) (a := n) (b := n) (c := n) rfl e2.symm
    (by (try simp only [Category.assoc]) <;> first | rfl | exact congrArg (_ ≫ ·) e2 | exact congrArg (_ ≫ ·) e2.symm | exact congrArg (_ ≫ ·) e1 | exact congrArg (_ ≫ ·) e1.symm) (by omega) (by omega) (by omega), H1.w,
    ← DerivedArrowOver.comp_assoc ψ2 ψ φ (a := 0) (b := n) (c := n) rfl rfl (by (try simp only [Category.assoc]) <;> first | rfl | exact congrArg (_ ≫ ·) e2 | exact congrArg (_ ≫ ·) e2.symm | exact congrArg (_ ≫ ·) e1 | exact congrArg (_ ≫ ·) e1.symm) (by omega) (by omega) (by omega), hψ2]
  have key : ∀ (E : X'' ⟶ S) (hE : (k' ≫ g') ≫ p = E) h1 h2,
      φ''.comp Χ E n h1 (by omega) = Ψ.comp φ E n h2 (by omega) := by
    rintro E rfl h1 h2; exact this
  exact key _ (by rw [Category.assoc, Category.assoc]; exact congrArg (k' ≫ ·) e2) _ _

theorem exists_isBC_cart {X' S' S : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S}
    (sq : IsPullback g' p' p g) {n : ℤ} {K : D Λ X} {L : D Λ S} (φ : DerivedArrowOver p n K L) :
    ∃ φ' : DerivedArrowOver p' n ((derivedEtalePullback Λ g').obj K) ((derivedEtalePullback Λ g).obj L), IsBC φ' φ (cartesianArrow g' K) (cartesianArrow g L) :=
  exists_isBC sq φ _ _ (cart_isCartesianOfDegree _ _) (cart_isCartesianOfDegree _ _)

theorem acyc_iff_of_square {X₁ X₂ S₁ S₂ : SmallScheme₂} {a : X₁ ⟶ X₂} {p₁ : X₁ ⟶ S₁} {p₂ : X₂ ⟶ S₂} {b : S₁ ⟶ S₂}
    {K₁ : D Λ X₁} {K₂ : D Λ X₂} {L₁ : D Λ S₁} {L₂ : D Λ S₂} {n : ℤ}
    {α : DerivedArrowOver a 0 K₁ K₂} {φ₂ : DerivedArrowOver p₂ n K₂ L₂} {φ₁ : DerivedArrowOver p₁ n K₁ L₁} {β : DerivedArrowOver b 0 L₁ L₂} {e : X₁ ⟶ S₂}
    (h₁ : a ≫ p₂ = e) (h₂ : p₁ ≫ b = e) (w : α.comp φ₂ e n h₁ = φ₁.comp β e n h₂)
    (hα : α.Acyc) (hβ : β.Acyc) : φ₁.Acyc ↔ φ₂.Acyc := by
  constructor
  · intro h
    have : (α.comp φ₂ e n h₁).Acyc := w ▸ h.comp hβ h₂ (by omega)
    exact Acyc.of_comp_left h₁ (by omega) this hα
  · intro h
    have : (φ₁.comp β e n h₂).Acyc := w ▸ hα.comp h h₁ (by omega)
    exact Acyc.of_comp_right h₂ (by omega) this hβ

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

lemma mk₀_inj' {C : Type*} [Category* C] [HasShift C ℤ] {P K : C} {f g : P ⟶ K}
    (h : ShiftedHom.mk₀ (0 : ℤ) rfl f = ShiftedHom.mk₀ (0 : ℤ) rfl g) : f = g :=
  (cancel_mono _).1 h

lemma derivedPullbackIdIso_hom_app_single (F : Sh Λ X) : (derivedPullbackIdIso Λ X).hom.app ((singleTerm₂ Λ X).obj F) =
    ((pb Λ (𝟙 X)).mapDerivedCategorySingleFunctor 0).hom.app F ≫
      (singleTerm₂ Λ X).map ((etalePullbackIdIso Λ X).hom.app F) := by
  have := congrArg DerivedArrowOver.hom (DerivedArrowOver.ofD_degreeZero_single_map (𝟙 F))
  simp only [DerivedArrowOver.ofD₀, DerivedArrowOver.ofD, DerivedArrowOver.ofSh, DerivedArrowOver.hom, DerivedArrowOver.mk, ShiftedHom.mk₀_comp_mk₀] at this
  have t := mk₀_inj' this
  rw [(singleTerm₂ Λ X).map_id] at t
  exact (Category.comp_id _).symm.trans
    (t.trans (congrArg (fun x => _ ≫ (singleTerm₂ Λ X).map x) (Category.comp_id _)))

lemma relativeFrobenius_single_constantSheaf (Fr : X ⟶ X) (β : pb Λ (𝟙 X) ⟶ pb Λ Fr)
    (hβ : ∀ N, β.app ((cst Λ X).obj N) ≫ (constantSheafPullbackIso Λ Fr).hom.app N = (constantSheafPullbackIso Λ (𝟙 X)).hom.app N)
    (N : ModuleCat.{0} Λ) :
    (dNat β).app ((singleTerm₂ Λ X).obj ((cst Λ X).obj N)) ≫
        (((pb Λ Fr).mapDerivedCategorySingleFunctor 0).hom.app ((cst Λ X).obj N) ≫
          (singleTerm₂ Λ X).map ((constantSheafPullbackIso Λ Fr).hom.app N)) =
      (derivedPullbackIdIso Λ X).hom.app ((singleTerm₂ Λ X).obj ((cst Λ X).obj N)) := by
  have h3 : (constantSheafPullbackIso Λ (𝟙 X)).hom.app N = (etalePullbackIdIso Λ X).hom.app ((cst Λ X).obj N) := by
    simpa using congr_app (constantSheafPullbackIso_id Λ X) N
  rw [← Category.assoc, dNat_single, Category.assoc, ← Functor.map_comp, hβ, derivedPullbackIdIso_hom_app_single, h3]

theorem act_of_nat (Fr : X ⟶ X) (β : pb Λ (𝟙 X) ⟶ pb Λ Fr)
    (hβ : ∀ N, β.app ((cst Λ X).obj N) ≫ (constantSheafPullbackIso Λ Fr).hom.app N = (constantSheafPullbackIso Λ (𝟙 X)).hom.app N)
    (M : ModuleCat.{0} Λ) (n : ℤ) (c : EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) n) :
    (DerivedArrowOver.cst Fr M).act c n = c := by
  have hb := (DerivedArrowOver.cst_isCartesianOfDegree (f := Fr) (ModuleCat.of Λ Λ)).bij (𝟙 X) Fr (Category.id_comp _) n n
    (add_zero n) ((singleTerm₂ Λ X).obj ((cst Λ X).obj M))
  apply hb.1
  show ((DerivedArrowOver.cst Fr M).act c n).comp (DerivedArrowOver.u Fr) Fr n _ _ = c.comp (DerivedArrowOver.u Fr) Fr n _ _
  rw [DerivedArrowOver.act_comp_u (DerivedArrowOver.cst Fr M) c (zero_add n)]
  obtain ⟨c₀, rfl⟩ : ∃ c₀, DerivedArrowOver.ofD c₀ = c :=
    ⟨(ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).inv.app _)).comp c.hom (add_zero n), by
      show (ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).hom.app _)).comp
        ((ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).inv.app _)).comp c.hom (add_zero n)) (add_zero n) = c
      rw [ShiftedHom.mk₀_comp, ShiftedHom.mk₀_comp, Iso.hom_inv_id_app_assoc]
      rfl⟩
  have H : (c₀.map (derivedEtalePullback Λ (𝟙 X))).comp
        (ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).hom.app ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)))) (zero_add n) =
      (ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).hom.app (done Λ X))).comp c₀ (add_zero n) := by
    have := DerivedArrowOver.comp_ofD_hom (DerivedArrowOver.id ((singleTerm₂ Λ X).obj ((cst Λ X).obj M))) c₀ (zero_add n)
    rw [DerivedArrowOver.id_comp] at this
    have hid : (DerivedArrowOver.id ((singleTerm₂ Λ X).obj ((cst Λ X).obj M))).hom =
        ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).hom.app ((singleTerm₂ Λ X).obj ((cst Λ X).obj M))) := by
      show (ShiftedHom.mk₀ 0 rfl _).comp (ShiftedHom.mk₀ 0 rfl (𝟙 _)) (add_zero 0) = _
      rw [ShiftedHom.mk₀_comp_mk₀]
      exact congrArg _ (Category.comp_id _)
    rw [hid] at this
    exact this.symm
  have e : ((DerivedArrowOver.cst Fr M).comp (DerivedArrowOver.ofD c₀) Fr n).hom = ((DerivedArrowOver.ofD c₀).comp (DerivedArrowOver.u Fr) Fr n).hom := by
    rw [DerivedArrowOver.comp_ofD_hom _ c₀ (zero_add n), DerivedArrowOver.ofD_comp_hom c₀ _ (add_zero n)]
    have i1 : IsIso (((pb Λ Fr).mapDerivedCategorySingleFunctor 0).hom.app (one Λ X) ≫
        (singleTerm₂ Λ X).map ((constantSheafPullbackIso Λ Fr).hom.app (ModuleCat.of Λ Λ))) := inferInstance
    have i2 : IsIso ((derivedPullbackIdIso Λ X).hom.app (done Λ X)) := inferInstance
    exact shift_swap (dNat β) c₀ ((derivedPullbackIdIso Λ X).hom.app ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)))
      ((derivedPullbackIdIso Λ X).hom.app (done Λ X))
      (((pb Λ Fr).mapDerivedCategorySingleFunctor 0).hom.app ((cst Λ X).obj M) ≫
        (singleTerm₂ Λ X).map ((constantSheafPullbackIso Λ Fr).hom.app M))
      (((pb Λ Fr).mapDerivedCategorySingleFunctor 0).hom.app (one Λ X) ≫
        (singleTerm₂ Λ X).map ((constantSheafPullbackIso Λ Fr).hom.app (ModuleCat.of Λ Λ)))
      H (relativeFrobenius_single_constantSheaf Fr β hβ M) (relativeFrobenius_single_constantSheaf Fr β hβ _)
  exact e

theorem frob_act (p : ℕ) [Fact p.Prime] (Fr : X ⟶ X) (h₁ : ∀ x, Fr x = x) (hp : (p : Γ(X, ⊤)) = 0)
    (r : ℕ) (h₂ : ∀ (U : X.Opens) (e : U ≤ Fr ⁻¹ᵁ U) (a : Γ(X, U)), Fr.appLE U U e a = a ^ p ^ r)
    (M : ModuleCat.{0} Λ) (n : ℤ) (c : EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) n) : (DerivedArrowOver.cst Fr M).act c n = c := by
  have hq : p.Prime := Fact.out
  have hV : ∀ V : X.Etale, (p : Γ(V.left, ⊤)) = 0 := fun V => by
    simpa using congrArg (eh V).appTop.hom hp
  have hN : ∀ {V W : X.Etale} (a : V ⟶ W), frob V.left p r hq (hV V) ≫ a.left =
      a.left ≫ frob W.left p r hq (hV W) := fun {V W} a =>
    frob_sq _ _ _ (p ^ r) (frob_pt _ p r hq _) (frob_pt _ p r hq _) (frob_appLE _ p r hq _) (frob_appLE _ p r hq _)
  have hS : ∀ V : X.Etale, frob V.left p r hq (hV V) ≫ eh V = eh V ≫ Fr := fun V =>
    frob_sq _ _ _ (p ^ r) (frob_pt _ p r hq _) h₁ (frob_appLE _ p r hq _) h₂
  exact act_of_nat Fr (pullbackIdToPullbackFrobenius Fr _ hN hS) (pullbackIdToPullbackFrobenius_cst Fr _ hN hS) M n c
end EtaleCohomologyTheory
end
end
