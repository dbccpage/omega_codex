import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.TraceMap
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.SkyscraperProducts
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {X Y : SmallScheme₂}
  {N : ModuleCat.{0} Λ} {M : ModuleCat.{0} Λ'}
set_option backward.isDefEq.respectTransparency false in
lemma restrictScalarsIdentification_sh_pullback (r : RestrictScalarsIdentification σ N M) (f : X ⟶ Y) :
    (pb Λ f).map (r.sh Y).hom ≫ (constantSheafPullbackIso Λ f).hom.app N =
      (pullbackRestrictScalarsIso σ f).hom.app ((cst Λ' Y).obj M) ≫ (restrictScalarsSheaf σ X).map ((constantSheafPullbackIso Λ' f).hom.app M) ≫ (r.sh X).hom := by
  have n := (constantSheafPullbackIso Λ f).hom.naturality r.iso.hom
  have e := pullbackRestrictScalarsIso_cst σ f M
  dsimp [RestrictScalarsIdentification.sh] at n ⊢
  rw [Functor.map_comp, Category.assoc, n, reassoc_of% e]
set_option backward.isDefEq.respectTransparency false in
lemma restrictScalars_sh_pbComp_counit (r : RestrictScalarsIdentification σ N M) {P : SmallScheme₂} (c : X ⟶ Y) (a : P ⟶ X) (y : P ⟶ Y) (h : a ≫ c = y) :
    (pb Λ y).map ((push Λ c).map (r.sh X).inv ≫ (pushRestrictScalarsIso σ c).inv.app ((cst Λ' X).obj M)) ≫
      (pullbackRestrictScalarsIso σ y).hom.app ((push Λ' c).obj ((cst Λ' X).obj M)) ≫
      (restrictScalarsSheaf σ P).map ((pbComp Λ' a c y h).inv.app _ ≫
        (pb Λ' a).map ((etalePullbackPushAdj Λ' c).counit.app _) ≫ (constantSheafPullbackIso Λ' a).hom.app M) ≫ (r.sh P).hom =
    (pbComp Λ a c y h).inv.app _ ≫ (pb Λ a).map ((etalePullbackPushAdj Λ c).counit.app _) ≫ (constantSheafPullbackIso Λ a).hom.app N := by
  have e1 : (pullbackRestrictScalarsIso σ y).hom.app ((push Λ' c).obj ((cst Λ' X).obj M)) ≫
      (restrictScalarsSheaf σ P).map ((pbComp Λ' a c y h).inv.app _) = (pbComp Λ a c y h).inv.app _ ≫
      (pb Λ a).map ((pullbackRestrictScalarsIso σ c).hom.app _) ≫ (pullbackRestrictScalarsIso σ a).hom.app _ := by
    rw [← cancel_epi ((pbComp Λ a c y h).hom.app _), reassoc_of% (pullbackRestrictScalarsIso_pbComp σ a c y h),
      ← Functor.map_comp, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
    simp
  have e2 := (pullbackRestrictScalarsIso σ a).hom.naturality ((etalePullbackPushAdj Λ' c).counit.app ((cst Λ' X).obj M))
  have e3 := pullbackRestrictScalarsIso_counit σ c ((cst Λ' X).obj M)
  have e4 := restrictScalarsIdentification_sh_pullback r a
  have e5 := (pbComp Λ a c y h).inv.naturality
    ((push Λ c).map (r.sh X).inv ≫ (pushRestrictScalarsIso σ c).inv.app ((cst Λ' X).obj M))
  dsimp at e1 e2 e3 e5 ⊢
  rw [Functor.map_comp (restrictScalarsSheaf σ P), Functor.map_comp (restrictScalarsSheaf σ P), Category.assoc, Category.assoc,
    reassoc_of% e1, ← reassoc_of% e2, ← e4, reassoc_of% e5]
  congr 1
  simp only [← (pb Λ a).map_comp_assoc]
  congr 2
  rw [← reassoc_of% e3, ← (pb Λ c).map_comp_assoc, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  rw [(etalePullbackPushAdj Λ c).counit_naturality_assoc, Iso.inv_hom_id]
  exact Category.comp_id _
def restrictedTrace₂ (r : RestrictScalarsIdentification σ N M) (c : X ⟶ Y) (τ : (push Λ' c).obj ((cst Λ' X).obj M) ⟶ (cst Λ' Y).obj M) :
    (push Λ c).obj ((cst Λ X).obj N) ⟶ (cst Λ Y).obj N :=
  ((push Λ c).map (r.sh X).inv ≫ (pushRestrictScalarsIso σ c).inv.app ((cst Λ' X).obj M)) ≫ (restrictScalarsSheaf σ Y).map τ ≫ (r.sh Y).hom
set_option backward.isDefEq.respectTransparency false in
lemma isTrSh_restrictedTrace (r : RestrictScalarsIdentification σ N M) (c : X ⟶ Y) {τ} (h : IsTrSh c M τ) : IsTrSh c N (restrictedTrace₂ r c τ) := by
  intro y ι _ a ha hx
  have e := h y ι a ha hx
  have n := (pullbackRestrictScalarsIso σ y.x).hom.naturality τ
  dsimp at n
  rw [restrictedTrace₂, Functor.map_comp, Functor.map_comp _ ((restrictScalarsSheaf σ Y).map τ), Category.assoc, Category.assoc,
    restrictScalarsIdentification_sh_pullback, reassoc_of% n, ← (restrictScalarsSheaf σ _).map_comp_assoc, e, Functor.map_sum, Preadditive.sum_comp,
    Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => restrictScalars_sh_pbComp_counit r c (a j) y.x (ha j)
theorem RestrictScalarsIdentification.isTrSh (r : RestrictScalarsIdentification σ N M) (c : X ⟶ Y) (h : ∃ τ, IsTrSh c M τ) : ∃ τ, IsTrSh c N τ :=
  ⟨_, isTrSh_restrictedTrace r c h.choose_spec⟩
set_option backward.isDefEq.respectTransparency false in
lemma restrictScalarsUnit_comp_unitOne (c : X ⟶ Y) : restrictScalarsUnit σ Y ≫ (restrictScalarsSheaf σ Y).map (unitOne c) ≫ (pushRestrictScalarsIso σ c).hom.app (one Λ' X) =
    unitOne c ≫ (push Λ c).map (restrictScalarsUnit σ X) := by
  have e : (pb Λ c).map (restrictScalarsUnit σ Y) ≫ (pullbackRestrictScalarsIso σ c).hom.app (one Λ' Y) ≫
      (restrictScalarsSheaf σ X).map ((constantSheafPullbackIso Λ' c).hom.app _) = (constantSheafPullbackIso Λ c).hom.app _ ≫ restrictScalarsUnit σ X := by
    refine (Iso.cancel_iso_hom_right _ _ ((constRestrictScalarsIso σ X).app (ModuleCat.of Λ' Λ'))).1 ?_
    rw [Iso.app_hom, Category.assoc, Category.assoc, ← pullbackRestrictScalarsIso_cst, restrictScalarsUnit, restrictScalarsUnit,
      ← Functor.map_comp_assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app,
      Iso.inv_hom_id_app]
    erw [Category.comp_id, Category.comp_id]
    exact (constantSheafPullbackIso Λ c).hom.naturality _
  have n := (pushRestrictScalarsIso σ c).hom.naturality ((constantSheafPullbackIso Λ' c).hom.app (ModuleCat.of Λ' Λ'))
  have u := pullbackRestrictScalarsIso_unit σ c (one Λ' Y)
  dsimp at n u
  rw [unitOne, unitOne, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
    Category.assoc, n, reassoc_of% u, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← e,
    Functor.map_comp _ ((pb Λ c).map _), Adjunction.unit_naturality_assoc]
lemma ext_mapExactFunctor_trace_square {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    [Abelian A] [Abelian B] [Abelian A'] [Abelian B'] [HasExt.{0} A] [HasExt.{0} B] [HasExt.{0} A']
    [HasExt.{0} B'] [EnoughInjectives A'] (p : A ⥤ B) (p' : A' ⥤ B') (a : A' ⥤ A) (b : B' ⥤ B)
    [p.Additive] [PreservesFiniteLimits p] [PreservesFiniteColimits p]
    [p'.Additive] [PreservesFiniteLimits p'] [PreservesFiniteColimits p']
    [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
    [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b] (E : p' ⋙ b ≅ a ⋙ p)
    {O T : A} {O' T' : A'} {Q U : B} {Q' U' : B'} (u : Q ⟶ p.obj O) (u' : Q' ⟶ p'.obj O')
    (o : O ⟶ a.obj O') (q : Q ⟶ b.obj Q') (s : a.obj T' ≅ T) (t : b.obj U' ⟶ U) (τ : p'.obj T' ⟶ U')
    (h : q ≫ b.map u' ≫ E.hom.app O' = u ≫ p.map o) {i : ℕ} (x : Ext.{0} O' T' i) :
    (Ext.mk₀ q).comp (((((Ext.mk₀ u').comp (x.mapExactFunctor p') (zero_add i)).comp (Ext.mk₀ τ)
      (add_zero i)).mapExactFunctor b).comp (Ext.mk₀ t) (add_zero i)) (zero_add i) =
    ((Ext.mk₀ u).comp (((Ext.mk₀ o).comp ((x.mapExactFunctor a).comp (Ext.mk₀ s.hom) (add_zero i))
      (zero_add i)).mapExactFunctor p) (zero_add i)).comp
      (Ext.mk₀ ((p.map s.inv ≫ E.inv.app T') ≫ b.map τ ≫ t)) (add_zero i) := by
  have n := ext_map_nat E.inv x
  rw [ext_map_comp, ext_map_comp] at n
  have h' : q ≫ b.map u' = (u ≫ p.map o) ≫ E.inv.app O' := by rw [← h]; simp
  have k : p.map s.hom ≫ (p.map s.inv ≫ E.inv.app T') ≫ b.map τ ≫ t = E.inv.app T' ≫ b.map τ ≫ t := by
    simp [← p.map_comp_assoc]
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀]
  rw [h', k, ← Ext.mk₀_comp_mk₀_assoc, ← Ext.mk₀_comp_mk₀ (E.inv.app T')]
  congr 1
  exact ((Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm.trans
    (congrArg (fun z => Ext.comp z _ (add_zero i)) n)).trans (Ext.comp_assoc_of_second_deg_zero _ _ _ _)
theorem RestrictScalarsIdentification.chg_tr (r : RestrictScalarsIdentification σ N M) (c : X ⟶ Y) [IsFinite c] (h : ∃ τ, IsTrSh c M τ) (i : ℕ) (x : ConstantSheafCohomology X M i) :
    r.chg Y i (ConstantSheafCohomology.tr c M i x) = ConstantSheafCohomology.tr c N i (r.chg X i x) := by
  have e : trSh c N = restrictedTrace₂ r c (trSh c M) := by
    rw [trSh, trSh, dif_pos h, dif_pos (r.isTrSh c h)]
    exact (r.isTrSh c h).choose_spec.unique (isTrSh_restrictedTrace r c h.choose_spec)
  rw [ConstantSheafCohomology.tr, ConstantSheafCohomology.tr, dif_pos (push_exact c), dif_pos (push_exact c), e]
  exact ext_mapExactFunctor_trace_square (push Λ c) (push Λ' c) (restrictScalarsSheaf σ X) (restrictScalarsSheaf σ Y) (pushRestrictScalarsIso σ c) (unitOne c) (unitOne c)
    (restrictScalarsUnit σ X) (restrictScalarsUnit σ Y) (r.sh X) (r.sh Y).hom (trSh c M) (restrictScalarsUnit_comp_unitOne c) x
end EtaleCohomologyTheory
