import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ExtComparison
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ExtFunctoriality
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.SkyscraperProducts
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂} {M N P : ModuleCat.{0} Λ}
def he0 (X : SmallScheme₂) (M : ModuleCat.{0} Λ) : ConstantSheafCohomology X M 0 ≃ₗ[Λ] LocallyConstant X M := (extCohomologyEquiv X M 0).trans (lcEquiv X M)
theorem he0_pull (f : X ⟶ Y) (x : ConstantSheafCohomology Y M 0) (p : X) : he0 X M (ConstantSheafCohomology.pull f M 0 x) p = he0 Y M x (f p) := by
  show lcEquiv X M (extCohomologyEquiv X M 0 (ConstantSheafCohomology.pull f M 0 x)) p = lcEquiv Y M (extCohomologyEquiv Y M 0 x) (f p)
  rw [extCohomologyEquiv_pull]
  exact lcEquiv_act f M _ p
theorem he0_map (a : M ⟶ N) (x : ConstantSheafCohomology X M 0) (p : X) : he0 X N (ConstantSheafCohomology.map X a 0 x) p = a (he0 X M x p) := by
  show lcEquiv X N (extCohomologyEquiv X N 0 (ConstantSheafCohomology.map X a 0 x)) p = a (lcEquiv X M (extCohomologyEquiv X M 0 x) p)
  rw [extCohomologyEquiv_map]
  exact lcEquiv_map a _ p
theorem he0_one (p : X) : he0 X (ModuleCat.of Λ Λ) (Ext.mk₀ (𝟙 _)) p = (1 : Λ) := by
  show lcEquiv X _ (extEquiv _ _ 0 (Ext.mk₀ (𝟙 _))) p = _
  rw [extEquiv_mk₀, CategoryTheory.Functor.map_id]
  exact lcEquiv_id p
lemma spec_field_eq_closedPoint {Ω : Type} [Field Ω] (q : Sp Ω) : q = IsLocalRing.closedPoint Ω :=
  @Subsingleton.elim (PrimeSpectrum Ω) inferInstance _ _
lemma cohomology_zero_spec_field_eq_smul_id {Ω : Type} [Field Ω] (c : EtaleHypercohomology (done Λ (Sp Ω)) 0) :
    c = (lcEquiv (Sp Ω) (ModuleCat.of Λ Λ) c (IsLocalRing.closedPoint Ω) : Λ) • DerivedArrowOver.id _ := by
  apply (lcEquiv (Sp Ω) (ModuleCat.of Λ Λ)).injective
  ext q
  rw [map_smul, LocallyConstant.coe_smul, Pi.smul_apply, lcEquiv_id, spec_field_eq_closedPoint q]
  exact (mul_one _).symm
lemma lcEquiv_comp_eq_smul (c : EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) 0) (d : EtaleHypercohomology (done Λ X) 0) (p : X) :
    lcEquiv X M (c.comp d (𝟙 X) 0) p = (show Λ from lcEquiv X (ModuleCat.of Λ Λ) d p) • lcEquiv X M c p := by
  obtain ⟨z, rfl, -⟩ := exists_small p
  have e : ∀ (N : ModuleCat.{0} Λ) c, lcEquiv (Sp z.Ω) N ((DerivedArrowOver.cst z.x N).act c 0) (IsLocalRing.closedPoint z.Ω) =
      lcEquiv X N c z.pt := fun N c => lcEquiv_act z.x N c _
  rw [← e, ← e, ← e, act_comp_eq_comp_u_act _ (add_zero (0 : ℤ))]
  have h := cohomology_zero_spec_field_eq_smul_id ((DerivedArrowOver.u z.x).act d 0)
  conv_lhs => rw [h, DerivedArrowOver.comp_smul, DerivedArrowOver.comp_id, map_smul]
  rfl
theorem he0_mul (x : ConstantSheafCohomology X (ModuleCat.of Λ Λ) 0) (y : ConstantSheafCohomology X M 0) (p : X) :
    he0 X M (x.comp y (add_zero 0)) p = (show Λ from he0 X _ x p) • he0 X M y p :=
  (congrArg (fun c => lcEquiv X M c p) (extCohomologyEquiv_mul (add_zero 0) x y)).trans
    (lcEquiv_comp_eq_smul (extCohomologyEquiv X M 0 y) (extCohomologyEquiv X _ 0 x) p)
theorem ConstantSheafCohomology.mul_comm {i j k : ℕ} (h : i + j = k) (x : ConstantSheafCohomology X (ModuleCat.of Λ Λ) i) (y : ConstantSheafCohomology X (ModuleCat.of Λ Λ) j) :
    x.comp y h = ((-1 : Λ) ^ (i * j)) • y.comp x (by omega) := by
  apply (extCohomologyEquiv X _ k).injective
  rw [map_smul, extCohomologyEquiv_mul, extCohomologyEquiv_mul, cup_comm]
  rcases Nat.even_or_odd (i * j) with he | ho
  · have : ((j : ℤ) * i).negOnePow = 1 := Int.negOnePow_even _ (by rw [_root_.mul_comm]; exact_mod_cast he)
    rw [this, he.neg_one_pow, one_smul, one_smul]
  · have : ((j : ℤ) * i).negOnePow = -1 := Int.negOnePow_odd _ (by rw [_root_.mul_comm]; exact_mod_cast ho)
    rw [this, ho.neg_one_pow, Units.neg_smul, one_smul, neg_smul, one_smul]
theorem ConstantSheafCohomology.pull_injective_of_sum {ι : Type} [Finite ι] {U : ι → SmallScheme₂} (u : ∀ a, U a ⟶ X) [∀ a, IsOpenImmersion (u a)]
    (cov : ∀ x, ∃! a, x ∈ Set.range (u a)) (i : ℕ) : Function.Bijective fun (x : ConstantSheafCohomology X M i) a => ConstantSheafCohomology.pull (u a) M i x := by
  have hψ : ∀ a, ∃ ψ : DerivedArrowOver (𝟙 (U a)) 0 ((singleTerm₂ Λ (U a)).obj ((cst Λ (U a)).obj M))
      ((derivedEtalePullback Λ (u a)).obj ((singleTerm₂ Λ X).obj ((cst Λ X).obj M))),
      ψ.comp (DerivedArrowOver.cartesianArrow (u a) _) (u a) 0 = DerivedArrowOver.cst (u a) M :=
    fun a => ((DerivedArrowOver.cart_isCartesianOfDegree (u a) _).bij (𝟙 _) (u a) (Category.id_comp _) 0 0 (add_zero 0) _).2 _
  choose ψ hψ using hψ
  have hac : ∀ a, (ψ a).Acyc := fun a => DerivedArrowOver.IsPush.acyc ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2
    (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hψ a]; exact DerivedArrowOver.cst_isCartesianOfDegree M) (DerivedArrowOver.cart_isCartesianOfDegree (u a) _)))
  have key : (fun (x : ConstantSheafCohomology X M i) a => ConstantSheafCohomology.pull (u a) M i x) =
      (fun c a => (extCohomologyEquiv (U a) M i).symm ((ψ a).act (c a) i)) ∘
        (fun c a => (DerivedArrowOver.cartesianArrow (u a) ((singleTerm₂ Λ X).obj ((cst Λ X).obj M))).act c i) ∘ (extCohomologyEquiv X M i) := by
    funext x a
    apply (extCohomologyEquiv (U a) M i).injective
    simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
    rw [extCohomologyEquiv_pull, DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add _) (zero_add _) (add_zero 0), hψ a]
  rw [key]
  refine Function.Bijective.comp ?_ (Function.Bijective.comp (HH_disjoint_union_bijective u cov _ i) (extCohomologyEquiv X M i).bijective)
  exact (Equiv.piCongrRight fun a => (Equiv.ofBijective _ (hac a i i (zero_add _))).trans
    (extCohomologyEquiv (U a) M i).symm.toEquiv).bijective
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
section abs
universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E] {F : Type u₄} [Category.{v₄} F] [Abelian F]
  [HasExt.{0} C] [HasExt.{0} D] [HasExt.{0} E] [HasExt.{0} F]

lemma ext_mk_comp_comp_mk_assoc {A₀ A B B₀ A₁ B₁ : C} {i : ℕ} (a : A₁ ⟶ A₀) (a' : A₀ ⟶ A) (b : B ⟶ B₀) (b' : B₀ ⟶ B₁)
    (y : Ext.{0} A B i) :
    (Ext.mk₀ a).comp (((Ext.mk₀ a').comp (y.comp (Ext.mk₀ b) (add_zero i)) (zero_add i)).comp
      (Ext.mk₀ b') (add_zero i)) (zero_add i) =
    (Ext.mk₀ (a ≫ a')).comp (y.comp (Ext.mk₀ (b ≫ b')) (add_zero i)) (zero_add i) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀_assoc]

lemma ext_mk_comp_comp_mk_of_comm {A A' B B' B₁ : C} {i : ℕ} {a : A ⟶ A'} {b : B' ⟶ B} {z : Ext.{0} A' B i}
    {w : Ext.{0} A B' i} (n : (Ext.mk₀ a).comp z (zero_add i) = w.comp (Ext.mk₀ b) (add_zero i))
    (t : B ⟶ B₁) : (Ext.mk₀ a).comp (z.comp (Ext.mk₀ t) (add_zero i)) (zero_add i) =
      w.comp (Ext.mk₀ (b ≫ t)) (add_zero i) := by
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc_of_third_deg_zero, n]

theorem ext_mapExactFunctor_pullback_square [EnoughInjectives C] (ρY : C ⥤ E) (π : E ⥤ F) (π' : C ⥤ D) (ρX : D ⥤ F)
    [ρY.Additive] [PreservesFiniteLimits ρY] [PreservesFiniteColimits ρY]
    [π.Additive] [PreservesFiniteLimits π] [PreservesFiniteColimits π]
    [π'.Additive] [PreservesFiniteLimits π'] [PreservesFiniteColimits π']
    [ρX.Additive] [PreservesFiniteLimits ρX] [PreservesFiniteColimits ρX]
    (τ : ρY ⋙ π ≅ π' ⋙ ρX) {A B : C} {A₁ B₁ : D} {U V : F} {U₂ V₂ : E}
    (iA : A₁ ⟶ π'.obj A) (hB : π'.obj B ⟶ B₁) (uX : U ⟶ ρX.obj A₁) (sX : ρX.obj B₁ ⟶ V)
    (uY : U₂ ⟶ ρY.obj A) (sY : ρY.obj B ⟶ V₂) (iU : U ⟶ π.obj U₂) (hV : π.obj V₂ ⟶ V)
    (ha : uX ≫ ρX.map iA = iU ≫ π.map uY ≫ τ.hom.app A)
    (hb : τ.hom.app B ≫ ρX.map hB ≫ sX = π.map sY ≫ hV) {i : ℕ} (x : Ext.{0} A B i) :
    (Ext.mk₀ uX).comp ((((Ext.mk₀ iA).comp ((x.mapExactFunctor π').comp (Ext.mk₀ hB) (add_zero i))
      (zero_add i)).mapExactFunctor ρX).comp (Ext.mk₀ sX) (add_zero i)) (zero_add i) =
    (Ext.mk₀ iU).comp ((((Ext.mk₀ uY).comp ((x.mapExactFunctor ρY).comp (Ext.mk₀ sY) (add_zero i))
      (zero_add i)).mapExactFunctor π).comp (Ext.mk₀ hV) (add_zero i)) (zero_add i) := by
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [ext_mk_comp_comp_mk_assoc, ext_mk_comp_comp_mk_assoc, ha, ← ext_map_comp π' ρX x, ← ext_map_comp ρY π x, ← hb,
    ← Category.assoc iU, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]
  congr 1
  exact ext_mk_comp_comp_mk_of_comm (ext_map_nat τ.hom x) _
end abs
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {X Y : SmallScheme₂}
  {N : ModuleCat.{0} Λ} {M : ModuleCat.{0} Λ'}

lemma chg_apply (r : RestrictScalarsIdentification σ N M) (X : SmallScheme₂) (i : ℕ) (x : ConstantSheafCohomology X M i) :
    r.chg X i x = (Ext.mk₀ (restrictScalarsUnit σ X)).comp
      ((x.mapExactFunctor (restrictScalarsSheaf σ X)).comp (Ext.mk₀ (r.sh X).hom) (add_zero i)) (zero_add i) := rfl

lemma etaleExt_pull_apply (f : X ⟶ Y) (M : ModuleCat.{0} Λ) (i : ℕ) (x : ConstantSheafCohomology Y M i) :
    ConstantSheafCohomology.pull f M i x = (Ext.mk₀ ((constantSheafPullbackIso Λ f).inv.app (ModuleCat.of Λ Λ))).comp
      ((x.mapExactFunctor (pb Λ f)).comp (Ext.mk₀ ((constantSheafPullbackIso Λ f).hom.app M)) (add_zero i)) (zero_add i) :=
  Ext.comp_assoc_of_third_deg_zero _ _ _ _

lemma pullbackRestrictScalars_const_square (f : X ⟶ Y) (K : ModuleCat.{0} Λ) (M : ModuleCat.{0} Λ')
    (u : K ⟶ (ModuleCat.restrictScalars σ).obj M) :
    (pb Λ f).map ((cst Λ Y).map u ≫ (constRestrictScalarsIso σ Y).inv.app M) ≫ (pullbackRestrictScalarsIso σ f).hom.app _ ≫
      (restrictScalarsSheaf σ X).map ((constantSheafPullbackIso Λ' f).hom.app M) =
    (constantSheafPullbackIso Λ f).hom.app K ≫ (cst Λ X).map u ≫ (constRestrictScalarsIso σ X).inv.app M := by
  have h := pullbackRestrictScalarsIso_cst σ f M
  have n : (pb Λ f).map ((cst Λ Y).map u) ≫ (constantSheafPullbackIso Λ f).hom.app _ =
      (constantSheafPullbackIso Λ f).hom.app K ≫ (cst Λ X).map u := (constantSheafPullbackIso Λ f).hom.naturality u
  have e : (pb Λ f).map ((constRestrictScalarsIso σ Y).inv.app M) ≫ (pb Λ f).map ((constRestrictScalarsIso σ Y).hom.app M) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]; exact (pb Λ f).map_id _
  have h' : (pullbackRestrictScalarsIso σ f).hom.app _ ≫ (restrictScalarsSheaf σ X).map ((constantSheafPullbackIso Λ' f).hom.app M) =
      (pb Λ f).map ((constRestrictScalarsIso σ Y).hom.app M) ≫ (constantSheafPullbackIso Λ f).hom.app _ ≫ (constRestrictScalarsIso σ X).inv.app M := by
    rw [← Category.assoc _ _ ((constRestrictScalarsIso σ X).inv.app M), h]; simp
  rw [h', Functor.map_comp, Category.assoc, reassoc_of% e, reassoc_of% n]

lemma cohomUnit_iso_sq {𝒟 : Type*} [Category 𝒟] {a b d e : 𝒟} (c : b ≅ a) (k : e ≅ d) (g : a ⟶ d)
    (w : b ⟶ e) (key : w ≫ k.hom = c.hom ≫ g) : g ≫ k.inv = c.inv ≫ w := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]; exact key.symm

lemma constantSheafPullbackIso_restrictScalarsUnit (f : X ⟶ Y) :
    restrictScalarsUnit σ X ≫ (restrictScalarsSheaf σ X).map ((constantSheafPullbackIso Λ' f).inv.app (ModuleCat.of Λ' Λ')) =
      (constantSheafPullbackIso Λ f).inv.app (ModuleCat.of Λ Λ) ≫ (pb Λ f).map (restrictScalarsUnit σ Y) ≫
        (pullbackRestrictScalarsIso σ f).hom.app (one Λ' Y) := by
  have key := pullbackRestrictScalars_const_square (σ := σ) f (ModuleCat.of Λ Λ) (ModuleCat.of Λ' Λ')
    (ConcreteCategory.ofHom (C := ModuleCat.{0} Λ) (X := ModuleCat.of Λ Λ)
    (Y := (ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ'))
    (LinearMap.toSpanSingleton Λ ((ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ')) (1 : Λ')))
  exact cohomUnit_iso_sq ((constantSheafPullbackIso Λ f).app (ModuleCat.of Λ Λ))
    ((restrictScalarsSheaf σ X).mapIso ((constantSheafPullbackIso Λ' f).app (ModuleCat.of Λ' Λ'))) _ _
    ((Category.assoc _ _ _).trans key)

lemma restrictScalars_constantSheafPullbackIso_comm (r : RestrictScalarsIdentification σ N M) (f : X ⟶ Y) :
    (pullbackRestrictScalarsIso σ f).hom.app ((cst Λ' Y).obj M) ≫ (restrictScalarsSheaf σ X).map ((constantSheafPullbackIso Λ' f).hom.app M) ≫ (r.sh X).hom =
      (pb Λ f).map (r.sh Y).hom ≫ (constantSheafPullbackIso Λ f).hom.app N := by
  have h := pullbackRestrictScalarsIso_cst σ f M
  have n : (pb Λ f).map ((cst Λ Y).map r.iso.hom) ≫ (constantSheafPullbackIso Λ f).hom.app _ =
      (constantSheafPullbackIso Λ f).hom.app _ ≫ (cst Λ X).map r.iso.hom := (constantSheafPullbackIso Λ f).hom.naturality r.iso.hom
  have eX : (r.sh X).hom = (constRestrictScalarsIso σ X).hom.app M ≫ (cst Λ X).map r.iso.hom := rfl
  have eY : (r.sh Y).hom = (constRestrictScalarsIso σ Y).hom.app M ≫ (cst Λ Y).map r.iso.hom := rfl
  rw [eX, eY, Functor.map_comp, Category.assoc, n, reassoc_of% h]

theorem RestrictScalarsIdentification.chg_pull (r : RestrictScalarsIdentification σ N M) (f : X ⟶ Y) (i : ℕ) (x : ConstantSheafCohomology Y M i) :
    r.chg X i (ConstantSheafCohomology.pull f M i x) = ConstantSheafCohomology.pull f N i (r.chg Y i x) := by
  rw [chg_apply, chg_apply, etaleExt_pull_apply, etaleExt_pull_apply]
  exact ext_mapExactFunctor_pullback_square (restrictScalarsSheaf σ Y) (pb Λ f) (pb Λ' f) (restrictScalarsSheaf σ X) (pullbackRestrictScalarsIso σ f) _ _ _ _ _ _ _ _
    (constantSheafPullbackIso_restrictScalarsUnit f) (restrictScalars_constantSheafPullbackIso_comm r f) x

lemma etaleExt_map_mk_id (X : SmallScheme₂) {M : ModuleCat.{0} Λ} (a : ModuleCat.of Λ Λ ⟶ M) :
    ConstantSheafCohomology.map X a 0 (Ext.mk₀ (𝟙 _)) = Ext.mk₀ ((cst Λ X).map a) := by
  change (Ext.mk₀ (𝟙 _)).comp (Ext.mk₀ ((cst Λ X).map a)) (add_zero 0) = _
  rw [Ext.mk₀_comp_mk₀, Category.id_comp]

lemma he0_cst (X : SmallScheme₂) {M : ModuleCat.{0} Λ} (a : ModuleCat.of Λ Λ ⟶ M) (p : X) :
    he0 X M (Ext.mk₀ ((cst Λ X).map a)) p = a (1 : Λ) := by
  rw [← etaleExt_map_mk_id, he0_map, he0_one]

lemma chg_mk0 (r : RestrictScalarsIdentification σ N M) (X : SmallScheme₂) (a : ModuleCat.of Λ' Λ' ⟶ M) :
    ∃ b : ModuleCat.of Λ Λ ⟶ N, b (1 : Λ) = r.e (a (1 : Λ')) ∧
      r.chg X 0 (Ext.mk₀ ((cst Λ' X).map a)) = Ext.mk₀ ((cst Λ X).map b) := by
  let u : ModuleCat.of Λ Λ ⟶ (ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ') :=
    ConcreteCategory.ofHom (C := ModuleCat.{0} Λ) (X := ModuleCat.of Λ Λ)
    (Y := (ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ'))
    (LinearMap.toSpanSingleton Λ ((ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ')) (1 : Λ'))
  refine ⟨u ≫ (ModuleCat.restrictScalars σ).map a ≫ r.iso.hom, ?_, ?_⟩
  · have h1 : (show (ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ') from u (1 : Λ)) =
        (show (ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ') from (1 : Λ')) := by
      change LinearMap.toSpanSingleton Λ ((ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ')) (1 : Λ')
        (1 : Λ) = _
      exact one_smul Λ _
    exact congrArg (fun m : Λ' => r.e (a m)) h1
  · rw [chg_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    congr 1
    have n : (restrictScalarsSheaf σ X).map ((cst Λ' X).map a) ≫ (constRestrictScalarsIso σ X).hom.app M =
        (constRestrictScalarsIso σ X).hom.app _ ≫ (cst Λ X).map ((ModuleCat.restrictScalars σ).map a) :=
      (constRestrictScalarsIso σ X).hom.naturality a
    have eX : (r.sh X).hom = (constRestrictScalarsIso σ X).hom.app M ≫ (cst Λ X).map r.iso.hom := rfl
    have e1 : restrictScalarsUnit σ X = (cst Λ X).map u ≫ (constRestrictScalarsIso σ X).inv.app (ModuleCat.of Λ' Λ') := rfl
    rw [eX, e1, reassoc_of% n]
    simp

lemma he0_chg_point {Ω : Type} [Field Ω] (r : RestrictScalarsIdentification σ N M) (z : ConstantSheafCohomology (Sp Ω) M 0) (q : Sp Ω) :
    he0 _ N (r.chg _ 0 z) q = r.e (he0 _ M z q) := by
  let a : ModuleCat.of Λ' Λ' ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton Λ' M (he0 _ M z q))
  have ha : a (1 : Λ') = he0 _ M z q := by simp [a]
  have hz : z = Ext.mk₀ ((cst Λ' (Sp Ω)).map a) := by
    apply (he0 _ M).injective
    ext q'
    have : q' = q := Subsingleton.elim (α := PrimeSpectrum Ω) _ _
    rw [this, he0_cst, ha]
  obtain ⟨b, hb, hc⟩ := chg_mk0 r (Sp Ω) a
  rw [← ha, hz, hc, he0_cst, hb]

theorem RestrictScalarsIdentification.he0_chg (r : RestrictScalarsIdentification σ N M) (x : ConstantSheafCohomology X M 0) (p : X) : he0 X N (r.chg X 0 x) p = r.e (he0 X M x p) := by
  obtain ⟨y, rfl, -⟩ := exists_small p
  have h1 := he0_pull y.x (r.chg X 0 x) (IsLocalRing.closedPoint y.Ω)
  have h2 := he0_pull y.x x (IsLocalRing.closedPoint y.Ω)
  rw [← RestrictScalarsIdentification.chg_pull] at h1
  change he0 X N (r.chg X 0 x) (y.x (IsLocalRing.closedPoint y.Ω)) =
    r.e (he0 X M x (y.x (IsLocalRing.closedPoint y.Ω)))
  rw [← h1, ← h2]
  exact he0_chg_point r _ _

end EtaleCohomologyTheory
end
end
