import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.ProjectiveResolutions
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.FiniteLimits
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Statement
import Gln.Functoriality.SmallRank.Schemes.TopForms.LogarithmicDerivations
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
namespace PerfectRingCohomology
noncomputable section
namespace CechResolutionComparison
variable {Λ : Type} [CommRing Λ] {Y : Scheme.{0}}
abbrev Sc (F : EtaleCohomologyTheory.Sh Λ Y) (U : Y.Etale) : Type := F.obj.obj (op U)
def rr (F : EtaleCohomologyTheory.Sh Λ Y) {U V : Y.Etale} (g : V ⟶ U) : Sc F U →ₗ[Λ] Sc F V := (F.obj.map g.op).hom
theorem etaleRestrict_etaleRestrict (F : EtaleCohomologyTheory.Sh Λ Y) {U V W : Y.Etale} (g : V ⟶ U) (h : W ⟶ V) (x) :
    rr F h (rr F g x) = rr F (h ≫ g) x := by
  simp [rr]
def ap {F G : EtaleCohomologyTheory.Sh Λ Y} (φ : F ⟶ G) (U : Y.Etale) : Sc F U →ₗ[Λ] Sc G U := (φ.hom.app (op U)).hom
theorem apply_etaleRestrict {F G : EtaleCohomologyTheory.Sh Λ Y} (φ : F ⟶ G) {U V : Y.Etale} (g : V ⟶ U) (x) :
    ap φ V (rr F g x) = rr G g (ap φ U x) := NatTrans.naturality_apply φ.hom g.op x
theorem ap_comp {F G H : EtaleCohomologyTheory.Sh Λ Y} (φ : F ⟶ G) (ψ : G ⟶ H) (U x) :
    ap (φ ≫ ψ) U x = ap ψ U (ap φ U x) := rfl
def sectionEvalHom {F : EtaleCohomologyTheory.Sh Λ Y} (G : EtaleCohomologyTheory.Sh Λ Y) (U : Y.Etale) (x : Sc F U) : (F ⟶ G) →+ Sc G U :=
  AddMonoidHom.mk' (fun φ => ap φ U x) fun _ _ => rfl
theorem cov_of {U : Y.Etale} {V : U.left → Y.Etale} (g : ∀ u, V u ⟶ U) (h : ∀ u, u ∈ Set.range (g u).left) :
    Sieve.ofArrows _ g ∈ Y.smallEtaleTopology U := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  ext u
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨u, h u⟩
theorem ext_loc (F : EtaleCohomologyTheory.Sh Λ Y) {U : Y.Etale} {x y : Sc F U}
    (h : ∀ u : U.left, ∃ (V : Y.Etale) (g : V ⟶ U), u ∈ Set.range g.left ∧ rr F g x = rr F g y) : x = y := by
  choose V g h₁ h₂ using h
  exact EtaleSheafToFunctor.sec_ext F g (cov_of g h₁) x y h₂
variable (Λ Y) in
abbrev L : (Y.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ) ⥤ EtaleCohomologyTheory.Sh Λ Y := presheafToSheaf _ _
variable (Λ Y) in
abbrev fr : (Y.Etaleᵒᵖ ⥤ Type) ⥤ (Y.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ) :=
  (Functor.whiskeringRight _ _ _).obj (ModuleCat.free Λ)
instance : (L Λ Y).Additive := Functor.additive_of_preserves_binary_products _
variable (Λ) in
abbrev Fr (N : Y.Etaleᵒᵖ ⥤ Type) : EtaleCohomologyTheory.Sh Λ Y := (L Λ Y).obj ((fr Λ Y).obj N)
def ts (P : Y.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ) (U : Y.Etale) : P.obj (op U) →ₗ[Λ] Sc ((L Λ Y).obj P) U :=
  ((toSheafify Y.smallEtaleTopology P).app (op U)).hom
theorem rr_ts_eq_ts_map (P : Y.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ) {U V : Y.Etale} (g : V ⟶ U) (x) :
    rr _ g (ts P U x) = ts P V (P.map g.op x) :=
  (NatTrans.naturality_apply (toSheafify Y.smallEtaleTopology P) g.op x).symm
theorem sheafify_map_toSheafify {P Q : Y.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ} (a : P ⟶ Q) (U x) :
    ap ((L Λ Y).map a) U (ts P U x) = ts Q U (a.app _ x) :=
  (congrArg (fun t => t.app (op U) x) (toSheafify_naturality Y.smallEtaleTopology a)).symm
theorem exists_sheafification_lift_ts {P : Y.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ} {F : EtaleCohomologyTheory.Sh Λ Y} (a : P ⟶ F.obj) :
    ∃ φ : (L Λ Y).obj P ⟶ F, ∀ U x, ap φ U (ts P U x) = a.app _ x :=
  ⟨⟨sheafifyLift _ a F.property⟩, fun U x =>
    congrArg (fun t => t.app (op U) x) (toSheafify_sheafifyLift _ a F.property)⟩
theorem sheafify_hom_ext_toSheafify {P : Y.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ} {F : EtaleCohomologyTheory.Sh Λ Y} {φ ψ : (L Λ Y).obj P ⟶ F}
    (h : ∀ U x, ap φ U (ts P U x) = ap ψ U (ts P U x)) : φ = ψ := by
  apply ObjectProperty.hom_ext
  apply sheafify_hom_ext _ _ _ F.property
  ext U x
  exact h U.unop x
variable (Λ) in
def el (N : Y.Etaleᵒᵖ ⥤ Type) (U : Y.Etale) (x : N.obj (op U)) : Sc (Fr Λ N) U :=
  ts ((fr Λ Y).obj N) U (ModuleCat.freeMk x)
theorem rr_el_eq_el_map {N : Y.Etaleᵒᵖ ⥤ Type} {U V : Y.Etale} (g : V ⟶ U) (x) :
    rr _ g (el Λ N U x) = el Λ N V (N.map g.op x) :=
  (rr_ts_eq_ts_map _ g _).trans (congrArg _ (ModuleCat.free_map_apply _ _))
theorem freeEtaleSheaf_map_generator {N M : Y.Etaleᵒᵖ ⥤ Type} (a : N ⟶ M) (U x) :
    ap ((L Λ Y).map ((fr Λ Y).map a)) U (el Λ N U x) = el Λ M U (a.app _ x) :=
  (sheafify_map_toSheafify _ _ _).trans (congrArg _ (ModuleCat.free_map_apply _ _))
theorem freeEtaleSheaf_hom_ext {N : Y.Etaleᵒᵖ ⥤ Type} {F : EtaleCohomologyTheory.Sh Λ Y} {φ ψ : Fr Λ N ⟶ F}
    (h : ∀ U x, ap φ U (el Λ N U x) = ap ψ U (el Λ N U x)) : φ = ψ := by
  refine sheafify_hom_ext_toSheafify fun U x => ?_
  have : ModuleCat.ofHom (ap φ U ∘ₗ ts _ U) = ModuleCat.ofHom (ap ψ U ∘ₗ ts _ U) :=
    ModuleCat.free_hom_ext (X := N.obj (op U)) (h U)
  exact congrArg (fun t => t x) this
theorem freeEtaleSheaf_lift {N : Y.Etaleᵒᵖ ⥤ Type} {F : EtaleCohomologyTheory.Sh Λ Y} (s : ∀ U, N.obj (op U) → Sc F U)
    (h : ∀ {U V} (g : V ⟶ U) x, s V (N.map g.op x) = rr F g (s U x)) :
    ∃ φ : Fr Λ N ⟶ F, ∀ U x, ap φ U (el Λ N U x) = s U x := by
  obtain ⟨φ, hφ⟩ := exists_sheafification_lift_ts (P := (fr Λ Y).obj N) (F := F)
    { app := fun U => ModuleCat.freeDesc (TypeCat.ofHom (s U.unop))
      naturality := fun U V g => ModuleCat.free_hom_ext fun x => by
        change ModuleCat.freeDesc (TypeCat.ofHom (s V.unop)) ((ModuleCat.free Λ).map (N.map g) (ModuleCat.freeMk x)) =
          F.obj.map g (ModuleCat.freeDesc (TypeCat.ofHom (s U.unop)) (ModuleCat.freeMk x))
        rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
        exact h g.unop x }
  exact ⟨φ, fun U x => (hφ U _).trans (ModuleCat.freeDesc_apply _ _)⟩
theorem loc {N : Y.Etaleᵒᵖ ⥤ Type} {F : EtaleCohomologyTheory.Sh Λ Y} (ρ : ∀ U, N.obj (op U) → Sc F U → Prop)
    (res : ∀ {U V} (g : V ⟶ U) x t, ρ U x t → ρ V (N.map g.op x) (rr F g t))
    (fn : ∀ U x t t', ρ U x t → ρ U x t' → t = t')
    (tot : ∀ U x (u : U.left), ∃ (V : Y.Etale) (g : V ⟶ U), u ∈ Set.range g.left ∧ ∃ t, ρ V (N.map g.op x) t) :
    ∃ s : ∀ U, N.obj (op U) → Sc F U, (∀ {U V} (g : V ⟶ U) x, s V (N.map g.op x) = rr F g (s U x)) ∧
      ∀ U x t, ρ U x t → s U x = t := by
  have nn : ∀ {U V W : Y.Etale} (g : V ⟶ U) (h : W ⟶ V) x,
      N.map h.op (N.map g.op x) = N.map (h ≫ g).op x := fun g h x => by simp
  have key : ∀ U x, ∃ s : Sc F U, ∀ V (g : V ⟶ U) t, ρ V (N.map g.op x) t → rr F g s = t := by
    intro U x
    choose V g h₁ t h₂ using tot U x
    obtain ⟨s, hs⟩ := EtaleSheafToFunctor.sec_glue F g (cov_of g h₁) t fun W i j a b w =>
      fn W (N.map (a ≫ g i).op x) _ _ (nn _ _ x ▸ res a _ _ (h₂ i)) (w ▸ nn _ _ x ▸ res b _ _ (h₂ j))
    refine ⟨s, fun W k t' ht => ext_loc F fun v => ?_⟩
    obtain ⟨Z, h, hz, hv⟩ := EtaleSheafToFunctor.cov_pts (Y.smallEtaleTopology.pullback_stable k (cov_of g h₁)) v
    obtain ⟨i, m, e⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hz
    refine ⟨Z, h, hv, fn Z (N.map (h ≫ k).op x) _ _ ?_ (nn _ _ x ▸ res h _ _ ht)⟩
    rw [etaleRestrict_etaleRestrict, e, ← etaleRestrict_etaleRestrict, ← nn, show rr F (g i) s = t i from hs i]
    exact res m _ _ (h₂ i)
  choose s hs using key
  refine ⟨s, fun {U V} g x => ext_loc F fun v => ?_, fun U x t ht => ?_⟩
  · obtain ⟨W, h, hv, t, ht⟩ := tot V (N.map g.op x) v
    refine ⟨W, h, hv, (hs _ _ _ h t ht).trans ?_⟩
    rw [etaleRestrict_etaleRestrict]; exact (hs _ _ _ _ t (nn _ _ x ▸ ht)).symm
  · have := hs U x U (𝟙 U) t (by simpa using ht)
    simpa [rr] using this
theorem loc_fr {N : Y.Etaleᵒᵖ ⥤ Type} {F : EtaleCohomologyTheory.Sh Λ Y} (ρ : ∀ U, N.obj (op U) → Sc F U → Prop)
    (res : ∀ {U V} (g : V ⟶ U) x t, ρ U x t → ρ V (N.map g.op x) (rr F g t))
    (fn : ∀ U x t t', ρ U x t → ρ U x t' → t = t')
    (tot : ∀ U x (u : U.left), ∃ (V : Y.Etale) (g : V ⟶ U), u ∈ Set.range g.left ∧ ∃ t, ρ V (N.map g.op x) t) :
    ∃ φ : Fr Λ N ⟶ F, ∀ U x t, ρ U x t → ap φ U (el Λ N U x) = t := by
  obtain ⟨s, h₁, h₂⟩ := loc ρ res fn tot
  obtain ⟨φ, hφ⟩ := freeEtaleSheaf_lift s h₁
  exact ⟨φ, fun U x t h => (hφ U x).trans (h₂ U x t h)⟩
theorem rr_cs_eq_cs (M : ModuleCat.{0} Λ) {U V : Y.Etale} (g : V ⟶ U) (m : M) :
    rr ((EtaleCohomologyTheory.cst Λ Y).obj M) g (cs M U m) = cs M V m := rr_ts_eq_ts_map ((Functor.const _).obj M) g m
theorem one_lift {F : EtaleCohomologyTheory.Sh Λ Y} (s : ∀ U, Sc F U) (h : ∀ {U V} (g : V ⟶ U), s V = rr F g (s U)) :
    ∃ φ : EtaleCohomologyTheory.one Λ Y ⟶ F, ∀ U, ap φ U (cs (ModuleCat.of Λ Λ) U (1 : Λ)) = s U := by
  obtain ⟨φ, hφ⟩ := exists_sheafification_lift_ts (P := (Functor.const _).obj (ModuleCat.of Λ Λ)) (F := F)
    { app := fun U => EtaleSheafToFunctor.el (s U.unop)
      naturality := fun U V g => by
        rw [EtaleSheafToFunctor.elementHom_comp, h g.unop]; exact Category.id_comp _ }
  exact ⟨φ, fun U => (hφ U _).trans (EtaleSheafToFunctor.elementHom_one _)⟩
end CechResolutionComparison
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite Function
namespace PerfectRingCohomology
noncomputable section
namespace CechResolutionComparison
variable {Λ : Type} [CommRing Λ]
section
variable {C : Type 1} [Category.{0} C]
theorem exact_of_app (S : ShortComplex (C ⥤ ModuleCat.{0} Λ))
    (h : ∀ c y, S.g.app c y = 0 → ∃ x, S.f.app c x = y) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun c => IsZero.of_iso ?_ (S.mapHomologyIso ((evaluation _ _).obj c)).symm
  rw [← ShortComplex.exact_iff_isZero_homology]
  exact (ShortComplex.moduleCat_exact_iff _).2 (h c)
variable (Λ C) in
abbrev frC : (C ⥤ Type) ⥤ (C ⥤ ModuleCat.{0} Λ) := (Functor.whiskeringRight _ _ _).obj (ModuleCat.free Λ)
variable (S : ContractibleSemisimplicialFunctor.{0} C) (Λ)
def freeAlternatingFaceSum (a : ℕ) : (frC Λ C).obj (S.X (a + 1)) ⟶ (frC Λ C).obj (S.X a) :=
  ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) • (frC Λ C).map (S.f a i)
theorem ab_map_dM (a : ℕ) : (ab Λ).map (freeAlternatingFaceSum Λ S a) = S.d (ModuleCat.free Λ ⋙ EtaleSheafToFunctor.toAb Λ) a := by
  rw [freeAlternatingFaceSum, ContractibleSemisimplicialFunctor.d, Functor.map_sum]
  exact Finset.sum_congr rfl fun i _ => (Functor.map_zsmul _).trans rfl
theorem d_app_up_eq_dM (a : ℕ) (c x) : (S.d (ModuleCat.free Λ ⋙ EtaleSheafToFunctor.toAb Λ) a).app c (ULift.up x) =
    ULift.up ((freeAlternatingFaceSum Λ S a).app c x) := by rw [← ab_map_dM]; rfl
theorem moduleDifferential_comp_eq_zero (a : ℕ) : freeAlternatingFaceSum Λ S (a + 1) ≫ freeAlternatingFaceSum Λ S a = 0 := by
  ext c x
  have := congrArg (fun t => t.app c (ULift.up x)) (S.dd (ModuleCat.free Λ ⋙ EtaleSheafToFunctor.toAb Λ) a)
  rw [← ab_map_dM, ← ab_map_dM] at this
  exact congrArg ULift.down this
theorem dM_comp_augmentation : freeAlternatingFaceSum Λ S 0 ≫ (frC Λ C).map S.ε = 0 := by
  ext c x
  have := congrArg (fun t => t.app c (ULift.up x)) (S.dε (ModuleCat.free Λ ⋙ EtaleSheafToFunctor.toAb Λ))
  rw [← ab_map_dM] at this
  exact congrArg ULift.down this
def moduleFunctorResolution : ResolutionWithSyzygies (C ⥤ ModuleCat.{0} Λ) :=
  ResolutionWithSyzygies.abelianResolutionOfComplex (fun a => (frC Λ C).obj (S.X a)) ((frC Λ C).obj S.T) (freeAlternatingFaceSum Λ S) ((frC Λ C).map S.ε) (dM_comp_augmentation Λ S)
    (moduleDifferential_comp_eq_zero Λ S)
    ((NatTrans.epi_iff_epi_app _).2 fun c => (ModuleCat.epi_iff_surjective _).2 fun y => by
      obtain ⟨x, hx⟩ := (S.ex (ModuleCat.free Λ ⋙ EtaleSheafToFunctor.toAb Λ) c).1 (ULift.up y)
      exact ⟨x.down, congrArg ULift.down hx⟩)
    (exact_of_app _ fun c y hy => by
      obtain ⟨x, hx⟩ := (S.ex (ModuleCat.free Λ ⋙ EtaleSheafToFunctor.toAb Λ) c).2.1 (ULift.up y) (congrArg ULift.up hy)
      exact ⟨x.down, congrArg ULift.down ((d_app_up_eq_dM Λ S 0 c x.down).symm.trans hx)⟩)
    fun a => exact_of_app _ fun c y hy => by
      obtain ⟨x, hx⟩ := (S.ex (ModuleCat.free Λ ⋙ EtaleSheafToFunctor.toAb Λ) c).2.2 a (ULift.up y)
        ((d_app_up_eq_dM Λ S a c y).trans (congrArg ULift.up hy))
      exact ⟨x.down, congrArg ULift.down ((d_app_up_eq_dM Λ S (a + 1) c x.down).symm.trans hx)⟩
theorem moduleFunctorResolution_d (a : ℕ) : (moduleFunctorResolution Λ S).π (a + 1) ≫ (moduleFunctorResolution Λ S).ι a = freeAlternatingFaceSum Λ S a := ResolutionWithSyzygies.abelianResolutionOfComplex_comp_eq_d _ _ _ _ _ _ _ _ _ a
end
variable {Y : Scheme.{0}} (V : Y.Etale)
def im : Y.Etaleᵒᵖ ⥤ Type where
  obj U := PLift (Nonempty (U.unop ⟶ V))
  map g := TypeCat.ofHom fun h => ⟨h.down.map fun x => g.unop ≫ x⟩
  map_id _ := rfl
  map_comp _ _ := rfl
def aug : yoneda.obj V ⟶ im V where
  app _ := TypeCat.ofHom fun x => ⟨⟨x⟩⟩
  naturality _ _ _ := rfl
theorem aug_surj (U) : Surjective ((aug V).app U) := fun h => h.down.elim fun x => ⟨x, rfl⟩
abbrev N (a : ℕ) : Y.Etaleᵒᵖ ⥤ Type := cechNerveTuples (aug V) a
def tup {a : ℕ} {U : Y.Etale} (x : Fin (a + 1) → (U ⟶ V)) : (N V a).obj (op U) := ⟨x, fun _ _ => rfl⟩
variable (Λ)
def CechResolution : ResolutionWithSyzygies (EtaleCohomologyTheory.Sh Λ Y) := (moduleFunctorResolution Λ (nv (aug V) (aug_surj V))).map (L Λ Y)
theorem CV_differential_eq_alternating_sum (a : ℕ) : (CechResolution Λ V).π (a + 1) ≫ (CechResolution Λ V).ι a =
    ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) • (L Λ Y).map ((fr Λ Y).map ((nv (aug V) (aug_surj V)).f a i)) := by
  refine ((L Λ Y).map_comp _ _).symm.trans ?_
  refine (congrArg (L Λ Y).map (moduleFunctorResolution_d Λ _ a)).trans (((L Λ Y).map_sum _ _).trans ?_)
  exact Finset.sum_congr rfl fun i _ => Functor.map_zsmul _
theorem CV_pi_zero_eq_augmentation : (CechResolution Λ V).π 0 = (L Λ Y).map ((fr Λ Y).map (nv (aug V) (aug_surj V)).ε) := rfl
variable {Λ V}
theorem cocycle_factors_through_syzygy (a : ℕ) {F : EtaleCohomologyTheory.Sh Λ Y} (φ : Fr Λ (N V a) ⟶ F)
    (h : ∀ U (x : Fin (a + 2) → (U ⟶ V)), ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) •
      ap φ U (el Λ _ U (tup V (x ∘ i.succAbove))) = 0) :
    ∃ ψ : (CechResolution Λ V).Z a ⟶ F, (CechResolution Λ V).π a ≫ ψ = φ := by
  refine (CechResolution Λ V).desc a φ ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) (CV_differential_eq_alternating_sum Λ V a)).trans ?_)
  refine freeEtaleSheaf_hom_ext (N := N V (a + 1)) fun U x => Eq.trans ?_ (h U x.1)
  refine (congrArg (sectionEvalHom F U (el Λ _ U x)) (Preadditive.sum_comp _ _ _)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (congrArg (sectionEvalHom F U (el Λ _ U x)) (Preadditive.zsmul_comp _ _ _)).trans ?_
  rw [map_zsmul]
  exact congrArg (fun t => (-1 : ℤ) ^ (i : ℕ) • ap φ U t) (freeEtaleSheaf_map_generator _ U x)
end CechResolutionComparison
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite Function PadicHodge
namespace PerfectRingCohomology
noncomputable section
namespace CechResolutionComparison
open EtaleSheafToFunctor
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀) {Λ : Type} [CommRing Λ]
def pl {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') {U : (GeometricFibre₂ f φ₀).Etale} (s : (fb J c).obj U) : (fb J c').obj U :=
  (pHom J a).hom.app U s
theorem pl_down_left {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') {U : (GeometricFibre₂ f φ₀).Etale} (s : (fb J c).obj U) :
    (pl J a s).down.left = UnitarySimilitudeShimura.spectrumMap₂ (gP a.1) ≫ s.down.left := rfl
theorem fibreFunctor_map_left {c : TestObjectOverScheme ι f} {U V : (GeometricFibre₂ f φ₀).Etale} (g : U ⟶ V) (s : (fb J c).obj U) :
    ((fb J c).map g s).down.left = s.down.left ≫ g.left := rfl
theorem fibreFunctor_ext₂ {c : TestObjectOverScheme ι f} {U : (GeometricFibre₂ f φ₀).Etale} {s s' : (fb J c).obj U} (h : s.down.left = s'.down.left) :
    s = s' := ULift.ext _ _ (Over.OverMorphism.ext h)
theorem fb_map_pl {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') {U V : (GeometricFibre₂ f φ₀).Etale} (g : U ⟶ V) (s : (fb J c).obj U) :
    (fb J c').map g (pl J a s) = pl J a ((fb J c).map g s) := fibreFunctor_ext₂ J (Category.assoc _ _ _)
def cl {c : TestObjectOverScheme ι f} (F : EtaleCohomologyTheory.Sh Λ (GeometricFibre₂ f φ₀)) (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J c).obj U) (x : Sc F U) :
    ((Phi f J Λ).obj F).obj c := cls J Λ F U s (ULift.up x)
theorem germ_etaleRestrict {c : TestObjectOverScheme ι f} (F : EtaleCohomologyTheory.Sh Λ (GeometricFibre₂ f φ₀)) {U V : (GeometricFibre₂ f φ₀).Etale} (g : V ⟶ U) (s : (fb J c).obj V)
    (x : Sc F U) : cl J F V s (rr F g x) = cl J F U ((fb J c).map g s) x :=
  congrArg (fun t => t (ULift.up x)) ((pnt J c).toPresheafFiber_w g s (F.obj ⋙ toAb Λ))
theorem cl_map {c : TestObjectOverScheme ι f} {F G : EtaleCohomologyTheory.Sh Λ (GeometricFibre₂ f φ₀)} (φ : F ⟶ G) (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J c).obj U)
    (x : Sc F U) : ((Phi f J Λ).map φ).app c (cl J F U s x) = cl J G U s (ap φ U x) :=
  congrArg (fun t => t (ULift.up x))
    ((pnt J c).toPresheafFiber_naturality (Functor.whiskerRight φ.hom (toAb Λ)) U s)
theorem map_germ_eq_germ_pullback {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') (F : EtaleCohomologyTheory.Sh Λ (GeometricFibre₂ f φ₀)) (U : (GeometricFibre₂ f φ₀).Etale)
    (s : (fb J c).obj U) (x : Sc F U) : ((Phi f J Λ).obj F).map a (cl J F U s x) = cl J F U (pl J a s) x :=
  congrArg (fun t => t (ULift.up x)) ((pnt J c).toPresheafFiber_presheafFiberDesc
    (P := F.obj ⋙ toAb Λ) (fun X x => (pnt J c').toPresheafFiber X ((pHom J a).hom.app X x) _)
    (fun _ _ g y => ((pnt J c').toPresheafFiber_w g _ _).trans
      (congrArg ((pnt J c').toPresheafFiber _ · _) (fb_map_pl J a g y))) U s)
variable (V : (GeometricFibre₂ f φ₀).Etale)
theorem prod_ex (c : TestObjectOverScheme ι f) (a : ℕ) (s : Fin (a + 1) → (fb J c).obj V) :
    ∃! s₀ : (fb J c).obj (∏ᶜ fun _ : Fin (a + 1) => V), ∀ i, (fb J c).map (Pi.π _ i) s₀ = s i := by
  have h := (Types.isLimit_iff _).1 ⟨isLimitOfPreserves (fb J c)
    (limit.isLimit (Discrete.functor fun _ : Fin (a + 1) => V))⟩ (fun j => s j.as) (by
      rintro ⟨i⟩ ⟨j⟩ ⟨⟨⟨⟩⟩⟩
      exact (Discrete.functor (fun _ : Fin (a + 1) => V) ⋙ fb J c).map_id_apply _ _)
  obtain ⟨x, h₁, h₂⟩ := h
  exact ⟨x, fun i => h₁ ⟨i⟩, fun y hy => h₂ y fun j => hy j.as⟩
theorem cl_tup_eq_of_map_eq {c : TestObjectOverScheme ι f} {a : ℕ} {U U' : (GeometricFibre₂ f φ₀).Etale} (s : (fb J c).obj U) (s' : (fb J c).obj U')
    (x : Fin (a + 1) → (U ⟶ V)) (x' : Fin (a + 1) → (U' ⟶ V))
    (h : ∀ i, (fb J c).map (x i) s = (fb J c).map (x' i) s') :
    cl J _ U s (el Λ _ U (tup V x)) = cl J _ U' s' (el Λ _ U' (tup V x')) := by
  have k : ∀ {U : (GeometricFibre₂ f φ₀).Etale} (x : Fin (a + 1) → (U ⟶ V)), el Λ _ U (tup V x) =
      rr _ (Pi.lift x) (el Λ _ _ (tup V (Pi.π fun _ : Fin (a + 1) => V))) := fun x => by
    rw [rr_el_eq_el_map]
    exact congrArg _ (Subtype.ext (funext fun i => (CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π x i).symm))
  rw [k x, k x', germ_etaleRestrict, germ_etaleRestrict]
  congr 1
  refine (prod_ex J V c a fun i => (fb J c).map (x i) s).unique (fun i => ?_) fun i => ?_
  · rw [← Functor.map_comp_apply, CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π]
  · rw [← Functor.map_comp_apply, CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π, h]
theorem cl_im {c : TestObjectOverScheme ι f} {U U' : (GeometricFibre₂ f φ₀).Etale} (s : (fb J c).obj U) (s' : (fb J c).obj U') (h h') :
    cl J _ U s (el Λ (im V) U h) = cl J _ U' s' (el Λ (im V) U' h') := by
  let e : (fb J c).Elements := (fb J c).elementsMk U s
  let e' : (fb J c).Elements := (fb J c).elementsMk U' s'
  have h₁ := germ_etaleRestrict J _ (IsCofiltered.minToLeft e e').1 (IsCofiltered.min e e').2 (el Λ (im V) U h)
  have h₂ := germ_etaleRestrict J _ (IsCofiltered.minToRight e e').1 (IsCofiltered.min e e').2 (el Λ (im V) U' h')
  rw [(IsCofiltered.minToLeft e e').2, rr_el_eq_el_map] at h₁
  rw [(IsCofiltered.minToRight e e').2, rr_el_eq_el_map] at h₂
  exact h₁.symm.trans h₂
variable [(Phi f J Λ).Additive] [PreservesFiniteColimits (Phi f J Λ)]
def FunctorCechResolution : Res (TestObjectOverScheme ι f) := ((CechResolution Λ V).map (Phi f J Λ)).toRes
theorem theta {k₀ k : TestObjectOverScheme ι f ⥤ Type} (u : k₀ ⟶ k) (hu : ∀ c, Surjective (u.app c))
    (t : ∀ c, k₀.obj c → (fb J c).obj V)
    (ht : ∀ {c c'} (a : c ⟶ c') z, t c' (k₀.map a z) = pl J a (t c z))
    (z₀ : FreeAbelianFunctor.obj k ⟶ (Phi f J Λ).obj (Fr Λ (im V)))
    (hz : ∀ c y, ∃ U s h, z₀.app c (FreeAbelianGroup.of (ULift.up y)) = cl J _ U s (el Λ (im V) U h)) :
    ∃ θ : Res.Hom (nerve u hu) (FunctorCechResolution J V (Λ := Λ)), θ.z 0 = z₀ ∧
      ∀ a c (z : (cechNerveTuples u a).obj c) U s (x : Fin (a + 1) → (U ⟶ V)), (∀ i, (fb J c).map (x i) s = t c (z.1 i)) →
        (θ.x a).app c (FreeAbelianGroup.of (ULift.up z)) = cl J _ U s (el Λ _ U (tup V x)) := by
  choose σ hσ _ using prod_ex J V
  let x : ∀ a, FreeAbelianFunctor.obj (cechNerveTuples u a) ⟶ (Phi f J Λ).obj (Fr Λ (N V a)) := fun a =>
    z1Lift (h := cechNerveTuples u a ⋙ CategoryTheory.uliftFunctor.{1})
      (fun c z => cl J _ _ (σ c a fun i => t c (z.down.1 i)) (el Λ _ _ (tup V (Pi.π _))))
      fun {c c'} g z => by
        rw [map_germ_eq_germ_pullback]
        refine cl_tup_eq_of_map_eq J V _ _ _ _ fun i => ?_
        rw [hσ, fb_map_pl, hσ]; exact ht g _
  have hx : ∀ a c (z : (cechNerveTuples u a).obj c) U s (y : Fin (a + 1) → (U ⟶ V)),
      (∀ i, (fb J c).map (y i) s = t c (z.1 i)) →
      (x a).app c (FreeAbelianGroup.of (ULift.up z)) = cl J _ U s (el Λ _ U (tup V y)) :=
    fun a c z U s y h => (z1Lift_of _ _ c _).trans (cl_tup_eq_of_map_eq J V _ _ _ _ fun i => by rw [hσ, h])
  refine ⟨Res.Hom.mk' (r' := nerve u hu) (r := FunctorCechResolution J V) x z₀ ?_ fun a => ?_, rfl, hx⟩
  · refine z1_ext (h := cechNerveTuples u 0 ⋙ CategoryTheory.uliftFunctor.{1}) fun c z => ?_
    obtain ⟨U, s, h, e⟩ := hz c (u.app c (z.down.1 0))
    refine e.trans (Eq.trans ?_ (congrArg (((Phi f J Λ).map ((CechResolution Λ V).π 0)).app c)
      (hx 0 c z.down _ _ _ (hσ c 0 _)).symm))
    refine Eq.trans ?_ (cl_map J _ _ _ _).symm
    exact (cl_im J V _ _ _ _).trans (congrArg _ (freeEtaleSheaf_map_generator (nv (aug V) (aug_surj V)).ε _ _).symm)
  · have e : (FunctorCechResolution J V (Λ := Λ)).d a = ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) •
        (Phi f J Λ).map ((L Λ _).map ((fr Λ _).map ((nv (aug V) (aug_surj V)).f a i))) :=
      ((Phi f J Λ).map_comp _ _).symm.trans ((congrArg (Phi f J Λ).map (CV_differential_eq_alternating_sum Λ V a)).trans
        (((Phi f J Λ).map_sum _ _).trans (Finset.sum_congr rfl fun i _ => Functor.map_zsmul _)))
    refine (congrArg (· ≫ x a) ((nv u hu).res_d Φ₀ a)).trans (Eq.trans ?_ (congrArg (x (a + 1) ≫ ·) e).symm)
    refine (Preadditive.sum_comp _ _ _).trans (Eq.trans ?_ (Preadditive.comp_sum _ _ _).symm)
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (Preadditive.zsmul_comp _ _ _).trans
      ((congrArg _ ?_).trans (Preadditive.comp_zsmul _ _ _).symm)
    refine z1_ext (h := cechNerveTuples u (a + 1) ⋙ CategoryTheory.uliftFunctor.{1}) fun c z => ?_
    refine (hx a c (((nv u hu).f a i).app c z.down) _ (σ c (a + 1) fun i => t c (z.down.1 i))
      (Pi.π (fun _ : Fin (a + 2) => V) ∘ i.succAbove) fun j => hσ _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (((Phi f J Λ).map _).app c) (hx (a + 1) c z.down _ _ _ (hσ c _ _)).symm)
    refine Eq.trans ?_ (cl_map J _ _ _ _).symm
    exact congrArg _ (freeEtaleSheaf_map_generator ((nv (aug V) (aug_surj V)).f a i) _ (tup V (Pi.π fun _ : Fin (a + 2) => V))).symm
end CechResolutionComparison
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Function PadicHodge UnitarySimilitudeShimura
namespace PerfectRingCohomology
noncomputable section
namespace CechResolutionComparison
open EtaleSheafToFunctor
def pre {R S : Type} [CommRing R] [CommRing S] (m : Sp S ⟶ Sp R) : R →+* S := (Spec.preimage m).hom
theorem specMap_preimage₂ {R S : Type} [CommRing R] [CommRing S] (m : Sp S ⟶ Sp R) : spectrumMap₂ (pre m) = m :=
  Spec.map_preimage m
theorem pre_eq {R S : Type} [CommRing R] [CommRing S] {m : Sp S ⟶ Sp R} {φ : R →+* S} (h : spectrumMap₂ φ = m) :
    pre m = φ := congrArg CommRingCat.Hom.hom (Spec.map_injective ((specMap_preimage₂ m).trans h.symm))
theorem pre_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (ψ : S →+* T) (m : Sp S ⟶ Sp R) :
    pre (spectrumMap₂ ψ ≫ m) = ψ.comp (pre m) := pre_eq (by rw [ChartNerveMaps.specMap_comp₉, specMap_preimage₂])
section
variable {Y : Scheme.{0}}
theorem loc_label {Lab : Type} (U : Y.Etale) (u : U.left)
    (Q : Lab → ∀ (S : Type) [CommRing S], (Sp S ⟶ U.left) → Prop)
    (H : ∀ (S : Type) [CommRing S] (g : Sp S ⟶ U.left) (q : PrimeSpectrum S), ∃ h ∉ q.asIdeal, ∃ l,
      ∀ (S' : Type) [CommRing S'] (ψ : S →+* S'), IsUnit (ψ h) → Q l S' (spectrumMap₂ ψ ≫ g)) :
    ∃ (V : Y.Etale) (k : V ⟶ U), u ∈ Set.range k.left ∧
      ∃ l, ∀ (S : Type) [CommRing S] (g : Sp S ⟶ V.left), Q l S (g ≫ k.left) := by
  obtain ⟨S, g, hg, q, rfl⟩ : ∃ (S : CommRingCat.{0}) (g : Spec S ⟶ U.left) (_ : IsOpenImmersion g) (q : Spec S),
      g q = u := by
    obtain ⟨S, g, hg, hu, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := u) (U := ⊤) trivial
    exact ⟨S, g, hg, hu⟩
  obtain ⟨h, hq, l, hl⟩ := H S g q
  let a := algebraMap S (Localization.Away h)
  have : IsOpenImmersion (spectrumMap₂ a) := IsOpenImmersion.of_isLocalization h
  let k : Sp (Localization.Away h) ⟶ U.left := spectrumMap₂ a ≫ g
  refine ⟨Scheme.Etale.mk (k ≫ EtaleCohomologyTheory.eh U), EtaleCohomologyTheory.etaleHomMk k rfl, ?_, l, fun S' _ g' => ?_⟩
  · obtain ⟨q', hq'⟩ : q ∈ Set.range (PrimeSpectrum.comap a) := by
      rw [PrimeSpectrum.localization_away_comap_range _ h]; exact hq
    exact ⟨q', (Scheme.Hom.comp_apply _ _ _).trans (congrArg g hq')⟩
  · have := hl S' ((pre g').comp a) ((IsLocalization.Away.algebraMap_isUnit h).map (pre g'))
    have e : spectrumMap₂ ((pre g').comp a) ≫ g = g' ≫ k :=
      (congrArg (· ≫ g) ((ChartNerveMaps.specMap_comp₉ _ _).trans (congrArg (· ≫ spectrumMap₂ a) (specMap_preimage₂ g')))).trans (Category.assoc _ _ _)
    exact e ▸ this
theorem geo_pt {Z : Scheme.{0}} (u : Z) : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (g : Sp K ⟶ Z),
    u ∈ Set.range g := by
  refine ⟨AlgebraicClosure (Z.residueField u), inferInstance, inferInstance,
    spectrumMap₂ (algebraMap (Z.residueField u) _) ≫ Z.fromSpecResidueField u, default, ?_⟩
  exact (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply _ _)
theorem sub_of {Λ : Type} [CommRing Λ] (F : EtaleCohomologyTheory.Sh Λ Y) {U : Y.Etale}
    (h : ∀ (K : Type) [Field K], (Sp K ⟶ U.left) → False) (t t' : Sc F U) : t = t' :=
  (sec_empty F ⟨fun u => by obtain ⟨K, _, _, g, -⟩ := geo_pt u; exact h K g⟩).elim t t'
variable {X : Scheme.{0}} (b : Y ⟶ X) {R : Type} [CommRing R] (v : Sp R ⟶ X) [Etale v]
def E : Y.Etale := (EtaleCohomologyTheory.bcE b).obj (Scheme.Etale.mk v)
def pE : (E b v).left ⟶ Sp R := pullback.fst v b
theorem pE_comp_eq : pE b v ≫ v = EtaleCohomologyTheory.eh (E b v) ≫ b := pullback.condition
def lE {Z : Scheme.{0}} (y : Z ⟶ Sp R) (z : Z ⟶ Y) (h : y ≫ v = z ≫ b) : Z ⟶ (E b v).left :=
  pullback.lift y z h
theorem lE_p {Z : Scheme.{0}} (y : Z ⟶ Sp R) (z : Z ⟶ Y) (h) : lE b v y z h ≫ pE b v = y := pullback.lift_fst _ _ _
theorem lE_e {Z : Scheme.{0}} (y : Z ⟶ Sp R) (z : Z ⟶ Y) (h) : lE b v y z h ≫ EtaleCohomologyTheory.eh (E b v) = z :=
  pullback.lift_snd _ _ _
theorem E_ext {Z : Scheme.{0}} {m m' : Z ⟶ (E b v).left} (h : m ≫ pE b v = m' ≫ pE b v)
    (h' : m ≫ EtaleCohomologyTheory.eh (E b v) = m' ≫ EtaleCohomologyTheory.eh (E b v)) : m = m' := pullback.hom_ext h h'
variable {b v}
def rm {U : Y.Etale} (x : U ⟶ E b v) {S : Type} [CommRing S] (g : Sp S ⟶ U.left) : R →+* S :=
  pre (g ≫ x.left ≫ pE b v)
theorem specMap_inducedRingHom_comp {U : Y.Etale} (x : U ⟶ E b v) {S : Type} [CommRing S] (g : Sp S ⟶ U.left) :
    spectrumMap₂ (rm x g) ≫ v = g ≫ EtaleCohomologyTheory.eh U ≫ b := by
  rw [rm, specMap_preimage₂, Category.assoc, Category.assoc, pE_comp_eq, ← EtaleCohomologyTheory.e_w x, Category.assoc]
theorem inducedRingHom_comp {U V : Y.Etale} (k : V ⟶ U) (x : U ⟶ E b v) {S : Type} [CommRing S] (g : Sp S ⟶ V.left) :
    rm (k ≫ x) g = rm x (g ≫ k.left) := by simp only [rm, EtaleCohomologyTheory.e_comp_left, Category.assoc]
theorem rm_spm_comp {U : Y.Etale} (x : U ⟶ E b v) {S S' : Type} [CommRing S] [CommRing S'] (ψ : S →+* S')
    (g : Sp S ⟶ U.left) : rm x (spectrumMap₂ ψ ≫ g) = ψ.comp (rm x g) := by
  rw [rm, Category.assoc, pre_comp, rm]
variable (b v) in
theorem lift_cov (U : Y.Etale) {Z : Scheme.{0}} (g : Z ⟶ U.left) (y : Z ⟶ Sp R) (hy : y ≫ v = g ≫ EtaleCohomologyTheory.eh U ≫ b)
    {u} (hu : u ∈ Set.range g) : ∃ (V : Y.Etale) (k : V ⟶ U), u ∈ Set.range k.left ∧ Nonempty (V ⟶ E b v) := by
  refine ⟨Scheme.Etale.mk (pullback.fst (EtaleCohomologyTheory.eh U) (EtaleCohomologyTheory.eh (E b v)) ≫ EtaleCohomologyTheory.eh U),
    EtaleCohomologyTheory.etaleHomMk (pullback.fst _ _) rfl, ?_, ⟨EtaleCohomologyTheory.etaleHomMk (pullback.snd _ _) pullback.condition.symm⟩⟩
  obtain ⟨z, rfl⟩ := hu
  let m : Z ⟶ pullback (EtaleCohomologyTheory.eh U) (EtaleCohomologyTheory.eh (E b v)) :=
    pullback.lift g (lE b v y (g ≫ EtaleCohomologyTheory.eh U) (by rw [hy, Category.assoc])) (lE_e _ _ _ _ _).symm
  exact ⟨m z, (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun t : Z ⟶ U.left => t z) (pullback.lift_fst _ _ _))⟩
end
open Polynomial in
theorem roots {R : Type} [CommRing R] (M : ℕ) (hM : 0 < M) (d : ℕ) (T : Fin d → R) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B) (ρ : Fin d → B),
      (∀ i, ρ i ^ M = algebraMap R B (T i)) ∧
      ∀ (S : Type) [CommRing S] (ψ : R →+* S), IsUnit (M : S) → (∀ i, IsUnit (ψ (T i))) →
        (∀ a : S, ∃ r, r ^ M = a) → ∃ φ : B →+* S, φ.comp (algebraMap R B) = ψ := by
  induction d with
  | zero => exact ⟨R, _, _, inferInstance, Fin.elim0, fun i => i.elim0, fun S _ ψ _ _ _ => ⟨ψ, rfl⟩⟩
  | succ d ih =>
    obtain ⟨B, _, _, _, ρ, h₁, h₂⟩ := ih fun i => T i.succ
    let P : StandardEtalePair B := ⟨X ^ M - C (algebraMap R B (T 0)), monic_X_pow_sub_C _ hM.ne',
      derivative (X ^ M - C (algebraMap R B (T 0))), 1, 0, 1, by simp⟩
    let : Algebra R P.Ring := ((algebraMap B P.Ring).comp (algebraMap R B)).toAlgebra
    have : IsScalarTower R B P.Ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
    refine ⟨P.Ring, _, _, Algebra.Etale.comp R B P.Ring, Fin.cons P.X fun i => algebraMap B _ (ρ i), fun i => ?_,
      fun S _ ψ hu hT hr => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · have := P.hasMap_X.1
        simp only [P, map_sub, map_pow, aeval_X, aeval_C] at this
        exact sub_eq_zero.1 this
      · rw [Fin.cons_succ, ← map_pow, h₁]; rfl
    · obtain ⟨φ, hφ⟩ := h₂ S ψ hu (fun i => hT _) hr
      obtain ⟨r, hr⟩ := hr (ψ (T 0))
      let := φ.toAlgebra
      have hm : P.HasMap r := by
        constructor
        · simp only [P, map_sub, map_pow, aeval_X, aeval_C]
          rw [hr, ← hφ]; exact sub_self _
        · have : IsUnit r := (isUnit_pow_iff hM.ne').1 (hr ▸ hT 0)
          simpa [P, derivative_X_pow] using hu.mul (this.pow (M - 1))
      refine ⟨(P.lift r hm).toRingHom, RingHom.ext fun a => ?_⟩
      exact ((P.lift r hm).commutes (algebraMap R B a)).trans (RingHom.congr_fun hφ a)
theorem det_alt {R : Type} [CommRing R] {d : ℕ} (v : Fin (d + 2) → Fin (d + 1) → R) (c : Fin (d + 1) → R)
    (h : ∀ j, ∑ k, c k * v j k = 1) :
    ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • (Matrix.of fun j k => v (i.succAbove j) k).det = 0 := by
  let A : Matrix (Fin (d + 2)) (Fin (d + 2)) R := Matrix.of fun j => Fin.cons 1 (v j)
  let A' : Matrix (Fin (d + 2)) (Fin (d + 2)) R := A.updateCol 0 fun j => ∑ k, (Fin.cons 0 c : Fin (d + 2) → R) k • A j k
  have e : A' = A := by
    ext j k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [A', A, Fin.sum_univ_succ, h]
    · simp [A']
  have z : A.det = 0 := by
    rw [← e, Matrix.det_updateCol_sum]; simp
  rw [Matrix.det_succ_column_zero] at z
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) z
  simp only [A, Matrix.of_apply, Fin.cons_zero, mul_one, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl
theorem det_cons {R : Type} [CommRing R] {d : ℕ} (b : Fin (d + 1) → Fin d → R) :
    (Matrix.of fun j => (Fin.cons 1 (b j) : Fin (d + 1) → R)).det =
      (Matrix.of fun j i : Fin d => b j.succ i - b 0 i).det := by
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) R := Matrix.of fun j => Fin.cons 1 (b j)
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
    Matrix.of (Fin.cons (A 0) fun j => Fin.cons 0 fun i => b j.succ i - b 0 i)
  have : A.det = B.det := Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun _ => 1) 0 rfl
    fun j k => Fin.cases (by simp [B]) (fun j => Fin.cases (by simp [A, B]) (fun k => by simp [A, B]) k) j
  rw [this, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [A, B]
  rfl
end CechResolutionComparison
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Function PadicHodge UnitarySimilitudeShimura
namespace PerfectRingCohomology
noncomputable section
namespace CechResolutionComparison
variable {Λ : Type} [CommRing Λ] {Y : Scheme.{0}}
theorem range_comp {U V W : Y.Etale} (k : V ⟶ U) (k' : W ⟶ V) {v} (h : v ∈ Set.range k'.left) :
    k.left v ∈ Set.range (k' ≫ k).left := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w, Scheme.Hom.comp_apply _ _ _⟩
theorem sigma0 (V₁ : Y.Etale)
    (h : ∀ (U : Y.Etale) (u : U.left), ∃ (V : Y.Etale) (k : V ⟶ U), u ∈ Set.range k.left ∧ Nonempty (V ⟶ V₁)) :
    ∃ σ : EtaleCohomologyTheory.one Λ Y ⟶ Fr Λ (im V₁), ∀ U h, ap σ U (cs (ModuleCat.of Λ Λ) U (1 : Λ)) = el Λ (im V₁) U h := by
  obtain ⟨s, h₁, h₂⟩ := loc (N := (Functor.const _).obj PUnit) (F := Fr Λ (im V₁))
    (fun U _ t => ∃ h, t = el Λ (im V₁) U h)
    (fun g _ _ ⟨h, e⟩ => ⟨_, e ▸ rr_el_eq_el_map g h⟩) (fun _ _ _ _ ⟨⟨_⟩, e⟩ ⟨⟨_⟩, e'⟩ => e.trans e'.symm)
    fun U _ u => by
      obtain ⟨V, k, hu, hV⟩ := h U u
      exact ⟨V, k, hu, _, ⟨hV⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := one_lift (fun U => s U PUnit.unit) fun g => h₁ g _
  exact ⟨σ, fun U h => (hσ U).trans (h₂ U _ _ ⟨h, rfl⟩)⟩
variable (Λ) in
def sg {d : ℕ} (I : Fin (d + 1) → Fin (d + 1)) : Λ :=
  (Matrix.of fun j k => (Pi.single (I j) 1 : Fin (d + 1) → Λ) k).det
theorem sign_id_eq_one {d : ℕ} : sg Λ (id : Fin (d + 1) → _) = 1 := by
  rw [← Matrix.det_one (n := Fin (d + 1)), sg]
  congr 1; ext j k; simp [Pi.single_apply, Matrix.one_apply, eq_comm]
theorem sign_eq_zero_of_not_surjective {d : ℕ} {I : Fin (d + 1) → Fin (d + 1)} (h : ¬ Surjective I) : sg Λ I = 0 := by
  obtain ⟨k, hk⟩ := not_forall.1 h
  exact Matrix.det_eq_zero_of_column_eq_zero k fun j => Pi.single_eq_of_ne (fun e => hk ⟨j, e.symm⟩) _
theorem sg_alternating_sum_eq_zero {d : ℕ} (I : Fin (d + 2) → Fin (d + 1)) :
    ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • sg Λ (I ∘ i.succAbove) = 0 :=
  det_alt (fun j => Pi.single (I j) 1) 1 fun j => by simp [Pi.single_apply]
variable {X : Scheme.{0}} {b : Y ⟶ X} {R : Type} [CommRing R] {v : Sp R ⟶ X} [Etale v]
  {d : ℕ} (e : Fin (d + 1) → R)
def QI {a : ℕ} {U : Y.Etale} (I : Fin (a + 1) → Fin (d + 1)) (x : Fin (a + 1) → (U ⟶ E b v)) : Prop :=
  ∀ (S : Type) [CommRing S] (g : Sp S ⟶ U.left) k, rm (x k) g (e (I k)) = 1
variable {e} (he : CompleteOrthogonalIdempotents e) (V₂ : Y.Etale)
  (hV : ∀ (U : Y.Etale) (K : Type) [Field K] [IsAlgClosed K] (g : Sp K ⟶ U.left) (x : Fin (d + 1) → (R →+* K)),
    (∀ j, spectrumMap₂ (x j) ≫ v = g ≫ EtaleCohomologyTheory.eh U ≫ b) → (∀ j, x j (e j) = 1) → ∀ u ∈ Set.range g,
    ∃ (V : Y.Etale) (k : V ⟶ U), u ∈ Set.range k.left ∧ Nonempty (V ⟶ V₂))
theorem QI.res {a : ℕ} {U V : Y.Etale} {I : Fin (a + 1) → Fin (d + 1)} {x : Fin (a + 1) → (U ⟶ E b v)}
    (h : QI e I x) (k : V ⟶ U) : QI e I fun j => k ≫ x j := fun S _ g j => by rw [inducedRingHom_comp]; exact h S _ j
include he hV
theorem exists_local_QI {a : ℕ} {U : Y.Etale} (x : Fin (a + 1) → (U ⟶ E b v)) (u : U.left) :
    ∃ (V : Y.Etale) (k : V ⟶ U), u ∈ Set.range k.left ∧
      ∃ I, QI e I (fun j => k ≫ x j) ∧ (Surjective I → Nonempty (V ⟶ V₂)) := by
  obtain ⟨V, k, ⟨u', rfl⟩, I, hI⟩ := loc_label U u
    (fun (I : Fin (a + 1) → Fin (d + 1)) S _ g => ∀ j, rm (x j) g (e (I j)) = 1) fun S _ g q => by
      have : ∀ j, ∃ i, rm (x j) g (e i) ∉ q.asIdeal := fun j => by
        by_contra! hc
        refine q.isPrime.one_notMem ?_
        rw [← (he.map (rm (x j) g)).complete]
        exact Ideal.sum_mem _ fun i _ => hc i
      choose I hI using this
      refine ⟨∏ j, rm (x j) g (e (I j)), fun h => ?_, I, fun S' _ ψ hψ j => ?_⟩
      · obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
        exact hI j hj
      · rw [map_prod] at hψ
        rw [rm_spm_comp]
        exact (IsIdempotentElem.iff_eq_one_of_isUnit
          (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) hψ)).1
          (((he.idem (I j)).map (rm (x j) g)).map ψ)
  have hQ : QI e I fun j => k ≫ x j := fun S _ g j => by rw [inducedRingHom_comp]; exact hI S g j
  by_cases hs : Surjective I
  · obtain ⟨K, _, _, g, hg⟩ := geo_pt u'
    choose σ hσ using hs
    obtain ⟨W, k', hw, hW⟩ := hV V K g (fun j => rm (k ≫ x (σ j)) g) (fun j => specMap_inducedRingHom_comp _ _)
      (fun j => by have := hQ K g (σ j); rwa [hσ] at this) u' hg
    exact ⟨W, k' ≫ k, range_comp k k' hw, I, by simpa only [Category.assoc] using hQ.res k', fun _ => hW⟩
  · exact ⟨V, k, ⟨u', rfl⟩, I, hQ, fun h => (hs h).elim⟩
theorem sign : ∃ s : Fr Λ (N (E b v) d) ⟶ Fr Λ (im V₂),
    (∀ U (x : Fin (d + 2) → (U ⟶ E b v)), ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) •
      ap s U (el Λ _ U (tup _ (x ∘ i.succAbove))) = 0) ∧
    ∀ U x h, QI e id x → ap s U (el Λ _ U (tup _ x)) = el Λ (im V₂) U h := by
  obtain ⟨s, hs⟩ := loc_fr (N := N (E b v) d) (F := Fr Λ (im V₂))
    (fun U x t => ∃ I, QI e I x.1 ∧ ((∃ h, t = sg Λ I • el Λ (im V₂) U h) ∨ (sg Λ I = 0 ∧ t = 0)))
    (fun g x t ⟨I, hI, h⟩ => ⟨I, hI.res g, h.imp (fun ⟨h, e⟩ => ⟨_, by rw [e, map_smul, rr_el_eq_el_map]⟩)
      fun h => ⟨h.1, by rw [h.2, map_zero]⟩⟩)
    (fun U x t t' ⟨I, hI, h⟩ ⟨I', hI', h'⟩ => by
      by_cases hc : I = I'
      · subst hc
        rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases h' with ⟨h', rfl⟩ | ⟨h', rfl⟩
        · cases h; cases h'; rfl
        · rw [h', zero_smul]
        · rw [h, zero_smul]
        · rfl
      · obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
        refine sub_of _ (fun K _ g => ?_) _ _
        have := congrArg (rm (x.1 j) g) (he.ortho hj)
        rw [map_mul, hI K g j, hI' K g j, map_zero, one_mul] at this
        exact one_ne_zero this)
    fun U x u => by
      obtain ⟨V, k, hu, I, hI, hV⟩ := exists_local_QI he V₂ hV x.1 u
      by_cases hs : Surjective I
      · exact ⟨V, k, hu, _, I, hI, .inl ⟨⟨hV hs⟩, rfl⟩⟩
      · exact ⟨V, k, hu, _, I, hI, .inr ⟨sign_eq_zero_of_not_surjective hs, rfl⟩⟩
  refine ⟨s, fun U x => ext_loc _ fun u => ?_, fun U x h hx =>
    hs U _ _ ⟨id, hx, .inl ⟨h, by rw [sign_id_eq_one, one_smul]⟩⟩⟩
  obtain ⟨V, k, hu, I, hI, hV⟩ := exists_local_QI he V₂ hV x u
  refine ⟨V, k, hu, ?_⟩
  rw [map_zero, map_sum]
  simp only [map_zsmul, ← apply_etaleRestrict, rr_el_eq_el_map]
  by_cases h : Nonempty (V ⟶ V₂)
  · have := fun i : Fin (d + 2) => hs V ((N (E b v) d).map k.op (tup _ (x ∘ i.succAbove))) _
      ⟨I ∘ i.succAbove, fun S _ g j => hI S g _, .inl ⟨⟨h⟩, rfl⟩⟩
    simp only [this, ← smul_assoc, ← Finset.sum_smul]
    rw [sg_alternating_sum_eq_zero, zero_smul]
  · have := fun i : Fin (d + 2) => hs V ((N (E b v) d).map k.op (tup _ (x ∘ i.succAbove))) 0
      ⟨I ∘ i.succAbove, fun S _ g j => hI S g _, .inr ⟨sign_eq_zero_of_not_surjective fun hc => h (hV hc.of_comp), rfl⟩⟩
    simp only [this, smul_zero, Finset.sum_const_zero]
end CechResolutionComparison
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Function PadicHodge UnitarySimilitudeShimura
namespace PerfectRingCohomology
noncomputable section
namespace CechResolutionComparison
variable {Λ : Type} [CommRing Λ] {Y : Scheme.{0}} {Ω : Type} [Field Ω] {M : ℕ} [NeZero M] {ω : Ω}
theorem pow_zmod_val_add₂ {S : Type} [CommRing S] {z : S} (h : z ^ M = 1) (a b : ZMod M) :
    z ^ (a + b).val = z ^ a.val * z ^ b.val := (AddChar.zmodChar M h).map_add_eq_mul a b
theorem pow_zmod_val_inj_of_isPrimitiveRoot {S : Type} [CommRing S] {z : S} (h : IsPrimitiveRoot z M) {a b : ZMod M}
    (e : z ^ a.val = z ^ b.val) : a = b := ZMod.val_injective M (h.pow_inj a.val_lt b.val_lt e)
open Polynomial in
theorem root_loc (hω : IsPrimitiveRoot ω M) {S : Type} [CommRing S] (φ : Ω →+* S) {r : S} (hr : r ^ M = 1)
    (q : PrimeSpectrum S) : ∃ h ∉ q.asIdeal, ∃ a : ZMod M, h * (r - φ ω ^ a.val) = 0 := by
  classical
  have e := congrArg (eval₂RingHom φ r) (X_pow_sub_C_eq_prod hω (NeZero.pos M) (one_pow M))
  simp only [map_prod, map_sub, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C, map_one, hr, sub_self, mul_one] at e
  have := q.isPrime
  obtain ⟨i, hi, hq⟩ := Ideal.IsPrime.prod_mem_iff.1 (e ▸ q.asIdeal.zero_mem)
  refine ⟨∏ j ∈ (Finset.range M).erase i, (r - φ ω ^ j), fun h => ?_, i, ?_⟩
  · obtain ⟨j, hj, hq'⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
    have hu : IsUnit (ω ^ j - ω ^ i) := (sub_ne_zero.2 fun h =>
      hji (hω.pow_inj (Finset.mem_range.1 hj) (Finset.mem_range.1 hi) h)).isUnit
    refine this.ne_top (Ideal.eq_top_of_isUnit_mem _ ?_ (hu.map φ))
    simpa using q.asIdeal.sub_mem hq hq'
  · rw [ZMod.val_cast_of_lt (Finset.mem_range.1 hi), Finset.prod_erase_mul _ _ hi, ← e]
variable {X : Scheme.{0}} {b : Y ⟶ X} {B : Type} [CommRing B] {v : Sp B ⟶ X} [Etale v]
  {d : ℕ} (ρ : Fin d → B) (b' : Y ⟶ Sp Ω)
def om {U : Y.Etale} {S : Type} [CommRing S] (g : Sp S ⟶ U.left) : Ω →+* S := pre (g ≫ EtaleCohomologyTheory.eh U ≫ b')
theorem om_comp_left {U V : Y.Etale} (k : V ⟶ U) {S : Type} [CommRing S] (g : Sp S ⟶ V.left) :
    om b' (g ≫ k.left) = om b' g := by rw [om, om, ← EtaleCohomologyTheory.e_w k, Category.assoc, Category.assoc]
theorem om_spm_comp {U : Y.Etale} {S S' : Type} [CommRing S] [CommRing S'] (ψ : S →+* S')
    (g : Sp S ⟶ U.left) : om b' (spectrumMap₂ ψ ≫ g) = ψ.comp (om b' g) := by
  rw [om, Category.assoc, pre_comp, om]
variable (ω) in
def RootsDifferByRootsOfUnity {n : ℕ} {U : Y.Etale} (a : Fin (n + 1) → Fin d → ZMod M) (x : Fin (n + 1) → (U ⟶ E b v)) : Prop :=
  ∀ (S : Type) [CommRing S] (g : Sp S ⟶ U.left) j j' i,
    rm (x j) g (ρ i) * om b' g ω ^ (a j' i).val = rm (x j') g (ρ i) * om b' g ω ^ (a j i).val
theorem RootsDifferByRootsOfUnity.res {n : ℕ} {U V : Y.Etale} {a : Fin (n + 1) → Fin d → ZMod M} {x : Fin (n + 1) → (U ⟶ E b v)}
    (h : RootsDifferByRootsOfUnity ω ρ b' a x) (k : V ⟶ U) : RootsDifferByRootsOfUnity ω ρ b' a fun j => k ≫ x j := fun S _ g j j' i => by
  rw [inducedRingHom_comp, inducedRingHom_comp, ← om_comp_left b' k]; exact h S _ j j' i
variable (hω : IsPrimitiveRoot ω M) (hu : ∀ i, IsUnit (ρ i))
  (hT : ∀ (S : Type) [CommRing S] (y y' : B →+* S), spectrumMap₂ y ≫ v = spectrumMap₂ y' ≫ v → ∀ i, y (ρ i) ^ M = y' (ρ i) ^ M)
include hω hu hT
theorem exists_local_QK {n : ℕ} {U : Y.Etale} (x : Fin (n + 1) → (U ⟶ E b v)) (u : U.left) :
    ∃ (V : Y.Etale) (k : V ⟶ U), u ∈ Set.range k.left ∧ ∃ a : Fin (n + 1) → Fin d → ZMod M,
      RootsDifferByRootsOfUnity ω ρ b' a fun j => k ≫ x j := by
  obtain ⟨V, k, hk, a, ha⟩ := loc_label U u
    (fun (a : Fin (n + 1) → Fin d → ZMod M) S _ g =>
      ∀ j i, rm (x j) g (ρ i) = rm (x 0) g (ρ i) * om b' g ω ^ (a j i).val) fun S _ g q => by
      have : ∀ j i, ∃ h ∉ q.asIdeal, ∃ a : ZMod M,
          h * (rm (x j) g (ρ i) - rm (x 0) g (ρ i) * om b' g ω ^ a.val) = 0 := fun j i => by
        obtain ⟨w, hw⟩ := (hu i).map (rm (x 0) g)
        obtain ⟨h, h₁, a, h₂⟩ := root_loc hω (om b' g) (r := rm (x j) g (ρ i) * ↑w⁻¹) (by
          rw [mul_pow, hT S _ (rm (x 0) g) ((specMap_inducedRingHom_comp _ _).trans (specMap_inducedRingHom_comp _ _).symm), ← hw, ← mul_pow,
            Units.mul_inv, one_pow]) q
        refine ⟨h, h₁, a, ?_⟩
        rw [← hw]
        linear_combination (w : S) * h₂ - h * rm (x j) g (ρ i) * w.inv_mul
      choose h h₁ a h₂ using this
      refine ⟨∏ z : Fin (n + 1) × Fin d, h z.1 z.2, fun hc => ?_, a, fun S' _ ψ hψ j i => ?_⟩
      · obtain ⟨z, -, hz⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 hc
        exact h₁ _ _ hz
      · rw [map_prod] at hψ
        have := congrArg ψ (h₂ j i)
        rw [map_mul, map_zero, (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun z : Fin (n + 1) × Fin d =>
          ψ (h z.1 z.2)) (Finset.mem_univ (j, i))) hψ).mul_right_eq_zero, map_sub, sub_eq_zero] at this
        rw [rm_spm_comp, rm_spm_comp, om_spm_comp]
        simpa using this
  refine ⟨V, k, hk, a, fun S _ g j j' i => ?_⟩
  rw [inducedRingHom_comp, inducedRingHom_comp, ← om_comp_left b' k, ha S _ j i, ha S _ j' i]
  ring
theorem kappa (Mo : ModuleCat.{0} Λ) (μ : ZMod M →+ Mo) :
    ∃ κ : Fr Λ (N (E b v) d) ⟶ (EtaleCohomologyTheory.cst Λ Y).obj Mo,
    (∀ U (x : Fin (d + 2) → (U ⟶ E b v)), ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) •
      ap κ U (el Λ _ U (tup _ (x ∘ i.succAbove))) = 0) ∧
    ∀ U x (a : Fin (d + 1) → Fin d → ZMod M), RootsDifferByRootsOfUnity ω ρ b' a x → ap κ U (el Λ _ U (tup _ x)) =
      cs Mo U (μ (Matrix.of fun j i : Fin d => a j.succ i - a 0 i).det) := by
  obtain ⟨κ, hκ⟩ := loc_fr (N := N (E b v) d) (F := (EtaleCohomologyTheory.cst Λ Y).obj Mo)
    (fun U x t => ∃ a : Fin (d + 1) → Fin d → ZMod M, RootsDifferByRootsOfUnity ω ρ b' a x.1 ∧
      t = cs Mo U (μ (Matrix.of fun j i : Fin d => a j.succ i - a 0 i).det))
    (fun g x t ⟨a, ha, h⟩ => ⟨a, ha.res ρ b' g, by rw [h, rr_cs_eq_cs]⟩)
    (fun U x t t' ⟨a, ha, h⟩ ⟨a', ha', h'⟩ => by
      by_cases hc : ∀ (j i : Fin d), a j.succ i - a 0 i = a' j.succ i - a' 0 i
      · rw [h, h']; simp only [hc]
      · refine sub_of _ (fun K _ g => hc fun j i => ?_) _ _
        have hz := hω.map_of_injective (om b' g).injective
        have e : a j.succ i + a' 0 i = a' j.succ i + a 0 i := by
          refine pow_zmod_val_inj_of_isPrimitiveRoot hz ?_
          rw [pow_zmod_val_add₂ hz.pow_eq_one, pow_zmod_val_add₂ hz.pow_eq_one]
          refine mul_left_cancel₀ ((hu i).map (rm (x.1 0) g)).ne_zero ?_
          linear_combination (-om b' g ω ^ (a' 0 i).val) * ha K g j.succ 0 i +
            om b' g ω ^ (a 0 i).val * ha' K g j.succ 0 i
        linear_combination e)
    fun U x u => by
      obtain ⟨V, k, hu, a, ha⟩ := exists_local_QK ρ b' hω hu hT x.1 u
      exact ⟨V, k, hu, _, a, ha, rfl⟩
  refine ⟨κ, fun U x => ext_loc _ fun u => ?_, fun U x a hx => hκ U _ _ ⟨a, hx, rfl⟩⟩
  obtain ⟨V, k, hu, a, ha⟩ := exists_local_QK ρ b' hω hu hT x u
  refine ⟨V, k, hu, ?_⟩
  rw [map_zero, map_sum]
  simp only [map_zsmul, ← apply_etaleRestrict, rr_el_eq_el_map]
  have := fun i : Fin (d + 2) => hκ V ((N (E b v) d).map k.op (tup _ (x ∘ i.succAbove))) _
    ⟨a ∘ i.succAbove, fun S _ g j j' => ha S g _ _, rfl⟩
  simp only [this, ← det_cons]
  have z := det_alt (fun j => (Fin.cons 1 (a j) : Fin (d + 1) → ZMod M)) (Fin.cons 1 0) fun j => by
    simp [Fin.sum_univ_succ]
  have := congrArg (fun m => ts ((Functor.const _).obj Mo) V (μ m)) z
  simp only [map_sum, map_zsmul, map_zero] at this
  exact this
end CechResolutionComparison
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite Function PadicHodge UnitarySimilitudeShimura
namespace PerfectRingCohomology
noncomputable section
namespace CechResolutionComparison
open EtaleSheafToFunctor
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀)
theorem perfectTestObject_algebraMap_injective (c : PerfectTestObject p) : Injective (algebraMap c.A (TestRingInvertP c)) := U.inj_loc _ c.tz.td
def sl {c : TestObjectOverScheme ι f} {U : (GeometricFibre₂ f φ₀).Etale} (s : (fb J c).obj U) : Sp (TestRingInvertP c.1) ⟶ U.left := s.down.left
theorem sl_comp_eh_eq_y {c : TestObjectOverScheme ι f} {U : (GeometricFibre₂ f φ₀).Etale} (s : (fb J c).obj U) : sl J s ≫ EtaleCohomologyTheory.eh U = y J c :=
  Over.w s.down
theorem piece_cov (c : TestObjectOverScheme ι f) {U : (GeometricFibre₂ f φ₀).Etale} (s : (fb J c).obj U) (P : ∀ V, (V ⟶ U) → Prop)
    (hP : ∀ u : U.left, ∃ (V : (GeometricFibre₂ f φ₀).Etale) (k : V ⟶ U), u ∈ Set.range k.left ∧ P V k)
    (q : PrimeSpectrum c.1.A) : ∃ (c' : TestObjectOverScheme ι f) (a : c ⟶ c') (q' : PrimeSpectrum c'.1.A),
      PrimeSpectrum.comap a.1.g q' = q ∧ ∃ (V : (GeometricFibre₂ f φ₀).Etale) (k : V ⟶ U) (s' : (fb J c').obj V),
        P V k ∧ (fb J c').map k s' = pl J a s := by
  choose V k hk hV using hP
  obtain ⟨n, e, i, he, hl⟩ := (PerfectTestObject.splitP c.1 (TestRingInvertP c.1)).fam U.left
    (fun i => pullback (k i).left (sl J s)) (fun i => pullback.snd (k i).left (sl J s))
    (fun i => inferInstance) (fun q => by
      obtain ⟨v, hv⟩ := hk ((sl J s) q)
      obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback v q hv
      exact ⟨_, z, hz⟩)
  choose ε hε _ using fun j => PerfectTestObject.existsUnique_idempotent_of_localizationAway c.1 (TestRingInvertP c.1) (e j) (he.idem j)
  obtain ⟨j, hj⟩ : ∃ j, c.1.sh (ε j) ∉ q.asIdeal := by
    by_contra! hc
    refine q.isPrime.one_notMem ?_
    have : ∑ j, c.1.sh (ε j) = 1 := perfectTestObject_algebraMap_injective c.1 (by
      rw [map_sum, map_one, ← he.complete]; exact Finset.sum_congr rfl fun j _ => (hε j).2)
    exact this ▸ Ideal.sum_mem _ fun j _ => hc j
  obtain ⟨c', a, -, -, hs, hker, -⟩ := (piece (p := p)).ob c.1 (ε j) (hε j).1
  have h1 : a.g (c.1.sh (ε j)) = 1 := by
    have : 1 - c.1.sh (ε j) ∈ RingHom.ker a.g := hker ▸ Ideal.mem_span_singleton_self _
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
    exact this.symm
  obtain ⟨q', hq'⟩ : q ∈ Set.range (PrimeSpectrum.comap a.g) := by
    rw [range_comap_of_surjective _ _ hs, hker, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
      Ideal.span_singleton_le_iff_mem]
    refine (q.isPrime.mem_or_mem (show c.1.sh (ε j) * (1 - c.1.sh (ε j)) ∈ q.asIdeal from ?_)).resolve_left hj
    rw [mul_sub, mul_one, ((hε j).1.map c.1.sh).eq, sub_self]; exact zero_mem _
  obtain ⟨z, hz⟩ := hl j (.of (TestRingInvertP c')) (CommRingCat.ofHom (gP a)) (by
    change IsUnit (gP a (e j))
    rw [← (hε j).2, awayTransitionMap_algebraMap, h1, map_one]; exact isUnit_one)
  let c'' : TestObjectOverScheme ι f := CategoryTheory.Functor.Elements.mk (F := pt ι f) (obj := c') ((pt ι f).map a c.2)
  let a' : c ⟶ c'' := ⟨a, rfl⟩
  have w : (z ≫ pullback.fst _ _) ≫ (k (i j)).left = spectrumMap₂ (gP a) ≫ (sl J s) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hz]
  refine ⟨c'', a', q', hq', V (i j), k (i j), ULift.up (Over.homMk (z ≫ pullback.fst _ _) ?_), hV _, fibreFunctor_ext₂ J w⟩
  have w' : (z ≫ pullback.fst (k (i j)).left (sl J s)) ≫ EtaleCohomologyTheory.eh (V (i j)) = (spectrumMap₂ (gP a) ≫ sl J s) ≫ EtaleCohomologyTheory.eh U := by
    rw [← EtaleCohomologyTheory.e_w (k (i j)), ← Category.assoc, w]
  exact w'.trans (sl_comp_eh_eq_y J (pl J a' s))
variable {R : Type} [CommRing R] (v : Sp R ⟶ X) [Etale v]
variable (f φ₀) in
abbrev AffineGeometricFibre : (GeometricFibre₂ f φ₀).Etale := E (pullback.fst f (spectrumMap₂ φ₀)) v
def rl {c : TestObjectOverScheme ι f} (s : (fb J c).obj (AffineGeometricFibre f φ₀ v)) : R →+* TestRingInvertP c.1 := pre ((sl J s) ≫ pE _ v)
theorem affineGeometricFibre_point_inj {c : TestObjectOverScheme ι f} {s s' : (fb J c).obj (AffineGeometricFibre f φ₀ v)} (h : rl J v s = rl J v s') : s = s' :=
  fibreFunctor_ext₂ J (E_ext _ v ((specMap_preimage₂ _).symm.trans ((congrArg spectrumMap₂ h).trans (specMap_preimage₂ _)))
    ((sl_comp_eh_eq_y J s).trans (sl_comp_eh_eq_y J s').symm))
theorem rl_pl_eq_gP_comp_rl {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') (s : (fb J c).obj (AffineGeometricFibre f φ₀ v)) :
    rl J v (pl J a s) = (gP a.1).comp (rl J v s) :=
  (congrArg pre (Category.assoc _ _ _)).trans (pre_comp _ _)
theorem rl_fb_map_eq_rm_sl {c : TestObjectOverScheme ι f} {U : (GeometricFibre₂ f φ₀).Etale} (x : U ⟶ AffineGeometricFibre f φ₀ v) (s : (fb J c).obj U) :
    rl J v ((fb J c).map x s) = rm x (sl J s) := congrArg pre (Category.assoc _ _ _)
def tE {c : TestObjectOverScheme ι f} (φ : R →+* TestRingInvertP c.1) (h : spectrumMap₂ φ ≫ v = spectrumMap₂ (algebraMap c.1.A (TestRingInvertP c.1)) ≫ c.2.1) :
    (fb J c).obj (AffineGeometricFibre f φ₀ v) :=
  ULift.up (Over.homMk (lE _ v (spectrumMap₂ φ) (y J c) (h.trans (pullback.lift_fst _ _ _).symm)) (lE_e _ _ _ _ _))
theorem rl_tE_eq_self {c : TestObjectOverScheme ι f} (φ : R →+* TestRingInvertP c.1) (h) : rl J v (tE J v φ h) = φ := pre_eq (lE_p _ _ _ _ _).symm
theorem fib_w {c : TestObjectOverScheme ι f} {R : Type} [CommRing R] {v : Sp R ⟶ X} (z : (fib ι f v).obj c) :
    spectrumMap₂ ((algebraMap c.1.A (TestRingInvertP c.1)).comp z.1) ≫ v = spectrumMap₂ (algebraMap c.1.A (TestRingInvertP c.1)) ≫ c.2.1 := by
  rw [ChartNerveMaps.specMap_comp₉, Category.assoc]; exact congrArg _ z.2
theorem gP_comp_algebraMap {c c' : PerfectTestObject p} (a : c ⟶ c') :
    (gP a).comp (algebraMap _ _) = (algebraMap _ _).comp a.g := RingHom.ext (awayTransitionMap_algebraMap a)
variable {W : Type} [CommRing W] (vW : Sp W ⟶ X) (B : Type) [CommRing B] [Algebra W B]
variable (ι f) in
def hB : TestObjectOverScheme ι f ⥤ Type where
  obj c := {z : (fib ι f vW).obj c × (B →+* TestRingInvertP c.1) //
    z.2.comp (algebraMap W B) = (algebraMap c.1.A (TestRingInvertP c.1)).comp z.1.1}
  map a := TypeCat.ofHom fun z => ⟨⟨(fib ι f vW).map a z.1.1, (gP a.1).comp z.1.2⟩, by
    rw [RingHom.comp_assoc, z.2, ← RingHom.comp_assoc, gP_comp_algebraMap]; rfl⟩
  map_id c := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    refine Subtype.ext (Prod.ext ((fib ι f vW).map_id_apply _ _) ?_)
    change (gP (𝟙 c.1)).comp _ = _
    rw [gP_map_id]; rfl
  map_comp a b := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    refine Subtype.ext (Prod.ext ((fib ι f vW).map_comp_apply _ _ _) ?_)
    change (gP (a.1 ≫ b.1)).comp _ = _
    rw [gP_map_comp]; rfl
variable (ι f) in
def uB : hB ι f vW B ⟶ fib ι f vW where
  app _ := TypeCat.ofHom fun z => z.1.1
  naturality _ _ _ := rfl
theorem spm_comp_vW_eq_of_hB_obj {c : TestObjectOverScheme ι f} (z : (hB ι f vW B).obj c) : spectrumMap₂ z.1.2 ≫ spectrumMap₂ (algebraMap W B) ≫ vW =
    spectrumMap₂ (algebraMap c.1.A (TestRingInvertP c.1)) ≫ c.2.1 := by
  rw [← Category.assoc, ← ChartNerveMaps.specMap_comp₉, z.2, fib_w]
variable {vW B}
theorem exists_algebraMap_eq_of_pow_eq_algebraMap_hB {c : TestObjectOverScheme ι f} (z : (hB ι f vW B).obj c) {M : ℕ} (hM : 0 < M) {r : B} {t : W}
    (h : r ^ M = algebraMap W B t) : ∃ x, algebraMap c.1.A (TestRingInvertP c.1) x = z.1.2 r := by
  have := (c.1.genA.loc (TestRingInvertP c.1)).2.2.1
  refine IsIntegrallyClosedIn.algebraMap_eq_of_integral (IsIntegral.of_pow hM ?_)
  rw [← map_pow, h, show z.1.2 (algebraMap W B t) = _ from RingHom.congr_fun z.2 t]
  exact isIntegral_algebraMap
theorem exists_root_of_isAbsolutelyIntegrallyClosed {S : Type} [CommRing S] (h : IsAbsolutelyIntegrallyClosed₂ S) {M : ℕ} (hM : 0 < M) (a : S) : ∃ r, r ^ M = a := by
  nontriviality S
  obtain ⟨r, hr⟩ := h _ (Polynomial.monic_X_pow_sub_C a hM.ne') (by rwa [Polynomial.natDegree_X_pow_sub_C])
  exact ⟨r, by simpa [sub_eq_zero] using hr⟩
theorem lc_const (c : PerfectTestObject p) (ζ : PadicComplexIntegers₃ p) {n : ℕ} (m : ZMod (p ^ n)) :
    c.zp ζ (LocallyConstant.const _ m) = c.o ζ ^ m.val := PerfectTestObject.lc_eq fun _ => PerfectTestObject.Near.refl _
theorem rootOfUnityPow_naturality {c c' : PerfectTestObject p} (a : c ⟶ c') (ζ : PadicComplexIntegers₃ p) {n : ℕ}
    (m : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) : a.g (c.zp ζ m) = c'.zp ζ (a.lc m) := by
  refine ((lc c).nat c' a _ _ c.θ c'.θ a.g a.hθ _ _ m).trans ?_
  refine congrArg (c'.lc c'.θ · (a.lc m)) (funext fun b => ?_)
  exact (map_pow _ _ _).trans (congrArg (· ^ b.val) (RingHom.congr_fun a.ho ζ))
end CechResolutionComparison
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite Function PadicHodge UnitarySimilitudeShimura
namespace PerfectRingCohomology
noncomputable section
namespace CechResolutionComparison
open EtaleSheafToFunctor
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [Field Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀)
theorem structure_map_of_fibre_section {c : TestObjectOverScheme ι f} {U : (GeometricFibre₂ f φ₀).Etale} (s : (fb J c).obj U) :
    om (pullback.snd f (spectrumMap₂ φ₀)) (sl J s) = (oP c.1).comp J.j := by
  refine pre_eq ?_
  rw [← Category.assoc, sl_comp_eh_eq_y]
  exact (pullback.lift_snd _ _ _).symm
instance instNeZeroNatHPow (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
theorem key {C : Type 1} [Category.{0} C] {r' r : Res C} (θ : Res.Hom r' r) (a : ℕ) {G : Fab C} {q m : ℕ}
    (x : Ext.{2} (r.Z a) G q) (h : a + q = m) :
    (r'.cls a).comp ((Ext.mk₀ (θ.z a)).comp x (zero_add q)) h =
      (Ext.mk₀ (θ.z 0)).comp ((r.cls a).comp x h) (zero_add m) := by
  rw [← Ext.comp_assoc_of_second_deg_zero, cls_hom, Ext.comp_assoc _ _ _ (zero_add a) h (by omega)]
theorem key0 {C : Type 1} [Category.{0} C] {r' r : Res C} (θ : Res.Hom r' r) (a : ℕ) {R : Type} [CommRing R]
    {F : C ⥤ ModuleCat.{0} R} (ψ : r.Z a ⟶ (ab R).obj F) : ∃ e : (r'.resolutionCouple F).E 0 a,
    (r'.resolutionCouple F).D a 0 a (zero_add a) e =
      (Ext.mk₀ (θ.z 0)).comp ((r.cls a).comp (Ext.mk₀ ψ) (add_zero a)) (zero_add a) ∧
    FunctorExtGroup.hom ((r'.resolutionCouple F).r 0 a e) = θ.x a ≫ r.π a ≫ ψ := by
  refine ⟨FunctorExtGroup.hom.symm (θ.z a ≫ ψ), (Res.D_eq _ _ a 0 a _ _).trans (Eq.trans ?_ (key θ a _ _)),
    (FunctorExtGroup.functorExtGroup_hom_pullback _ _).trans ?_⟩
  · exact congrArg ((r'.cls a).comp · (add_zero a)) (Ext.mk₀_comp_mk₀ _ _).symm
  · rw [AddEquiv.apply_symm_apply, ← Category.assoc, θ.hπ, Category.assoc]
variable {W : Type} [CommRing W] (vW : Sp W ⟶ X) {B : Type} [CommRing B] [Algebra W B]
  [Etale (spectrumMap₂ (algebraMap W B) ≫ vW)] {d n : ℕ} (T : Fin d → W) (ρ : Fin d → B)
theorem kummer_value {ω : Ω} {ζ : PadicComplexIntegers₃ p} (hζ : IsPrimitiveRoot ζ (p ^ n)) (hj : J.j ω = algebraMap _ _ ζ)
    (htot : ∀ {U : (GeometricFibre₂ f φ₀).Etale} (x : Fin (d + 1) → (U ⟶ AffineGeometricFibre f φ₀ (spectrumMap₂ (algebraMap W B) ≫ vW))) (u : U.left),
      ∃ (V : (GeometricFibre₂ f φ₀).Etale) (k : V ⟶ U), u ∈ Set.range k.left ∧ ∃ a : Fin (d + 1) → Fin d → ZMod (p ^ n),
        RootsDifferByRootsOfUnity ω ρ (pullback.snd f (spectrumMap₂ φ₀)) a fun j => k ≫ x j)
    (r : ∀ c, (hB ι f vW B).obj c → Fin d → c.1.A)
    (hr : ∀ c z i, algebraMap c.1.A (TestRingInvertP c.1) (r c z i) = z.1.2 (ρ i))
    (rnat : ∀ {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') z i, r c' ((hB ι f vW B).map a z) i = a.1.g (r c z i))
    (rpow : ∀ c z i, r c z i ^ p ^ n = ((uB ι f vW B).app c z).1 (T i)) (runit : ∀ c z i, IsUnit (r c z i))
    (val : ∀ c, (cechNerveTuples (uB ι f vW B) d).obj c → LocallyConstant (PrimeSpectrum c.1.A) (ZMod (p ^ n)))
    (vnat : ∀ {c c' : TestObjectOverScheme ι f} (g : c ⟶ c') z, val c' ((cechNerveTuples (uB ι f vW B) d).map g z) = PerfectTestObject.Hom.lc g.1 (val c z))
    (hval : ∀ c (z : (cechNerveTuples (uB ι f vW B) d).obj c) U (s : (fb J c).obj U)
      (x : Fin (d + 1) → (U ⟶ AffineGeometricFibre f φ₀ (spectrumMap₂ (algebraMap W B) ≫ vW))) (a : Fin (d + 1) → Fin d → ZMod (p ^ n)),
      (∀ i, (fb J c).map (x i) s = tE J (spectrumMap₂ (algebraMap W B) ≫ vW) (z.1 i).1.2 (spm_comp_vW_eq_of_hB_obj vW B (z.1 i))) →
      RootsDifferByRootsOfUnity (U := U) (b := pullback.fst f (spectrumMap₂ φ₀)) (v := spectrumMap₂ (algebraMap W B) ≫ vW) ω ρ (pullback.snd f (spectrumMap₂ φ₀)) a x →
      val c z = LocallyConstant.const _ (Matrix.of fun j i : Fin d => a j.succ i - a 0 i).det)
    (c : TestObjectOverScheme ι f) (z : (cechNerveTuples (uB ι f vW B) d).obj c) :
    ∃ a : Matrix (Fin d) (Fin d) (LocallyConstant (PrimeSpectrum c.1.A) (ZMod (p ^ n))),
      (∀ j i, r c (z.1 j.succ) i = r c (z.1 0) i * c.1.zp ζ (a j i)) ∧ val c z = a.det := by
  have hM : 0 < p ^ n := NeZero.pos _
  have : ∀ (j i : Fin d), ∃ m, r c (z.1 j.succ) i = r c (z.1 0) i * c.1.zp ζ m := fun j i => by
    obtain ⟨x, hx⟩ := runit c (z.1 0) i
    obtain ⟨m, hm, -⟩ := (lc c.1).mu n ζ hζ (r c (z.1 j.succ) i * ↑x⁻¹) (by
      rw [mul_pow, rpow, z.2 j.succ 0, ← rpow, ← hx, ← mul_pow, Units.mul_inv, one_pow])
    refine ⟨m, ?_⟩
    rw [PerfectTestObject.zp, hm, ← hx, mul_comm, Units.inv_mul_cancel_right]
  choose a ha using this
  refine ⟨Matrix.of a, ha, LocallyConstant.ext fun q => ?_⟩
  obtain ⟨s, hs, -⟩ := prod_ex J _ c d fun i => tE J _ (z.1 i).1.2 (spm_comp_vW_eq_of_hB_obj vW B (z.1 i))
  obtain ⟨c', g, q', rfl, V, k, s', ⟨a', ha'⟩, hs'⟩ := piece_cov J c s _ (htot (Pi.π _)) q
  have hl : ∀ i, (fb J c').map (k ≫ Pi.π (fun _ : Fin (d + 1) => AffineGeometricFibre f φ₀ (spectrumMap₂ (algebraMap W B) ≫ vW)) i) s' =
      tE J _ (((cechNerveTuples (uB ι f vW B) d).map g z).1 i).1.2 (spm_comp_vW_eq_of_hB_obj vW B _) := fun i => by
    rw [Functor.map_comp_apply, hs', fb_map_pl, hs]
    exact affineGeometricFibre_point_inj J _ (by rw [rl_pl_eq_gP_comp_rl, rl_tE_eq_self, rl_tE_eq_self]; rfl)
  have e1 := vnat g z
  have e3 := hval c' _ V s' _ a' hl ha'
  refine (congrArg (fun t : LocallyConstant (PrimeSpectrum c'.1.A) (ZMod (p ^ n)) => t q') (e1.symm.trans e3)).trans ?_
  refine Eq.trans ?_ ((LocallyConstant.evalRingHom (PrimeSpectrum.comap g.1.g q')).map_det (Matrix.of a)).symm
  refine congrArg Matrix.det (Matrix.ext fun j i => ?_)
  have hz' : c'.1.o ζ ^ p ^ n = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have k1 : g.1.g (r c (z.1 j.succ) i) * c'.1.o ζ ^ (a' 0 i).val =
      g.1.g (r c (z.1 0) i) * c'.1.o ζ ^ (a' j.succ i).val := perfectTestObject_algebraMap_injective _ (by
    have := ha' _ (sl J s') j.succ 0 i
    rw [← rl_fb_map_eq_rm_sl, ← rl_fb_map_eq_rm_sl, hl, hl, rl_tE_eq_self, rl_tE_eq_self, structure_map_of_fibre_section, RingHom.comp_apply, hj, awayStructureMap_algebraMap, ← hr, ← hr] at this
    rw [map_mul, map_mul, map_pow, map_pow, ← rnat, ← rnat]
    exact this)
  have k2 : c'.1.zp ζ (PerfectTestObject.Hom.lc g.1 (a j i)) = c'.1.zp ζ (LocallyConstant.const _ (a' j.succ i - a' 0 i)) := by
    rw [ha, map_mul, mul_assoc, ((runit c _ i).map g.1.g).mul_right_inj, rootOfUnityPow_naturality,
      ← sub_add_cancel (a' j.succ i) (a' 0 i), pow_zmod_val_add₂ hz',
      ((IsUnit.of_pow_eq_one hz' hM.ne').pow _).mul_left_inj] at k1
    rw [k1, lc_const]
  have k3 := ((lc c'.1).mu n ζ hζ _ ((lc c'.1).mu' n ζ hζ (PerfectTestObject.Hom.lc g.1 (a j i)))).unique rfl k2.symm
  exact (congrArg (fun t : LocallyConstant (PrimeSpectrum c'.1.A) (ZMod (p ^ n)) => t q') k3).symm
end CechResolutionComparison
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite Function PadicHodge UnitarySimilitudeShimura
namespace PerfectRingCohomology
noncomputable section
namespace CechResolutionComparison
open EtaleSheafToFunctor
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [Field Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀)
variable {W : Type} [CommRing W] (vW : Sp W ⟶ X) {B : Type} [CommRing B] [Algebra W B]
  [Etale (spectrumMap₂ (algebraMap W B) ≫ vW)] {d n : ℕ} (T : Fin d → W) (ρ : Fin d → B)
variable [(Phi f J ℤ_[p]).Additive] [PreservesFiniteColimits (Phi f J ℤ_[p])]
theorem kummer_cochain_formula (hT : ∀ i, IsUnit (T i)) (hρ : ∀ i, ρ i ^ p ^ n = algebraMap W B (T i))
    (hB' : ∀ (S : Type) [CommRing S] (ψ : W →+* S), IsUnit ((p ^ n : ℕ) : S) → (∀ i, IsUnit (ψ (T i))) →
      (∀ a : S, ∃ r, r ^ p ^ n = a) → ∃ φ : B →+* S, φ.comp (algebraMap W B) = ψ)
    {ω : Ω} {ζ : PadicComplexIntegers₃ p} (hζ : IsPrimitiveRoot ζ (p ^ n)) (hj : J.j ω = algebraMap _ _ ζ)
    (htot : ∀ {U : (GeometricFibre₂ f φ₀).Etale} (x : Fin (d + 1) → (U ⟶ AffineGeometricFibre f φ₀ (spectrumMap₂ (algebraMap W B) ≫ vW))) (u : U.left),
      ∃ (V : (GeometricFibre₂ f φ₀).Etale) (k : V ⟶ U), u ∈ Set.range k.left ∧ ∃ a : Fin (d + 1) → Fin d → ZMod (p ^ n),
        RootsDifferByRootsOfUnity ω ρ (pullback.snd f (spectrumMap₂ φ₀)) a fun j => k ≫ x j)
    (κ : (CechResolution ℤ_[p] (AffineGeometricFibre f φ₀ (spectrumMap₂ (algebraMap W B) ≫ vW))).Z d ⟶ cZ p _ n)
    (hκ : ∀ U x (a : Fin (d + 1) → Fin d → ZMod (p ^ n)), RootsDifferByRootsOfUnity ω ρ (pullback.snd f (spectrumMap₂ φ₀)) a x →
      ap ((CechResolution ℤ_[p] _).π d ≫ κ) U (el ℤ_[p] _ U (tup _ x)) =
        cs (ZModPowModule p n) U (Matrix.of fun j i : Fin d => a j.succ i - a 0 i).det)
    (w : (Phi f J ℤ_[p]).obj (cZ p _ n) ⟶ (ab ℤ_[p]).obj (ZModPowOnTestObjects ι f n))
    (hw : ∀ c U s (m : ZMod (p ^ n)), w.app c (cl J (cZ p _ n) U s (cs (ZModPowModule p n) U m)) =
      ULift.up (LocallyConstant.const (PrimeSpectrum c.1.A) m))
    (z₀ : FreeAbelianFunctor.obj (fib ι f vW) ⟶ (Phi f J ℤ_[p]).obj (Fr ℤ_[p] (im (AffineGeometricFibre f φ₀ (spectrumMap₂ (algebraMap W B) ≫ vW)))))
    (hz : ∀ c y, ∃ U s h, z₀.app c (FreeAbelianGroup.of (ULift.up y)) = cl J _ U s (el ℤ_[p] (im _) U h)) :
    IsKap ι f vW T n ((Ext.mk₀ z₀).comp (((FunctorCechResolution J (AffineGeometricFibre f φ₀ (spectrumMap₂ (algebraMap W B) ≫ vW)) (Λ := ℤ_[p])).cls d).comp
      (Ext.mk₀ ((Phi f J ℤ_[p]).map κ ≫ w)) (add_zero d)) (zero_add d)) := by
  have hM : 0 < p ^ n := NeZero.pos _
  have hu : ∀ c, Surjective ((uB ι f vW B).app c) := fun c y => by
    obtain ⟨φ, hφ⟩ := hB' (TestRingInvertP c.1) ((algebraMap _ _).comp y.1) (by
      rw [Nat.cast_pow, ← map_natCast (algebraMap c.1.A (TestRingInvertP c.1))]
      exact (IsLocalization.Away.algebraMap_isUnit _).pow n) (fun i => (hT i).map _)
      (exists_root_of_isAbsolutelyIntegrallyClosed (c.1.genA.loc (TestRingInvertP c.1)).2.1 hM)
    exact ⟨⟨⟨y, φ⟩, hφ⟩, rfl⟩
  obtain ⟨θ, hθ0, hθ⟩ := theta J _ (uB ι f vW B) hu (fun c z => tE J _ z.1.2 (spm_comp_vW_eq_of_hB_obj vW B z))
    (fun a z => affineGeometricFibre_point_inj J _ (by rw [rl_pl_eq_gP_comp_rl, rl_tE_eq_self, rl_tE_eq_self]; rfl)) z₀ hz
  choose r hr using fun c (z : (hB ι f vW B).obj c) i => exists_algebraMap_eq_of_pow_eq_algebraMap_hB z hM (hρ i)
  have rnat : ∀ {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') z i, r c' ((hB ι f vW B).map a z) i = a.1.g (r c z i) :=
    fun a z i => perfectTestObject_algebraMap_injective _ (by rw [hr, ← awayTransitionMap_algebraMap, hr]; rfl)
  have rpow : ∀ c z i, r c z i ^ p ^ n = ((uB ι f vW B).app c z).1 (T i) := fun c z i => perfectTestObject_algebraMap_injective _ (by
    rw [map_pow, hr, ← map_pow, hρ]; exact RingHom.congr_fun z.2 _)
  have runit : ∀ c z i, IsUnit (r c z i) := fun c z i =>
    (isUnit_pow_iff hM.ne').1 (rpow c z i ▸ (hT i).map _)
  obtain ⟨e, he, e2⟩ := key0 θ d (F := ZModPowOnTestObjects ι f n) ((Phi f J ℤ_[p]).map κ ≫ w)
  subst hθ0
  refine ⟨ζ, hB ι f vW B, uB ι f vW B, hu, r, e, hζ.pow_eq_one, rnat, rpow, he,
    kummer_value J vW T ρ hζ hj htot r hr rnat rpow runit
      (fun c z => FunctorExtGroup.ev (h := cechNerveTuples (uB ι f vW B) d ⋙ CategoryTheory.uliftFunctor.{1}) c (ULift.up z)
        (((nerve (uB ι f vW B) hu).resolutionCouple (ZModPowOnTestObjects ι f n)).r 0 d e))
      (fun g z => FunctorExtGroup.ev_nat (h := cechNerveTuples (uB ι f vW B) d ⋙ CategoryTheory.uliftFunctor.{1}) g (ULift.up z) _)
      fun c z U s x a hx ha => ?_⟩
  refine (congrArg (fun t : FreeAbelianFunctor.obj (cechNerveTuples (uB ι f vW B) d) ⟶ (ab ℤ_[p]).obj (ZModPowOnTestObjects ι f n) =>
    ULift.down (t.app c (FreeAbelianGroup.of (ULift.up z)))) e2).trans ?_
  refine congrArg ULift.down (Eq.trans (congrArg (w.app c) ?_) (hw c U s _))
  refine (congrArg (fun t => ((Phi f J ℤ_[p]).map κ).app c (((Phi f J ℤ_[p]).map ((CechResolution ℤ_[p] _).π d)).app c t))
    (hθ d c z U s x hx)).trans ?_
  refine (congrArg (((Phi f J ℤ_[p]).map κ).app c) (cl_map J _ _ _ _)).trans ?_
  exact (cl_map J _ _ _ _).trans (congrArg _ (hκ U _ a ha))
end CechResolutionComparison
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite Function PadicHodge UnitarySimilitudeShimura
namespace PerfectRingCohomology
noncomputable section
namespace CechResolutionComparison
theorem asm {A : Type*} [Category A] [Abelian A] [HasExt.{0} A] {C : Type 1} [Category.{0} C] (F : A ⥤ Fab C)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (r₁ r₂ : ResolutionWithSyzygies A) (d : ℕ) {O M : A}
    (σ : O ⟶ r₁.Z 0) (s : r₁.Z d ⟶ r₂.Z 0) (κ : r₂.Z d ⟶ M) {r' : Res C} {R : Type} [CommRing R]
    {G : C ⥤ ModuleCat.{0} R} (u : r'.Z 0 ⟶ F.obj O) (w : F.obj M ⟶ (ab R).obj G)
    (θ : Res.Hom r' (r₁.map F).toRes) (hθ : θ.z 0 = u ≫ F.map σ) {Q : Fab C} (g : Q ⟶ r'.X d) :
    ∃ (η : Ext.{0} O M (d + d)) (ξ : (r'.resolutionCouple G).E d d),
      (Ext.mk₀ u).comp ((η.mapExactFunctor F).comp (Ext.mk₀ w) (add_zero _)) (zero_add _) =
        (r'.resolutionCouple G).D d d (d + d) rfl ξ ∧
      FunctorExtGroup.pb g ((r'.resolutionCouple G).r d d ξ) = (Ext.mk₀ (g ≫ θ.x d ≫ F.map (r₁.π d ≫ s))).comp
        (((r₂.map F).toRes.cls d).comp (Ext.mk₀ (F.map κ ≫ w)) (add_zero d)) (zero_add d) := by
  let x : Ext.{2} (F.obj (r₂.Z 0)) ((ab R).obj G) d :=
    ((r₂.map F).toRes.cls d).comp (Ext.mk₀ (F.map κ ≫ w)) (add_zero d)
  let x' : Ext.{2} (F.obj (r₁.Z d)) ((ab R).obj G) d := (Ext.mk₀ (F.map s)).comp x (zero_add d)
  refine ⟨(Ext.mk₀ σ).comp ((r₁.cls d).comp ((Ext.mk₀ s).comp ((r₂.cls d).comp (Ext.mk₀ κ) (add_zero d))
    (zero_add d)) rfl) (zero_add _), (Ext.mk₀ (θ.z d)).comp x' (zero_add d), ?_, ?_⟩
  · refine Eq.trans ?_ ((Res.D_eq _ _ d d (d + d) _ _).trans (key θ d x' rfl)).symm
    have e₁ : ((r₁.map F).toRes.cls d : Ext.{2} (F.obj (r₁.Z 0)) (F.obj (r₁.Z d)) d) =
      (r₁.cls d).mapExactFunctor F := ((r₁.map F).toRes_cls d).trans (r₁.cls_map F d).symm
    have e₂ : ((r₂.map F).toRes.cls d : Ext.{2} (F.obj (r₂.Z 0)) (F.obj (r₂.Z d)) d) =
      (r₂.cls d).mapExactFunctor F := ((r₂.map F).toRes_cls d).trans (r₂.cls_map F d).symm
    have hx : x = ((r₂.cls d).mapExactFunctor F).comp (Ext.mk₀ (F.map κ ≫ w)) (add_zero d) :=
      congrArg (Ext.comp · (Ext.mk₀ (F.map κ ≫ w)) (add_zero d)) e₂
    refine Eq.trans ?_ (congrArg₂ (fun (a : r'.Z 0 ⟶ F.obj (r₁.Z 0))
      (b : Ext.{2} (F.obj (r₁.Z 0)) (F.obj (r₁.Z d)) d) =>
        (Ext.mk₀ a).comp (b.comp x' rfl) (zero_add _)) hθ e₁).symm
    simp only [x', hx, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀_assoc]
  · refine (congrArg (FunctorExtGroup.pb g) (Ext.mk₀_comp_mk₀_assoc (r'.π d) (θ.z d) x')).trans ?_
    refine (Ext.mk₀_comp_mk₀_assoc g _ x').trans ((Ext.mk₀_comp_mk₀_assoc _ (F.map s) x).trans ?_)
    refine congrArg (fun t => (Ext.mk₀ t).comp x (zero_add d)) ?_
    rw [θ.hπ, F.map_comp]
    exact (Category.assoc _ _ _).trans (congrArg (g ≫ ·) (Category.assoc _ _ _))
theorem zeta {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] (j : Ω →+* Localization.Away (p : PadicComplexIntegers₃ p)) {M : ℕ}
    (hM : 0 < M) {ω : Ω} (hω : IsPrimitiveRoot ω M) :
    ∃ ζ : PadicComplexIntegers₃ p, IsPrimitiveRoot ζ M ∧ j ω = algebraMap _ _ ζ := by
  have hp : (p : PadicComplexIntegers₃ p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have inj : Injective (algebraMap (PadicComplexIntegers₃ p) (Localization.Away (p : PadicComplexIntegers₃ p))) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hp)
  have := inj.nontrivial
  have h := hω.map_of_injective j.injective
  suffices ∃ ζ, j ω = algebraMap _ _ ζ by
    obtain ⟨ζ, e⟩ := this
    exact ⟨ζ, (e ▸ h).of_map_of_injective inj, e⟩
  obtain ⟨k, a, e⟩ := IsLocalization.Away.surj (p : PadicComplexIntegers₃ p) (j ω)
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : PadicComplexIntegers₃ p)) (p : PadicComplexIntegers₃ p)).pow k
  obtain ⟨b, hb | hb⟩ := ValuationRing.cond a ((p : PadicComplexIntegers₃ p) ^ k)
  · have e' : j ω * algebraMap _ _ b = 1 := hu.mul_left_cancel (by
      rw [mul_one, ← mul_assoc, mul_comm _ (j ω), e, ← map_mul, hb, map_pow])
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hM.ne'
    refine ⟨b ^ M, ?_⟩
    rw [← mul_one (j ω), ← one_pow M, ← e', mul_pow, ← mul_assoc, ← pow_succ', h.pow_eq_one, one_mul, map_pow]
  · exact ⟨b, hu.mul_left_cancel (by rw [mul_comm, e, ← hb, map_mul, map_pow])⟩
section
variable {Y X : Scheme.{0}} {b : Y ⟶ X} {R R' : Type} [CommRing R] [CommRing R'] {v : Sp R ⟶ X} [Etale v]
  {v' : Sp R' ⟶ X} [Etale v']
def EtaleObjectMap (ψ : R →+* R') (h : spectrumMap₂ ψ ≫ v = v') : E b v' ⟶ E b v :=
  EtaleCohomologyTheory.etaleHomMk (lE b v (pE b v' ≫ spectrumMap₂ ψ) (EtaleCohomologyTheory.eh _) (by rw [Category.assoc, h, pE_comp_eq])) (lE_e _ _ _ _ _)
theorem rm_Em_eq_pre_comp (ψ : R →+* R') (h : spectrumMap₂ ψ ≫ v = v') {S : Type} [CommRing S] (g : Sp S ⟶ (E b v').left) :
    rm (EtaleObjectMap ψ h) g = (pre (g ≫ pE b v')).comp ψ :=
  pre_eq (by rw [ChartNerveMaps.specMap_comp₉, specMap_preimage₂, Category.assoc]; exact congrArg (g ≫ ·) (lE_p _ _ _ _ _).symm)
variable (b v) in
theorem cov_surj [AlgebraicGeometry.Surjective v] (U : Y.Etale) (u : U.left) :
    ∃ (V : Y.Etale) (k : V ⟶ U), u ∈ Set.range k.left ∧ Nonempty (V ⟶ E b v) :=
  lift_cov b v U (pullback.snd v (EtaleCohomologyTheory.eh U ≫ b)) (pullback.fst _ _) pullback.condition
    ((pullback.snd v (EtaleCohomologyTheory.eh U ≫ b)).surjective u)
end
variable {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {d : ℕ} {P : FiniteMapToProjectiveSpace f d} (ha : ChartCoverNerve.Aff P)
def fs (j : Fin (d + 1)) : Spec (CommRingCat.of (P.W {j})) ⟶ X := (ha {j} (Finset.singleton_nonempty j)).fromSpec
instance (j : Fin (d + 1)) : IsOpenImmersion (fs ha j) :=
  (ha {j} (Finset.singleton_nonempty j)).isOpenImmersion_fromSpec
def v0 : Sp (∀ j, P.W {j}) ⟶ X :=
  inv (sigmaSpec fun j => CommRingCat.of (P.W {j})) ≫ Sigma.desc (fs ha)
instance : Etale (v0 ha) := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{0})
  have : Etale (Sigma.desc (fs ha)) := IsZariskiLocalAtSource.sigmaDesc (fun j => inferInstance)
  unfold v0; infer_instance
theorem v0_eval (j : Fin (d + 1)) : spectrumMap₂ (Pi.evalRingHom (fun j => P.W {j}) j) ≫ v0 ha =
    (ha {j} (Finset.singleton_nonempty j)).fromSpec := by
  rw [v0, ← ι_sigmaSpec_assoc (fun j => CommRingCat.of (P.W {j})), IsIso.hom_inv_id_assoc, Sigma.ι_desc]; rfl
instance : AlgebraicGeometry.Surjective (v0 ha) := ⟨fun x => by
  obtain ⟨j, hj⟩ : ∃ j, x ∈ P.U j := TopologicalSpace.Opens.mem_iSup.1 (P.cov ▸ trivial)
  have : x ∈ Set.range (ha {j} (Finset.singleton_nonempty j)).fromSpec := by
    rw [IsAffineOpen.range_fromSpec, FiniteMapToProjectiveSpace.ChartIntersection, Finset.inf_singleton]; exact hj
  rw [← v0_eval] at this
  exact ChartNerveMaps.range_comp_le _ _ this⟩
theorem top_lift {K : Type} [CommRing K] (m : Sp K ⟶ X) (x : Fin (d + 1) → ((∀ j, P.W {j}) →+* K))
    (hx : ∀ j, spectrumMap₂ (x j) ≫ v0 ha = m) (he : ∀ j, x j (Pi.single j 1) = 1) :
    ∃ ψ : P.W Finset.univ →+* K, spectrumMap₂ ψ ≫ (ha _ Finset.univ_nonempty).fromSpec = m := by
  refine ChartNerveMaps.lift _ _ ?_
  rw [FiniteMapToProjectiveSpace.ChartIntersection, TopologicalSpace.Opens.coe_finset_inf]
  refine Finset.le_inf fun j _ => ?_
  let ψ : P.W {j} →+* K :=
    { toFun := fun w => x j (Pi.single j w)
      map_one' := he j
      map_mul' := fun a b => by rw [Pi.single_mul, map_mul]
      map_zero' := by rw [Pi.single_zero, map_zero]
      map_add' := fun a b => by rw [Pi.single_add, map_add] }
  have e : x j = ψ.comp (Pi.evalRingHom _ j) := RingHom.ext fun φ => by
    change x j φ = x j (Pi.single j (φ j))
    rw [← one_mul (x j φ), ← he j, ← map_mul, ← Pi.single_mul_left, one_mul]
  rw [← hx j, e, ChartNerveMaps.specMap_comp₉, Category.assoc, v0_eval]
  have := ChartNerveMaps.range_fromSpec_comp (ha {j} (Finset.singleton_nonempty j)) ψ
  exact this.trans (P.UJ_le_U_of_mem (Finset.mem_singleton_self j))
theorem isUnit_tJ_univ_zero (i : Fin (d + 1)) : IsUnit (P.coordinateRatio (Finset.mem_univ 0) i) := by
  have := P.coc 0 i 0 (P.ChartIntersection Finset.univ) (P.UJ_le_U_of_mem (Finset.mem_univ _)) (P.UJ_le_U_of_mem (Finset.mem_univ _))
  rw [P.one, map_one] at this
  exact IsUnit.of_mul_eq_one _ this.symm
end CechResolutionComparison
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite Function PadicHodge UnitarySimilitudeShimura CharactersWithLocalConditions
namespace PerfectRingCohomology
noncomputable section
namespace CechResolutionComparison
open EtaleSheafToFunctor
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {d : ℕ} {P : FiniteMapToProjectiveSpace f d} (ha : ChartCoverNerve.Aff P)
def vT : Sp (P.W Finset.univ) ⟶ X := (ha _ Finset.univ_nonempty).fromSpec
instance : IsOpenImmersion (vT ha) := (ha _ Finset.univ_nonempty).isOpenImmersion_fromSpec
variable (P) in
def vx (j : Fin (d + 1)) : (∀ j, P.W {j}) →+* P.W Finset.univ :=
  (P.ρ (Finset.subset_univ {j})).toRingHom.comp (Pi.evalRingHom (fun j => P.W {j}) j)
theorem spm_vx_comp_v0_eq_vT (j : Fin (d + 1)) : spectrumMap₂ (vx P j) ≫ v0 ha = vT ha := by
  rw [vx, ChartNerveMaps.specMap_comp₉, Category.assoc, v0_eval]
  exact ChartCoverNerve.specMap_restriction_comp_fromSpec ha _ (Finset.singleton_nonempty j) Finset.univ_nonempty
theorem vx_single_one_eq_one (j : Fin (d + 1)) : vx P j (Pi.single j 1) = 1 := by simp [vx]
variable (ι) in
def u1 : fib ι f (v0 ha) ⟶ (Functor.const _).obj PUnit := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
theorem u1_surj (c : TestObjectOverScheme ι f) : Function.Surjective ((u1 ι ha).app c) := fun _ => by
  obtain ⟨y, hy⟩ := c.1.splitA.sec' _ (pullback.snd (v0 ha) c.2.1) (pullback.snd (v0 ha) c.2.1).surjective
  refine ⟨⟨pre (y ≫ pullback.fst _ _), ?_⟩, rfl⟩
  refine (congrArg (· ≫ v0 ha) (specMap_preimage₂ _)).trans ?_
  rw [Category.assoc, pullback.condition, ← Category.assoc, hy, Category.id_comp]
variable (ι) in
def g1 : fib ι f (vT ha) ⟶ cechNerveTuples (u1 ι ha) d where
  app c := TypeCat.ofHom fun y => ⟨fun j => ⟨y.1.comp (vx P j), by
    change spectrumMap₂ (y.1.comp (vx P j)) ≫ v0 ha = _
    rw [ChartNerveMaps.specMap_comp₉, Category.assoc, spm_vx_comp_v0_eq_vT]; exact y.2⟩, fun _ _ => rfl⟩
  naturality _ _ _ := rfl
variable {φ₀ : R₀ →+* Qb} (J : Emb ι φ₀) [(Phi f J ℤ_[p]).Additive] [PreservesFiniteColimits (Phi f J ℤ_[p])]
theorem main (n : ℕ) (u : ZZ (TestObjectOverScheme ι f) ⟶ (Phi f J ℤ_[p]).obj (EtaleCohomologyTheory.one ℤ_[p] _))
    (w : (Phi f J ℤ_[p]).obj (cZ p _ n) ⟶ (ab ℤ_[p]).obj (ZModPowOnTestObjects ι f n))
    (hu : ∀ c U s, u.app c (FreeAbelianGroup.of (ULift.up PUnit.unit)) =
      cl J (EtaleCohomologyTheory.one ℤ_[p] _) U s (cs (ModuleCat.of ℤ_[p] ℤ_[p]) U (1 : ℤ_[p])))
    (hw : ∀ c U s (m : ZMod (p ^ n)), w.app c (cl J (cZ p _ n) U s (cs (ZModPowModule p n) U m)) =
      ULift.up (LocallyConstant.const (PrimeSpectrum c.1.A) m)) :
    ∃ (η : EtaleCohomologyModPower p (GeometricFibre₂ f φ₀) (d + d) n) (ξ : ((nerve (u1 ι ha) (u1_surj ha)).resolutionCouple (ZModPowOnTestObjects ι f n)).E d d),
      (Ext.mk₀ u).comp ((η.mapExactFunctor (Phi f J ℤ_[p])).comp (Ext.mk₀ w) (add_zero _)) (zero_add _) =
        ((nerve (u1 ι ha) (u1_surj ha)).resolutionCouple (ZModPowOnTestObjects ι f n)).D d d (d + d) rfl ξ ∧
      IsKap ι f (vT ha) (fun i : Fin d => P.coordinateRatio (Finset.mem_univ 0) i.succ) n
        (FunctorExtGroup.pb (FreeAbelianFunctor.map (g1 ι ha)) (((nerve (u1 ι ha) (u1_surj ha)).resolutionCouple (ZModPowOnTestObjects ι f n)).r d d ξ)) := by
  have hM : 0 < p ^ n := NeZero.pos _
  obtain ⟨B, _, _, _, ρ, hρ, hB'⟩ := roots (p ^ n) hM d fun i : Fin d => P.coordinateRatio (Finset.mem_univ 0) i.succ
  have : Etale (spectrumMap₂ (algebraMap (P.W Finset.univ) B)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale.{0})).2 (RingHom.etale_algebraMap.2 ‹_›)
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ n)
  obtain ⟨ζ, hζ, hj⟩ := zeta J.j hM hω
  have hT := fun i : Fin d => isUnit_tJ_univ_zero (P := P) i.succ
  have hρu : ∀ i, IsUnit (ρ i) := fun i => (isUnit_pow_iff hM.ne').1 (hρ i ▸ (hT i).map _)
  have hy : ∀ (S : Type) [CommRing S] (y y' : B →+* S), spectrumMap₂ y ≫ spectrumMap₂ (algebraMap (P.W Finset.univ) B) ≫ vT ha =
      spectrumMap₂ y' ≫ spectrumMap₂ (algebraMap (P.W Finset.univ) B) ≫ vT ha → ∀ i, y (ρ i) ^ p ^ n = y' (ρ i) ^ p ^ n :=
    fun S _ y y' h i => by
      rw [← Category.assoc, ← Category.assoc, ← ChartNerveMaps.specMap_comp₉, ← ChartNerveMaps.specMap_comp₉] at h
      rw [← map_pow, ← map_pow, hρ]
      exact RingHom.congr_fun (ChartNerveMaps.lift_uniq _ _ _ h) _
  obtain ⟨σ, hσ⟩ := sigma0 (Λ := ℤ_[p]) (AffineGeometricFibre f φ₀ (v0 ha)) (cov_surj _ _)
  obtain ⟨s, hs₁, hs₂⟩ := sign (Λ := ℤ_[p]) (b := pullback.fst f (spectrumMap₂ φ₀)) (v := v0 ha)
    (CompleteOrthogonalIdempotents.single fun j => P.W {j})
    (AffineGeometricFibre f φ₀ (spectrumMap₂ (algebraMap (P.W Finset.univ) B) ≫ vT ha)) fun U K _ _ g x hx he u hu => by
      obtain ⟨ψ, hψ⟩ := top_lift ha _ x hx he
      obtain ⟨φ, hφ⟩ := hB' K ψ (by
        rw [← map_natCast (om (pullback.snd f (spectrumMap₂ φ₀)) g)]
        exact (Nat.cast_ne_zero.2 hM.ne').isUnit.map _) (fun i => (hT i).map _)
        fun a => IsAlgClosed.exists_pow_nat_eq a hM
      exact lift_cov _ _ U g (spectrumMap₂ φ) (by rw [← Category.assoc, ← ChartNerveMaps.specMap_comp₉, hφ]; exact hψ) hu
  obtain ⟨κ, hκ₁, hκ₂⟩ := kappa (b := pullback.fst f (spectrumMap₂ φ₀)) ρ (pullback.snd f (spectrumMap₂ φ₀)) hω hρu hy (ZModPowModule p n)
    (AddMonoidHom.id _)
  obtain ⟨s', rfl⟩ := cocycle_factors_through_syzygy d s hs₁
  obtain ⟨κ', rfl⟩ := cocycle_factors_through_syzygy d κ hκ₁
  obtain ⟨θ, hθ0, hθ⟩ := theta J (AffineGeometricFibre f φ₀ (v0 ha)) (u1 ι ha) (u1_surj ha) (fun c z => tE J _ _ (fib_w z))
    (fun a z => affineGeometricFibre_point_inj J _ (by rw [rl_pl_eq_gP_comp_rl, rl_tE_eq_self, rl_tE_eq_self, ← RingHom.comp_assoc, gP_comp_algebraMap]; rfl))
    (u ≫ (Phi f J ℤ_[p]).map σ) fun c y => by
      obtain ⟨z, -⟩ := u1_surj ha c y
      exact ⟨_, tE J _ _ (fib_w z), ⟨⟨𝟙 _⟩⟩, (congrArg (((Phi f J ℤ_[p]).map σ).app c) (hu c _ _)).trans
        ((cl_map J _ _ _ _).trans (congrArg _ (hσ _ _)))⟩
  obtain ⟨η, ξ, h₁, h₂⟩ := asm (Phi f J ℤ_[p]) (CechResolution ℤ_[p] _) (CechResolution ℤ_[p] _) d σ s' κ' (G := ZModPowOnTestObjects ι f n) u w θ hθ0
    (FreeAbelianFunctor.map (g1 ι ha))
  refine ⟨η, ξ, h₁, h₂ ▸ kummer_cochain_formula J (vT ha) _ ρ hT hρ hB' hζ hj (exists_local_QK ρ _ hω hρu hy) κ' hκ₂ w hw _ fun c y => ?_⟩
  obtain ⟨φ, hφ⟩ := hB' (TestRingInvertP c.1) ((algebraMap _ _).comp y.1) (by
      rw [Nat.cast_pow, ← map_natCast (algebraMap c.1.A (TestRingInvertP c.1))]
      exact (IsLocalization.Away.algebraMap_isUnit _).pow n) (fun i => (hT i).map _)
      (exists_root_of_isAbsolutelyIntegrallyClosed (c.1.genA.loc (TestRingInvertP c.1)).2.1 hM)
  have hx : ∀ j, spectrumMap₂ ((algebraMap (P.W Finset.univ) B).comp (vx P j)) ≫ v0 ha =
      spectrumMap₂ (algebraMap (P.W Finset.univ) B) ≫ vT ha := fun j => by
    rw [ChartNerveMaps.specMap_comp₉, Category.assoc, spm_vx_comp_v0_eq_vT]
  let t := tE J _ φ (spm_comp_vW_eq_of_hB_obj (vT ha) B ⟨⟨y, φ⟩, hφ⟩)
  refine ⟨_, t, ⟨⟨𝟙 _⟩⟩, (congrArg (((Phi f J ℤ_[p]).map ((CechResolution ℤ_[p] _).π d ≫ s')).app c)
    (hθ d c ((g1 ι ha).app c y) _ t (fun j => EtaleObjectMap _ (hx j)) fun j => affineGeometricFibre_point_inj J _ ?_)).trans
    ((cl_map J _ _ _ _).trans (congrArg _ (hs₂ _ _ _ fun S _ g j => ?_)))⟩
  · rw [rl_fb_map_eq_rm_sl, rm_Em_eq_pre_comp, rl_tE_eq_self]
    refine (congrArg (RingHom.comp · _) (rl_tE_eq_self J _ φ _)).trans ?_
    rw [← RingHom.comp_assoc, hφ]; rfl
  · rw [rm_Em_eq_pre_comp, RingHom.comp_apply, RingHom.comp_apply, id, vx_single_one_eq_one, map_one, map_one]
theorem v0_et : Etale (v0 ha) := inferInstance
end CechResolutionComparison
theorem etaTop (p : ℕ) [Fact p.Prime] : T.Eta p := by
  intro hT α hα R₀ _ ι X f φ₀ J d hb hS hX
  obtain ⟨_, _⟩ := hb.dvr
  obtain ⟨P, hP⟩ := T.projectiveNoetherNormalization_holds f d hS hX
  obtain ⟨-, -, -, ha, -⟩ := T.chartRingFunctoriality_holds f d P
  obtain ⟨c, hc⟩ := hT ι f d hb hS hX P hP ha (CechResolutionComparison.v0 ha) (CechResolutionComparison.v0_et ha)
    (fun j => Pi.evalRingHom (fun j => P.W {j}) j) (CechResolutionComparison.v0_eval ha) (CechResolutionComparison.u1 ι ha) (CechResolutionComparison.u1_surj ha) (CechResolutionComparison.g1 ι ha)
    fun _ _ _ => rfl
  refine ⟨c, fun n => ?_⟩
  obtain ⟨_, _, _, u, w, h₁, h₂, h₃⟩ := hα f J n
  obtain ⟨η, ξ, e, hk⟩ := CechResolutionComparison.main ha J n u w h₂ h₃
  exact ⟨η, fun k h => hc n k ξ hk (((h₁ _ η).trans e) ▸ h)⟩
end
end PerfectRingCohomology
end
