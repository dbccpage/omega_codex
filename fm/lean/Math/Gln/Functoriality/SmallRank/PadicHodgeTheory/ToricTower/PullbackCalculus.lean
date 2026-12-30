import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TopClass.AlternatingForms
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.TotalComplexes
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.LocalStatement
import Gln.Functoriality.SmallRank.Schemes.TopForms.Statement
import Gln.Functoriality.SmallRank.Schemes.TopForms.EtaleCharts
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.AcyclicModels
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Statement
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.ChartLifts
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.AmaxThickening
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.KoszulComplexes
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.WittQuotients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.ExtDimensionShifting
section

open CategoryTheory CategoryTheory.Abelian Function PadicHodge AlgebraicGeometry UnitarySimilitudeShimura

namespace PerfectRingCohomology.LP
noncomputable section
section
variable {C D D' : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} D'] {q : ℕ}
def pl (G : D ⥤ C) {P E : Fab C} {P' E' : Fab D} (w : P' ⟶ G ⋙ P) (u : G ⋙ E ⟶ E')
    (x : Ext.{2} P E q) : Ext.{2} P' E' q :=
  ((Ext.mk₀ w).comp (extWhiskerHom G x) (zero_add q)).comp (Ext.mk₀ u) (add_zero q)
theorem extPullback_eq (G : D ⥤ C) {P E : Fab C} {P' E' : Fab D} (w : P' ⟶ G ⋙ P) (u : G ⋙ E ⟶ E')
    (x : Ext.{2} P E q) :
    pl G w u x = (Ext.mk₀ w).comp ((extWhiskerHom G x).comp (Ext.mk₀ u) (add_zero q)) (zero_add q) :=
  Ext.comp_assoc_of_third_deg_zero _ _ _ _
theorem extPullback_id_left (G : D ⥤ C) {P E : Fab C} {E' : Fab D} (u : G ⋙ E ⟶ E') (x : Ext.{2} P E q) :
    pl G (𝟙 _) u x = (extWhiskerHom G x).comp (Ext.mk₀ u) (add_zero q) := by
  rw [pl, Ext.mk₀_id_comp]
theorem extRestrict_extRestrict₂ (G : D ⥤ C) (G' : D' ⥤ D) {P E : Fab C} (x : Ext.{2} P E q) :
    extWhiskerHom G' (extWhiskerHom G x) = extWhiskerHom (G' ⋙ G) x :=
  (PerfectRingCohomology.extRestrict_comp G G' q P x).symm
theorem extPullback_extPullback (G : D ⥤ C) (G' : D' ⥤ D) {P E : Fab C} {P' E' : Fab D} {P'' E'' : Fab D'}
    (w : P' ⟶ G ⋙ P) (u : G ⋙ E ⟶ E') (w' : P'' ⟶ G' ⋙ P') (u' : G' ⋙ E' ⟶ E'') (x : Ext.{2} P E q) :
    pl G' w' u' (pl G w u x) =
      pl (G' ⋙ G) (w' ≫ G'.whiskerLeft w) (G'.whiskerLeft u ≫ u') x := by
  have a : extWhiskerHom G' (pl G w u x) = ((Ext.mk₀ (G'.whiskerLeft w)).comp (extWhiskerHom (G' ⋙ G) x) (zero_add q)).comp
      (Ext.mk₀ (G'.whiskerLeft u)) (add_zero q) := by
    rw [pl, extWhiskerHom_postcomp, extWhiskerHom_comp, extWhiskerHom_mk_zero, extRestrict_extRestrict₂]
  rw [extPullback_eq, a, post_post]
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm.trans
    (congrArg (Ext.comp · _ (add_zero q)) (Ext.mk₀_comp_mk₀_assoc _ _ _))
theorem extPullback_of_eq_id (G : C ⥤ C) (e : G = 𝟭 C) {P E : Fab C} (w : P ⟶ G ⋙ P) (u : G ⋙ E ⟶ E)
    (hw : HEq w (𝟙 P)) (hu : HEq u (𝟙 E)) (x : Ext.{2} P E q) : pl G w u x = x := by
  subst e
  cases hw; cases hu
  exact (extPullback_id_left (𝟭 C) (𝟙 E) x).trans ((congrArg (Ext.comp · _ (add_zero q)) (extRestrict_id₂ q P x)).trans
    (Ext.comp_mk₀_id x))
theorem extPullback_congr {G G' : D ⥤ C} (e : G = G') {P E : Fab C} {P' E' : Fab D} {w : P' ⟶ G ⋙ P}
    {u : G ⋙ E ⟶ E'} {w' : P' ⟶ G' ⋙ P} {u' : G' ⋙ E ⟶ E'} (hw : HEq w w') (hu : HEq u u')
    (x : Ext.{2} P E q) : pl G w u x = pl G' w' u' x := by
  subst e
  cases hw; cases hu; rfl
theorem pl_mk_comp (G : D ⥤ C) {P₀ P E : Fab C} {P' E' : Fab D} (w : P' ⟶ G ⋙ P) (u : G ⋙ E ⟶ E')
    (t : P ⟶ P₀) (x : Ext.{2} P₀ E q) :
    pl G w u ((Ext.mk₀ t).comp x (zero_add q)) = pl G (w ≫ G.whiskerLeft t) u x := by
  rw [pl, pl, extWhiskerHom_comp, extWhiskerHom_mk_zero, Ext.mk₀_comp_mk₀_assoc]
def zw {G : D ⥤ C} {h : C ⥤ Type} (w : ptF D ⟶ G ⋙ h) : ZZ D ⟶ G ⋙ FreeAbelianFunctor.obj h := FreeAbelianFunctor.map w
def idZ (G : D ⥤ C) : ZZ D ⟶ G ⋙ ZZ C := 𝟙 _
theorem pull_eq_pl_idZ (G : D ⥤ C) {E : Fab C} {E' : Fab D} (u : G ⋙ E ⟶ E') (x : Ext.{2} (ZZ C) E q) :
    pull G u q x = pl G (idZ G) u x := (extPullback_id_left G u x).symm
theorem pull_one (G : C ⥤ C) (e : G = 𝟭 C) {E : Fab C} (u : G ⋙ E ⟶ E) (hu : HEq u (𝟙 E))
    (x : Ext.{2} (ZZ C) E q) : pull G u q x = x :=
  (pull_eq_pl_idZ G u x).trans (extPullback_of_eq_id G e _ u (by subst e; rfl) hu x)
theorem pull_pull (G : D ⥤ C) (G' : D' ⥤ D) (G'' : D' ⥤ C) (e : G' ⋙ G = G'') {E : Fab C} {E' : Fab D}
    {E'' : Fab D'} (u : G ⋙ E ⟶ E') (u' : G' ⋙ E' ⟶ E'') (u'' : G'' ⋙ E ⟶ E'')
    (hu : HEq (G'.whiskerLeft u ≫ u') u'') (x : Ext.{2} (ZZ C) E q) :
    pull G' u' q (pull G u q x) = pull G'' u'' q x := by
  subst e
  cases hu
  rw [pull_eq_pl_idZ, pull_eq_pl_idZ, pull_eq_pl_idZ, extPullback_extPullback]; rfl
theorem pull_extPullback (G : D ⥤ C) (G' : D' ⥤ D) (G'' : D' ⥤ C) (e : G' ⋙ G = G'') {h : C ⥤ Type}
    {E : Fab C} {E' : Fab D} {E'' : Fab D'} (w : ptF D ⟶ G ⋙ h) (w'' : ptF D' ⟶ G'' ⋙ h)
    (u : G ⋙ E ⟶ E') (u' : G' ⋙ E' ⟶ E'') (u'' : G'' ⋙ E ⟶ E'') (hw : HEq (G'.whiskerLeft w) w'')
    (hu : HEq (G'.whiskerLeft u ≫ u') u'') (x : Ext.{2} (FreeAbelianFunctor.obj h) E q) :
    pull G' u' q (pl G (zw w) u x) = pl G'' (zw w'') u'' x := by
  subst e
  cases hu; cases hw
  rw [pull_eq_pl_idZ, extPullback_extPullback]; rfl
theorem pl_zw_mk_comp (G : D ⥤ C) {h h' : C ⥤ Type} {E : Fab C} {E' : Fab D} (w : ptF D ⟶ G ⋙ h)
    (t : h ⟶ h') (u : G ⋙ E ⟶ E') (x : Ext.{2} (FreeAbelianFunctor.obj h') E q) :
    pl G (zw w) u ((Ext.mk₀ (FreeAbelianFunctor.map t)).comp x (zero_add q)) = pl G (zw (w ≫ G.whiskerLeft t)) u x :=
  (pl_mk_comp _ _ _ _ x).trans (congrArg (pl G · u x) (FreeAbelianFunctor.map_comp w (G.whiskerLeft t)).symm)
variable {S : Type} [CommRing S]
def elF (G : D ⥤ C) (h : C ⥤ Type) (w : ptF D ⟶ G ⋙ h) : D ⥤ h.Elements where
  obj d := h.elementsMk (G.obj d) (w.app d ⟨⟩)
  map a := ⟨G.map a, (NatTrans.naturality_apply w a ⟨⟩).symm⟩
  map_id d := Functor.Elements.hom_ext (G.map_id d)
  map_comp a b := Functor.Elements.hom_ext (G.map_comp a b)
def tau (h : C ⥤ Type) : ptF h.Elements ⟶ CategoryOfElements.π h ⋙ h where
  app c := TypeCat.ofHom fun _ => c.2
  naturality c c' g := by ext; exact g.2.symm
theorem tau_tot (h : C ⥤ Type) : IsTot (tau h) := fun c =>
  ⟨fun ⟨x, _⟩ ⟨y, _⟩ e => by
    obtain rfl : x = y := e
    rfl, fun z => ⟨⟨z, ⟨⟩⟩, rfl⟩⟩
theorem rep_bij (G : D ⥤ C) (h : C ⥤ Type) (w : ptF D ⟶ G ⋙ h) [(elF G h w).IsEquivalence]
    (F : C ⥤ ModuleCat.{0} S) (q : ℕ) :
    Bijective fun x : FunctorExtGroup (FreeAbelianFunctor.obj h) F q =>
      FunctorExtGroup.pb (P := G ⋙ FreeAbelianFunctor.obj h) (F := G ⋙ F) (FreeAbelianFunctor.map w) (FunctorExtGroup.res G x) := by
  have a := slice C h _ h (tau h) (tau_tot h) S F q
  have b := PerfectRingCohomology.eqv h.Elements D (elF G h w) (FreeAbelianFunctor.obj (ptF h.Elements)) S (CategoryOfElements.π h ⋙ F) q
  have e : ∀ x : FunctorExtGroup (FreeAbelianFunctor.obj h) F q, FunctorExtGroup.res (elF G h w) (FunctorExtGroup.pb (P := CategoryOfElements.π h ⋙ FreeAbelianFunctor.obj h)
      (F := CategoryOfElements.π h ⋙ F) (FreeAbelianFunctor.map (tau h)) (FunctorExtGroup.res (CategoryOfElements.π h) x)) =
      FunctorExtGroup.pb (P := G ⋙ FreeAbelianFunctor.obj h) (F := G ⋙ F) (FreeAbelianFunctor.map w) (FunctorExtGroup.res G x) := fun x => by
    refine (FunctorExtGroup.res_pullback (elF G h w) (FreeAbelianFunctor.map (tau h)) _).trans ?_
    exact congrArg (FunctorExtGroup.pb (P := G ⋙ FreeAbelianFunctor.obj h) (F := G ⋙ F) (FreeAbelianFunctor.map w))
      (PerfectRingCohomology.resComp C h.Elements D (CategoryOfElements.π h) (elF G h w) (FreeAbelianFunctor.obj h) S F q x).1.symm
  exact ⟨fun x y k => (b.comp a).1 ((e x).trans (k.trans (e y).symm)),
    fun z => ((b.comp a).2 z).imp fun x k => (e x).symm.trans k⟩
end
end
end PerfectRingCohomology.LP
end
section

open CategoryTheory CategoryTheory.Abelian Function PadicHodge AlgebraicGeometry UnitarySimilitudeShimura

namespace PerfectRingCohomology.LP
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p)
variable {R R' R'' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R'] [CommRing R'']
  [Algebra R₀ R'']
open K
theorem ρA_comp (φ : R →ₐ[R₀] R') (ψ : R' →ₐ[R₀] R'') (n q : ℕ) (x : AffineModPowCohomology ι R n q) :
    ρA ι ψ n q (ρA ι φ n q x) = ρA ι (ψ.comp φ) n q x := by
  have e : TestObjectOver.G ι ψ ⋙ TestObjectOver.G ι φ = TestObjectOver.G ι (ψ.comp φ) := by rfl
  have e' : HEq ((TestObjectOver.G ι ψ).whiskerLeft (uA ι φ n) ≫ uA ι ψ n) (uA ι (ψ.comp φ) n) := HEq.rfl
  rw [ρA_eq, ρA_eq, ρA_eq]
  exact pull_pull (E := (ab _).obj (RelativeModPowFunctor ι R n)) _ _ _ e _ _ _ e' x
theorem ρA_id (n q : ℕ) (x : AffineModPowCohomology ι R n q) : ρA ι (AlgHom.id R₀ R) n q x = x := by
  have e : TestObjectOver.G ι (AlgHom.id R₀ R) = 𝟭 _ := by rfl
  have e' : HEq (uA ι (AlgHom.id R₀ R) n) (𝟙 ((ab _).obj (RelativeModPowFunctor ι R n))) := HEq.rfl
  exact (ρA_eq ι _ n q x).trans (pull_one (E := (ab _).obj (RelativeModPowFunctor ι R n)) _ e _ e' x)
variable (R) in
def tiltModTToModP (c : TestObjectOver ι R) : (onE (ptR ι R) (TiltModTFunctor p)).obj c →ₛₗ[algebraMap (Ainf p) (IntegralBaseChange ι R)] (RelativeModPowFunctor ι R 1).obj c :=
  (L.mod_pow_coefficient_comparison_all ι R).ft.choose c
theorem aF_mk_eq_theta (c : TestObjectOver ι R) (w : c.1.W) :
    tiltModTToModP ι R c (Submodule.Quotient.mk w) = RelativeTestRingModPow.mk ι c 1 (c.1.θ w) := (L.mod_pow_coefficient_comparison_all ι R).ft.choose_spec.2.1 c w
variable (R) in
def uF : (ab _).obj (onE (ptR ι R) (TiltModTFunctor p)) ⟶ (ab _).obj (RelativeModPowFunctor ι R 1) :=
  semiMk (tiltModTToModP ι R) (L.mod_pow_coefficient_comparison_all ι R).ft.choose_spec.2.2
theorem semi_uF : Semi (algebraMap (Ainf p) (IntegralBaseChange ι R)) (uF ι R) :=
  semiMk_semi _ (L.mod_pow_coefficient_comparison_all ι R).ft.choose_spec.2.2
instance : IsIso (uF ι R) := by
  have : ∀ c, IsIso ((uF ι R).app c) := fun c => (ConcreteCategory.isIso_iff_bijective _).2
    ⟨fun x y e => ULift.ext _ _ (((L.mod_pow_coefficient_comparison_all ι R).ft.choose_spec.1 c).1 (congrArg ULift.down e)),
      fun y => (((L.mod_pow_coefficient_comparison_all ι R).ft.choose_spec.1 c).2 y.down).elim fun x e => ⟨⟨x⟩, congrArg ULift.up e⟩⟩
  exact NatIso.isIso_of_isIso_app _
theorem uF_comp_uA (φ : R →ₐ[R₀] R') : (TestObjectOver.G ι φ).whiskerLeft (uF ι R) ≫ uA ι φ 1 = uF ι R' := by
  ext c ⟨x⟩
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg ULift.up ((aF_mk_eq_theta ι ((TestObjectOver.G ι φ).obj c) w).trans (aF_mk_eq_theta ι c w).symm)
variable {X : SmallScheme₃} {f : X ⟶ Sp R₀} {B B' : Type} [CommRing B] [CommRing B']
variable {ι} in
def IsPointOf (v : Sp B ⟶ X) (ξ : ptR ι R ⟶ pt ι f) (ψ : B →+* R) : Prop :=
  ∀ c y, spectrumMap₂ (y.1.comp ψ) ≫ v = (ξ.app c y).1
def tw {v : Sp B ⟶ X} {ξ : ptR ι R ⟶ pt ι f} {ψ : B →+* R} (h : IsPointOf v ξ ψ) :
    ptF (TestObjectOver ι R) ⟶ CategoryOfElements.map ξ ⋙ fib ι f v where
  app c := TypeCat.ofHom fun _ => ⟨c.2.1.comp ψ, h c.1 c.2⟩
  naturality c c' a := by
    ext; exact Subtype.ext (congrArg (fun y : (ptR ι R).obj c'.1 => y.1.comp ψ) a.2.symm)
def Ψ {v : Sp B ⟶ X} {ξ : ptR ι R ⟶ pt ι f} {ψ : B →+* R} (h : IsPointOf v ξ ψ) (q : ℕ) :
    FunctorExtGroup (FreeAbelianFunctor.obj (fib ι f v)) (onE (pt ι f) (TiltModTFunctor p)) q →ₛₗ[algebraMap (Ainf p) (IntegralBaseChange ι R)] AffineModPowCohomology ι R 1 q :=
  (FunctorExtGroup.semilinearMap₂ (P := ZZ (TestObjectOver ι R)) (uF ι R) (semi_uF ι)).comp
    ((FunctorExtGroup.pb (P := CategoryOfElements.map ξ ⋙ FreeAbelianFunctor.obj (fib ι f v))
      (F := CategoryOfElements.map ξ ⋙ onE (pt ι f) (TiltModTFunctor p)) (FreeAbelianFunctor.map (tw ι h))).comp
      (FunctorExtGroup.res (CategoryOfElements.map ξ)))
theorem fibreComparison_eq_extPullback {v : Sp B ⟶ X} {ξ : ptR ι R ⟶ pt ι f} {ψ : B →+* R} (h : IsPointOf v ξ ψ) (q : ℕ) (x) :
    Ψ ι h q x = pl (E := (ab _).obj (onE (pt ι f) (TiltModTFunctor p))) (CategoryOfElements.map ξ)
      (zw (tw ι h)) (uF ι R) x := rfl
theorem Ψ_congr {v : Sp B ⟶ X} {ξ ξ' : ptR ι R ⟶ pt ι f} {ψ ψ' : B →+* R} (h : IsPointOf v ξ ψ)
    (h' : IsPointOf v ξ' ψ') (e : ψ = ψ') (q : ℕ) (x) : Ψ ι h q x = Ψ ι h' q x := by
  subst e
  obtain rfl : ξ = ξ' := by ext c y; exact Subtype.ext ((h c y).symm.trans (h' c y))
  rfl
def pφ (φ : R →ₐ[R₀] R') : ptR ι R' ⟶ ptR ι R where
  app c := TypeCat.ofHom fun y => ⟨y.1.comp φ, by rw [RingHom.comp_assoc, AlgHom.comp_algebraMap, y.2]⟩
theorem ρA_Ψ {v : Sp B ⟶ X} {ξ : ptR ι R ⟶ pt ι f} {ψ : B →+* R} (h : IsPointOf v ξ ψ) (φ : R →ₐ[R₀] R')
    {ξ' : ptR ι R' ⟶ pt ι f} {ψ' : B →+* R'} (h' : IsPointOf v ξ' ψ') (e : (φ : R →+* R').comp ψ = ψ')
    (q : ℕ) (x) : ρA ι φ 1 q (Ψ ι h q x) = Ψ ι h' q x := by
  have k : IsPointOf v (pφ ι φ ≫ ξ) ((φ : R →+* R').comp ψ) := fun c y => h c ((pφ ι φ).app c y)
  have e1 : TestObjectOver.G ι φ ⋙ CategoryOfElements.map ξ = CategoryOfElements.map (pφ ι φ ≫ ξ) := by rfl
  have e2 : HEq ((TestObjectOver.G ι φ).whiskerLeft (tw ι h)) (tw ι k) := HEq.rfl
  rw [← Ψ_congr ι k h' e q x, ρA_eq, fibreComparison_eq_extPullback, fibreComparison_eq_extPullback]
  exact pull_extPullback (E := (ab _).obj (onE (pt ι f) (TiltModTFunctor p))) _ _ _ e1 _ _ _ _ _ e2 (heq_of_eq (uF_comp_uA ι φ)) x
theorem fibreComparison_pullback {v : Sp B ⟶ X} {v' : Sp B' ⟶ X} (χ : B →+* B') (e : spectrumMap₂ χ ≫ v = v')
    {ξ : ptR ι R ⟶ pt ι f} {ψ : B' →+* R} (h : IsPointOf v' ξ ψ) (h' : IsPointOf v ξ (ψ.comp χ)) (q : ℕ) (x) :
    Ψ ι h q (FunctorExtGroup.pb (FreeAbelianFunctor.map (ChartCoverNerve.fibMap ι χ e)) x) = Ψ ι h' q x := by
  have e2 : tw ι h ≫ (CategoryOfElements.map ξ).whiskerLeft (ChartCoverNerve.fibMap ι χ e) = tw ι h' := by rfl
  rw [fibreComparison_eq_extPullback, fibreComparison_eq_extPullback, ← e2]
  exact pl_zw_mk_comp (E := (ab _).obj (onE (pt ι f) (TiltModTFunctor p))) _ _ _ _ x
theorem Ψ_bij {v : Sp R ⟶ X} (hv : v ≫ f = spectrumMap₂ (algebraMap R₀ R)) {ξ : ptR ι R ⟶ pt ι f}
    (h : IsPointOf v ξ (RingHom.id R)) (q : ℕ) : Bijective (Ψ ι h q) := by
  let G := elF (CategoryOfElements.map ξ) (fib ι f v) (tw ι h)
  have : G.Faithful := ⟨fun e => Functor.Elements.hom_ext (congrArg (fun t => t.1.1) e)⟩
  have : G.Full := ⟨fun {d d'} g => ⟨⟨g.1.1, Subtype.ext (congrArg (fun z : (fib ι f v).obj (G.obj d').1 => z.1) g.2)⟩,
    Functor.Elements.hom_ext (Functor.Elements.hom_ext rfl)⟩⟩
  have : G.EssSurj := ⟨by
    rintro @⟨@⟨c, x⟩, ⟨y, hy⟩⟩
    have k : y.comp (algebraMap R₀ R) = c.o.comp ι := by
      have := x.2
      rw [← show _ = x.1 from hy, Category.assoc, hv, ← Spec.map_comp] at this
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
    have : ∀ x' (_ : ξ.app c ⟨y, k⟩ = x') hy,
        G.essImage ((fib ι f v).elementsMk ((pt ι f).elementsMk c x') ⟨y, hy⟩) := by
      rintro _ rfl _; exact ⟨(ptR ι R).elementsMk c ⟨y, k⟩, ⟨Iso.refl _⟩⟩
    exact this x (Subtype.ext ((h c ⟨y, k⟩).symm.trans hy)) hy⟩
  have : G.IsEquivalence := {}
  refine Bijective.comp (g := FunctorExtGroup.semilinearMap₂ (P := ZZ (TestObjectOver ι R)) (uF ι R) (semi_uF ι)) ?_
    (rep_bij _ _ (tw ι h) (onE (pt ι f) (TiltModTFunctor p)) q)
  refine bijective_iff_has_inverse.2 ⟨fun x => Ext.comp x (Ext.mk₀ (inv (uF ι R))) (add_zero q),
    fun x => (post_post (P := ZZ _) x _ _).trans ?_, fun x => (post_post (P := ZZ _) x _ _).trans ?_⟩
  · rw [IsIso.hom_inv_id]; exact Ext.comp_mk₀_id _
  · rw [IsIso.inv_hom_id]; exact Ext.comp_mk₀_id _
def ξv {v : Sp R ⟶ X} (hv : v ≫ f = spectrumMap₂ (algebraMap R₀ R)) : ptR ι R ⟶ pt ι f where
  app c := TypeCat.ofHom fun y => ⟨spectrumMap₂ y.1 ≫ v, by
    rw [Category.assoc, hv, ← Spec.map_comp, ← CommRingCat.ofHom_comp, y.2]⟩
  naturality c c' a := by
    ext y
    refine Subtype.ext ?_
    change Spec.map (CommRingCat.ofHom y.1 ≫ CommRingCat.ofHom a.g) ≫ v = _
    rw [Spec.map_comp, Category.assoc]; rfl
end
end PerfectRingCohomology.LP
end
section

open CategoryTheory Function PadicHodge AlgebraicGeometry UnitarySimilitudeShimura Ideal

namespace PerfectRingCohomology.LP
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ}
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R']
open K K.Z
variable (R) in
abbrev ax (x : Fl p) : IntegralBaseChange ι R := algebraMap (Ainf p) (IntegralBaseChange ι R) (tm x)
theorem map_alg (φ : R →ₐ[R₀] R') (a : Ainf p) :
    IntegralBaseChange.map ι φ (algebraMap (Ainf p) (IntegralBaseChange ι R) a) = algebraMap (Ainf p) (IntegralBaseChange ι R') a := IntegralBaseChange.map_o ι φ _
theorem restriction_almost_localization (hg : Good (UntiltModPowFunctor p 1)) [Algebra R R'] [IsScalarTower R₀ R R'] (T : Fin d → R) (hT : Chart R₀ T)
    (s : R) [IsLocalization.Away s R'] (q : ℕ) (x : Fl p) (hx : nF x < 1) :
    (∀ z, ρA ι (ph R₀ R R') 1 q z = 0 → ∃ N : ℕ, (ax ι R x ^ 2 * IntegralBaseChange.r ι s ^ N) • z = 0) ∧
    ∀ z', ∃ (N : ℕ) (z : AffineModPowCohomology ι R 1 q), ρA ι (ph R₀ R R') 1 q z =
      IntegralBaseChange.map ι (ph R₀ R R') (ax ι R x ^ 2 * IntegralBaseChange.r ι s ^ N) • z' := by
  have hT' := chart_loc (R' := R') T s hT
  have ok := (L.ac ι T hT).2.2 1 hg (L.fntAll.an 1)
  have ok' := (L.ac ι _ hT').2.2 1 hg (L.fntAll.an 1)
  have c1 := ((L.cmp' ι T hT _ ok).2.2.2 q) x hx
  have c2 := ((L.cmp' ι _ hT' _ ok').2.2.2 q) x hx
  have chg := L.chgAll ι T (ph R₀ R R') (T' := ChartCoordinatesImage R' T) fun _ => rfl
  have e : ∀ g x, Sqm (R' := R') ι T 1 ((toricTowerModPowData ι T 1).N.ρ g x) =
      (toricTowerModPowData ι (ChartCoordinatesImage R' T) 1).N.ρ g (Sqm ι T 1 x) := fun g x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (chg.act g.toAdd y)
  refine chase ((toricTowerModPowData ι T 1).cmp q) ((toricTowerModPowData ι (ChartCoordinatesImage R' T) 1).cmp q) ((Sm.contMap _ e).H q)
    (ρA ι (ph R₀ R R') 1 q) (fun x => ?_) _ (IntegralBaseChange.r ι s) c1 (by rwa [map_alg])
    (IsLocalizationUpToTorsion.H _ (IsLocalizationUpToTorsion.cx e (Sqm_lc ι T s 1)) q)
  rw [ρA_eq]
  refine L.nat' ι hT hT' (ph R₀ R R') (fun _ => rfl) _ _ ok ok' (uA ι (ph R₀ R R') 1) _ e
    (fun c τ x => ?_) q x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (fun t => ULift.up (RelativeTestRingModPow.mk ι c 1 t)) (chg.ev c τ y).symm
theorem localization_statement_for_chart (hg : Good (UntiltModPowFunctor p 1)) (φ : R →ₐ[R₀] R') (T : Fin d → R) (hT : Chart R₀ T) (s : R)
    (h : letI := φ.toRingHom.toAlgebra; IsLocalization.Away s R') (q : ℕ) (x : Fl p) (hx : nF x < 1) :
    (∀ z, ρA ι φ 1 q z = 0 → ∃ N : ℕ, ax ι R x • IntegralBaseChange.r ι (s ^ N) • z = 0) ∧
    ∀ z', ∃ (N : ℕ) (z : AffineModPowCohomology ι R 1 q), ρA ι φ 1 q z = ax ι R' x • IntegralBaseChange.r ι (φ s ^ N) • z' := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower R₀ R R' := .of_algebraMap_eq fun a => (φ.commutes a).symm
  obtain ⟨y, hy, c, hc⟩ := exists_root (R := Ainf p) 2 x hx
  have e : ∀ (R : Type) [CommRing R] [Algebra R₀ R], ax ι R x = ax ι R y ^ 2 * algebraMap _ _ c :=
    fun R _ _ => by simpa using congrArg (algebraMap (Ainf p) (IntegralBaseChange ι R)) hc
  obtain ⟨a, b⟩ := restriction_almost_localization (R' := R') ι hg T hT s q y hy
  have k : ph R₀ R R' = φ := AlgHom.ext fun _ => rfl
  rw [k] at a b
  refine ⟨fun z hz => (a z hz).imp fun N h => ?_, fun z' => ?_⟩
  · rw [smul_smul, e, map_pow, mul_right_comm, mul_comm, mul_smul, h, smul_zero]
  · obtain ⟨N, z, h⟩ := b z'
    refine ⟨N, algebraMap (Ainf p) (IntegralBaseChange ι R) c • z, ?_⟩
    rw [map_smulₛₗ, h, map_alg, map_mul, map_pow, map_pow, map_alg, IntegralBaseChange.map_r, smul_smul, smul_smul, e,
      map_pow]
    congr 1; ring
theorem prod {J : Type} [Fintype J] [DecidableEq J] (hg : Good (UntiltModPowFunctor p 1)) (W : J → Type)
    [∀ j, CommRing (W j)] [∀ j, Algebra R₀ (W j)] (T : ∀ j, Fin d → W j) (hT : ∀ j, Chart R₀ (T j))
    (q : ℕ) (x : Fl p) (hx : nF x < 1) :
    (∀ z, (∀ j, ρA ι (Pi.evalAlgHom R₀ W j) 1 q z = 0) → ax ι (∀ j, W j) x • z = 0) ∧
    ∀ z' : ∀ j, AffineModPowCohomology ι (W j) 1 q, ∃ z, ∀ j, ρA ι (Pi.evalAlgHom R₀ W j) 1 q z = ax ι (W j) x • z' j := by
  have ch : Chart R₀ fun i j => T j i := ⟨fun i => Pi.isUnit_iff.2 fun j => (hT j).1 i, by
    let := fun j => (MvPolynomial.aeval (R := R₀) (T j)).toRingHom.toAlgebra
    have : ∀ j, Algebra.Etale (MvPolynomial (Fin d) R₀) (W j) := fun j => (hT j).2
    convert RingHom.etale_algebraMap.2 (inferInstance : Algebra.Etale (MvPolynomial (Fin d) R₀) (∀ j, W j))
    refine MvPolynomial.ringHom_ext (fun a => funext fun j => ?_) fun i => funext fun j => ?_ <;>
      simp [RingHom.algebraMap_toAlgebra]⟩
  have l := fun j => localization_statement_for_chart ι hg (Pi.evalAlgHom R₀ W j) _ ch (Pi.single j 1) (by
    let := (Pi.evalAlgHom R₀ W j).toRingHom.toAlgebra
    exact IsLocalization.away_of_isIdempotentElem (by simp [IsIdempotentElem, ← Pi.single_mul])
      (RingHom.ker_evalRingHom _ _) (Function.surjective_eval j)) q x hx
  have id : ∀ j N, (Pi.single j 1 : ∀ j, W j) * Pi.single j 1 ^ N = Pi.single j 1 := fun j N => by
    rw [← pow_succ']
    exact IsIdempotentElem.pow_succ_eq N (by simp [IsIdempotentElem, ← Pi.single_mul])
  refine ⟨fun z hz => ?_, fun z' => ?_⟩
  · have : ∀ j, IntegralBaseChange.r ι (Pi.single j 1 : ∀ j, W j) • ax ι _ x • z = 0 := fun j => by
      obtain ⟨N, h⟩ := (l j).1 z (hz j)
      rw [smul_smul] at h
      rw [← id j N, map_mul, smul_smul, mul_assoc, mul_comm _ (ax ι _ x), mul_smul, h, smul_zero]
    rw [← one_smul (IntegralBaseChange ι (∀ j, W j)) (_ • z), ← map_one (IntegralBaseChange.r ι), ← Finset.univ_sum_single (1 : ∀ j, W j),
      map_sum, Finset.sum_smul]
    exact Finset.sum_eq_zero fun j _ => this j
  · choose N z h using fun j => (l j).2 (z' j)
    refine ⟨∑ j, IntegralBaseChange.r ι (Pi.single j 1 : ∀ j, W j) • z j, fun j => ?_⟩
    rw [map_sum, Finset.sum_eq_single j (fun i _ e => by
      rw [map_smulₛₗ, IntegralBaseChange.map_r]; simp [Pi.single_eq_of_ne e.symm]) (by simp), map_smulₛₗ, IntegralBaseChange.map_r, h]
    simp
variable (R) in
def AinfModPCohomology (q : ℕ) : Type 2 := AffineModPowCohomology ι R 1 q
instance (q : ℕ) : AddCommGroup (AinfModPCohomology ι R q) := inferInstanceAs (AddCommGroup (AffineModPowCohomology ι R 1 q))
instance (q : ℕ) : Module (IntegralBaseChange ι R) (AinfModPCohomology ι R q) := inferInstanceAs (Module _ (AffineModPowCohomology ι R 1 q))
instance (q : ℕ) : Module (Ainf p) (AinfModPCohomology ι R q) := Module.compHom _ (algebraMap (Ainf p) (IntegralBaseChange ι R))
theorem AinfModPCohomology.smul (q : ℕ) (a : Ainf p) (z : AinfModPCohomology ι R q) : a • z = algebraMap (Ainf p) (IntegralBaseChange ι R) a • z := rfl
def AinfModPCohomology.ρ (φ : R →ₐ[R₀] R') (q : ℕ) : AinfModPCohomology ι R q →ₗ[Ainf p] AinfModPCohomology ι R' q where
  toFun := ρA ι φ 1 q
  map_add' := map_add (ρA ι φ 1 q)
  map_smul' a z := ((ρA ι φ 1 q).map_smulₛₗ _ z).trans (congrArg (· • ρA ι φ 1 q z) (map_alg ι φ a))
theorem AinfModPCohomology.ρ_id (φ : R →ₐ[R₀] R) (h : ∀ w, φ w = w) (q : ℕ) : AinfModPCohomology.ρ ι φ q = LinearMap.id := by
  obtain rfl : φ = AlgHom.id _ _ := AlgHom.ext h
  exact LinearMap.ext fun z => ρA_id ι 1 q z
theorem AinfModPCohomology.ρ_comp {R'' : Type} [CommRing R''] [Algebra R₀ R''] (φ : R →ₐ[R₀] R') (ψ : R' →ₐ[R₀] R'')
    (χ : R →ₐ[R₀] R'') (h : ∀ w, χ w = ψ (φ w)) (q : ℕ) : AinfModPCohomology.ρ ι χ q = AinfModPCohomology.ρ ι ψ q ∘ₗ AinfModPCohomology.ρ ι φ q := by
  obtain rfl : χ = ψ.comp φ := AlgHom.ext h
  exact LinearMap.ext fun z => (ρA_comp ι φ ψ 1 q z).symm
def AinfModPCohomology.act (q : ℕ) : R →+* Module.End (Ainf p) (AinfModPCohomology ι R q) where
  toFun w := ⟨⟨fun z => IntegralBaseChange.r ι w • z, smul_add _⟩, fun a z =>
    smul_comm (IntegralBaseChange.r ι w) (algebraMap (Ainf p) (IntegralBaseChange ι R) a) z⟩
  map_one' := LinearMap.ext fun z => by simp
  map_mul' a b := LinearMap.ext fun z => by simp [mul_smul]
  map_zero' := LinearMap.ext fun z => by simp
  map_add' a b := LinearMap.ext fun z => by simp [add_smul]
theorem HA_p_smul_eq_zero (q : ℕ) (z : AffineModPowCohomology ι R 1 q) : (p : IntegralBaseChange ι R) • z = 0 := by
  have : (p : IntegralBaseChange ι R) • 𝟙 (RelativeModPowFunctor ι R 1) = 0 := by
    ext c (y : RelativeTestRingModPow ι c 1)
    change (p : IntegralBaseChange ι R) • y = 0
    rw [Algebra.smul_def, map_natCast, show (p : RelativeTestRingModPow ι c 1) = 0 from (map_natCast (RelativeTestRingModPow.mk ι c 1) p).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton.2 (by simp))), zero_mul]
  rw [FunctorExtGroup.smul_def, this, FunctorExtGroup.map_zero']
theorem AinfModPCohomology.kp (q : ℕ) (z : AinfModPCohomology ι R q) : (p : Ainf p) • z = 0 := by
  rw [AinfModPCohomology.smul, map_natCast]; exact HA_p_smul_eq_zero ι q z
theorem AinfModPCohomology.kt (q : ℕ) (z : AinfModPCohomology ι R q) : tm (pb p) • z = 0 := by
  rw [AinfModPCohomology.smul, algebraMap_tm_pb_eq_p]; exact HA_p_smul_eq_zero ι q z
variable {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ} (P : FiniteMapToProjectiveSpace f r)
def GG (q : ℕ) : Finset (Fin (r + 1)) ⥤ ModuleCat.{2} (Ainf p) where
  obj J := ModuleCat.of _ (AinfModPCohomology ι (P.W J) q)
  map h := ModuleCat.ofHom (AinfModPCohomology.ρ ι (P.ρ (leOfHom h)) q)
  map_id _ := congrArg ModuleCat.ofHom (AinfModPCohomology.ρ_id ι _ (ChartCoverNerve.ρ_refl _) q)
  map_comp a b := congrArg ModuleCat.ofHom
    (AinfModPCohomology.ρ_comp ι _ _ _ (fun w => (ChartCoverNerve.ρ_ρ (leOfHom a) (leOfHom b) w).symm) q)
theorem chartJ (h : ChartCoverNerve.HasNerveCharts (P := P) d) {J : Finset (Fin (r + 1))} {j} (hj : j ∈ J) :
    ∃ T : Fin d → P.W J, Chart R₀ T := by
  classical
  have : ChartCoverNerve.im (fun i : Fin (r + 1) => if i ∈ J then i else j) = J := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun hk => ⟨k, if_pos hk⟩⟩
    rintro ⟨i, rfl⟩
    split_ifs <;> assumption
  rw [← this]
  exact h r _
def CohomologyQuasiCoherentSystem (hg : Good (UntiltModPowFunctor p 1)) (h : ChartCoverNerve.HasNerveCharts (P := P) d) (q : ℕ) : AlmostQuasiCoherent.AlmostQuasiCoherentSystem.{2} p P where
  G := GG ι P q
  act J := AinfModPCohomology.act ι q
  act_map h w y := ((ρA ι (P.ρ h) 1 q).map_smulₛₗ _ y).trans
    (congrArg (· • ρA ι (P.ρ h) 1 q y) (IntegralBaseChange.map_r ι _ w))
  kp J := AinfModPCohomology.kp ι q
  kt J := AinfModPCohomology.kt ι q
  loc x hx J J' e j hj := by
    obtain ⟨-, -, -, -, -, -, l, -⟩ := T.chartRingFunctoriality_holds f r P
    obtain ⟨T, hT⟩ := chartJ P h hj
    obtain ⟨a, b⟩ := localization_statement_for_chart ι hg (P.ρ e) T hT _ (l J J' j hj e) q x hx
    exact ⟨b, a⟩
theorem QQ_loc_of_good (hg : Good (UntiltModPowFunctor p 1)) (h : ChartCoverNerve.HasNerveCharts (P := P) d) (hK : LocalCohomologyAlmostBaseChange p) (hb : Base ι) (q : ℕ)
    (x : Fl p) (hx : nF x < 1) (j) : AlmostQuasiCoherent.Loc (ι := ι) (CohomologyQuasiCoherentSystem ι P hg h q) x j := by
  obtain ⟨T, hT⟩ := chartJ P h (Finset.mem_singleton_self j)
  obtain ⟨L, hf, hL, F, i1, i2, fin, u, h1, h2, h3, h4⟩ := hK ι hb T hT q x hx
  have t : θ p (tm x) = x.untilt := WittVector.fontaineTheta_teichmuller x
  refine ⟨L, hf, hL, F, i1, i2, fin, u, h1, fun s b y e => (h2 s y).trans (by rw [← e]; rfl),
    fun z => ?_, fun n y b e => ?_⟩
  · obtain ⟨n, y, b, e⟩ := h3 z
    choose b' hb' using fun i => (ai (p := p)).surj (b i)
    rw [← t] at e
    refine (show tm x • (show AinfModPCohomology ι _ q from z) = ∑ i, b' i • (show AinfModPCohomology ι _ q from u (y i)) from
      e.trans (Finset.sum_congr rfl fun i _ => by rw [← hb']; rfl)) ▸ ?_
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · simp only [map_mul, t]
    exact h4 n y _ e
end
end PerfectRingCohomology.LP
end
section

open CategoryTheory Function PadicHodge AlgebraicGeometry UnitarySimilitudeShimura Ideal

namespace PerfectRingCohomology.LP
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ}
open K ChartCoverNerve
variable (p) in
def her : Serre.{2} (Ainf p) where
  P N _ _ := ∀ N' : Submodule (Ainf p) N, IsAlmostFinitelyGenerated p (Ainf p) N'
  zero N _ _ _ N' x _ := ⟨⊥, Submodule.fg_bot, fun _ => Subsingleton.elim _ _⟩
  ext f g e h₁ h₃ N' x hx := by
    obtain ⟨y, hy, c, hc⟩ := exists_root (R := Ainf p) 2 x hx
    obtain ⟨A, hA, a⟩ := h₁ (N'.comap f) y hy
    obtain ⟨B, hB, b⟩ := h₃ (N'.map g) y hy
    let f' : N'.comap f →ₗ[Ainf p] N' := f.restrict fun _ h => h
    let g' : N' →ₗ[Ainf p] N'.map g := g.restrict fun _ h => Submodule.mem_map_of_mem h
    have s : Surjective g' := fun ⟨_, w, hw, rfl⟩ => ⟨⟨w, hw⟩, rfl⟩
    obtain ⟨B', hB', e'⟩ : ∃ B' : Submodule (Ainf p) N', B'.FG ∧ B'.map g' = B := by
      obtain ⟨t, rfl⟩ := hB
      classical
      refine ⟨Submodule.span _ (t.image (surjInv s)), Submodule.fg_span (Finset.finite_toSet _), ?_⟩
      rw [Submodule.map_span, Finset.coe_image, Set.image_image]; simp [surjInv_eq s]
    refine ⟨A.map f' ⊔ B', (hA.map _).sup hB', fun w => ?_⟩
    obtain ⟨n, hn, k⟩ := e'.ge (b (g' w))
    obtain ⟨v, hv⟩ := (e (algebraMap _ (Ainf p) (tm y) • w - n).1).1 (by
      have := congrArg Subtype.val k
      change g n.1 = _ • g w.1 at this
      simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, this, sub_self])
    have hv' : f' ⟨v, by rw [Submodule.mem_comap, hv]; exact Subtype.prop _⟩ = _ := Subtype.ext hv
    rw [hc, mul_comm, mul_smul, sq, mul_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [← sub_add_cancel (algebraMap _ (Ainf p) (tm y) • w) n, smul_add, ← hv', ← map_smul]
    exact add_mem (Submodule.mem_sup_left (Submodule.mem_map_of_mem (a _)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ hn))
theorem her_of_isAlmostFinitelyGenerated {N : Type 2} [AddCommGroup N] [Module (Ainf p) N] (h1 : Kill (p : Ainf p) N)
    (h2 : Kill (tm (pb p)) N) (h : IsAlmostFinitelyGenerated p (Ainf p) N) : (her p).P N := fun N' =>
  PhiModuleAlgebra.serre.sub _ _ N'.subtype h1 ⟨1, fun y => by rw [pow_one]; exact h2 y⟩
    (fun x _ y e => by rw [show y = 0 from Subtype.ext e, smul_zero]) h
theorem kill_H {R : Type} [CommRing R] (K : Cx.{2} R) {c : R} {n : ℕ} (h : Kill c (K.X n)) :
    Kill c (K.H n) := fun x => by
  obtain ⟨z, rfl⟩ := K.cl_surj n x
  rw [← map_smul, show c • z = 0 from Subtype.ext (h z.1), map_zero]
theorem functorExtGroup_wittQuotient_annihilated {C : Type 1} [Category.{0} C] (G : C ⥤ Pf p) (Q : Fab C) (q : ℕ) {c : Ainf p}
    (hc : c ∈ span {(p : Ainf p), tm (pb p)}) : Kill c (FunctorExtGroup Q (G ⋙ TiltModTFunctor p) q) := fun z => by
  have : c • 𝟙 (G ⋙ TiltModTFunctor p) = 0 := by
    ext d y
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hc trivial)
  rw [FunctorExtGroup.smul_def, this, FunctorExtGroup.map_zero']
variable {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ} {P : FiniteMapToProjectiveSpace f r} (ha : Aff P)
theorem from_f (J : Finset (Fin (r + 1))) (hJ : J.Nonempty) :
    (ha J hJ).fromSpec ≫ f = spectrumMap₂ (algebraMap R₀ (P.W J)) := by
  obtain ⟨-, -, -, _, h, -⟩ := T.chartRingFunctoriality_holds f r P
  exact h J hJ
theorem v_f (a : ℕ) : v ha a ≫ f = spectrumMap₂ (algebraMap R₀ (NerveRing P a)) := ChartNerveMaps.ext_pi _ _ _ fun I => by
  rw [← Category.assoc, v_eval, ← ChartNerveMaps.specMap_comp₉]; exact from_f ha _ (im_ne I)
theorem cov : Cov ha ι := fun c => by
  obtain ⟨n, e, k, he, h⟩ := c.1.genA.cov' X c.2.1 _ P.U fun q _ =>
    TopologicalSpace.Opens.mem_iSup.1 (P.cov.ge trivial)
  have : ∀ j, ∃ φ : P.W (im fun _ : Fin 1 => k j) →+* c.1.A ⧸ span {1 - e j},
      spectrumMap₂ φ ≫ (ha _ (im_ne _)).fromSpec = spectrumMap₂ (ChartNerveMaps.q (e j)) ≫ c.2.1 := fun j => ChartNerveMaps.lift _ _ (by
    obtain ⟨y, hy⟩ := h j (.of _) (CommRingCat.ofHom (ChartNerveMaps.q (e j))) (by
      change IsUnit (ChartNerveMaps.q (e j) (e j)); rw [ChartNerveMaps.q_e]; exact isUnit_one)
    rw [show P.ChartIntersection (im fun _ : Fin 1 => k j) = P.U (k j) by simp [FiniteMapToProjectiveSpace.ChartIntersection], ← hy]
    exact (ChartNerveMaps.range_comp_le _ _).trans (Scheme.Opens.range_ι _).le)
  choose φ hφ using this
  let E := RingEquiv.ofBijective _ (ChartNerveMaps.pi_bij he)
  let y : NerveRing P 0 →+* c.1.A := (E.symm : _ →+* _).comp
    (RingHom.pi fun j => (φ j).comp (Pi.evalRingHom _ fun _ => k j))
  refine ⟨⟨y, ChartNerveMaps.hom_ext he _ _ fun j => ?_⟩⟩
  have : (ChartNerveMaps.q (e j)).comp y = (φ j).comp (Pi.evalRingHom _ fun _ => k j) :=
    RingHom.ext fun w => congrFun (E.apply_symm_apply _) j
  rw [← Category.assoc, ← ChartNerveMaps.specMap_comp₉, this, ChartNerveMaps.specMap_comp₉, Category.assoc, v_eval, hφ]
section
variable {R R' B B' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R'] [CommRing B]
  [CommRing B']
def Ψi {v : Sp B ⟶ X} {ξ : ptR ι R ⟶ pt ι f} {ψ : B →+* R} (h : IsPointOf v ξ ψ) (q : ℕ) :
    FunctorExtGroup (FreeAbelianFunctor.obj (fib ι f v)) (onE (pt ι f) (TiltModTFunctor p)) q →ₗ[Ainf p] AinfModPCohomology ι R q where
  toFun := Ψ ι h q
  map_add' := map_add (Ψ ι h q)
  map_smul' := (Ψ ι h q).map_smulₛₗ
theorem ρ_Ψi {v : Sp B ⟶ X} {ξ : ptR ι R ⟶ pt ι f} {ψ : B →+* R} (h : IsPointOf v ξ ψ) (φ : R →ₐ[R₀] R')
    {ξ' : ptR ι R' ⟶ pt ι f} {ψ' : B →+* R'} (h' : IsPointOf v ξ' ψ') (e : (φ : R →+* R').comp ψ = ψ')
    (q : ℕ) (x) : AinfModPCohomology.ρ ι φ q (Ψi ι h q x) = Ψi ι h' q x := ρA_Ψ ι h φ h' e q x
theorem point_comparison_pullback {v : Sp B ⟶ X} {v' : Sp B' ⟶ X} (χ : B →+* B') (e : spectrumMap₂ χ ≫ v = v')
    {ξ : ptR ι R ⟶ pt ι f} {ψ : B' →+* R} (h : IsPointOf v' ξ ψ) (h' : IsPointOf v ξ (ψ.comp χ)) (q : ℕ) (x) :
    Ψi ι h q (FunctorExtGroup.pb (FreeAbelianFunctor.map (ChartCoverNerve.fibMap ι χ e)) x) = Ψi ι h' q x := fibreComparison_pullback ι χ e h h' q x
theorem Ψi_bij {v : Sp R ⟶ X} (hv : v ≫ f = spectrumMap₂ (algebraMap R₀ R)) {ξ : ptR ι R ⟶ pt ι f}
    (h : IsPointOf v ξ (RingHom.id R)) (q : ℕ) : Bijective (Ψi ι h q) := Ψ_bij ι hv h q
end
theorem almost_iso_cohomology_prod {J : Type} [Fintype J] [DecidableEq J] (hg : Good (UntiltModPowFunctor p 1)) (W : J → Type)
    [∀ j, CommRing (W j)] [∀ j, Algebra R₀ (W j)] (T : ∀ j, Fin d → W j) (hT : ∀ j, Chart R₀ (T j))
    (q : ℕ) (x : Fl p) (hx : nF x < 1) :
    (∀ z, (∀ j, AinfModPCohomology.ρ ι (Pi.evalAlgHom R₀ W j) q z = 0) → tm x • z = 0) ∧
    ∀ z' : ∀ j, AinfModPCohomology ι (W j) q, ∃ z, ∀ j, AinfModPCohomology.ρ ι (Pi.evalAlgHom R₀ W j) q z = tm x • z' j :=
  prod ι hg W T hT q x hx
theorem functorExtGroup_pullback_bijective_of_isIso {C : Type 1} [Category.{0} C] {S : Type} [CommRing S] {Q Q' : Fab C} (u : Q' ⟶ Q)
    [IsIso u] (F : C ⥤ ModuleCat.{0} S) (q : ℕ) : Bijective (FunctorExtGroup.pb (F := F) (q := q) u) :=
  bijective_iff_has_inverse.2 ⟨FunctorExtGroup.pb (inv u), fun x => by rw [FunctorExtGroup.pullback_pullback₂, IsIso.inv_hom_id, FunctorExtGroup.pullback_id₂],
    fun x => by rw [FunctorExtGroup.pullback_pullback₂, IsIso.hom_inv_id, FunctorExtGroup.pullback_id₂]⟩
theorem row_ex {C : Type 1} [Category.{0} C] {h₀ h : C ⥤ Type} (u : h₀ ⟶ h)
    (hu : ∀ c, Surjective (u.app c)) (k : ℕ → C ⥤ Type) (ρ : ∀ a, k a ⟶ cechNerveTuples u a) [∀ a, IsIso (ρ a)]
    (δ : ∀ a, Fin (a + 2) → (k (a + 1) ⟶ k a)) (e : ∀ a i, ρ (a + 1) ≫ (nv u hu).f a i = δ a i ≫ ρ a)
    (F : C ⥤ ModuleCat.{0} (Ainf p)) (q : ℕ) {Y : ℕ → Type 2} [∀ n, AddCommGroup (Y n)]
    [∀ n, Module (Ainf p) (Y n)] {g : ∀ n, Fin (n + 2) → (Y n →ₗ[Ainf p] Y (n + 1))} (hg)
    (w : ∀ a, FunctorExtGroup (FreeAbelianFunctor.obj (k a)) F q →ₗ[Ainf p] Y a)
    (hw : ∀ a i x, w (a + 1) (FunctorExtGroup.pb (FreeAbelianFunctor.map (δ a i)) x) = g a i (w a x)) (ai : ∀ a, IsAlmostIso p (w a)) :
    ∃ φ : Cx.Hom (RingHom.id _) (((nerve u hu).resolutionCouple F).row q) (Cx.alt Y g hg), ∀ a, IsAlmostIso p (φ.H a) := by
  refine ⟨(nv u hu).rowTo Φ₀ F hg q (fun a => w a ∘ₗ FunctorExtGroup.pb (FreeAbelianFunctor.map (ρ a))) fun a i x => ?_, fun a =>
    IsAlmostIso.of_pow 2 fun x hx => Cx.Hom.H_iso _ (fun a => ?_) a⟩
  · have k : FreeAbelianFunctor.map (ρ (a + 1)) ≫ FreeAbelianFunctor.map ((nv u hu).f a i) = FreeAbelianFunctor.map (δ a i) ≫ FreeAbelianFunctor.map (ρ a) :=
      (FreeAbelianFunctor.map_comp _ _).symm.trans ((congrArg FreeAbelianFunctor.map (e a i)).trans (FreeAbelianFunctor.map_comp _ _))
    have k' : ∀ x : FunctorExtGroup (FreeAbelianFunctor.obj (cechNerveTuples u a)) F q,
        FunctorExtGroup.pb (FreeAbelianFunctor.map (ρ (a + 1))) (FunctorExtGroup.pb (FreeAbelianFunctor.map ((nv u hu).f a i)) x) =
          FunctorExtGroup.pb (FreeAbelianFunctor.map (δ a i)) (FunctorExtGroup.pb (FreeAbelianFunctor.map (ρ a)) x) := fun x => by
      rw [FunctorExtGroup.pullback_pullback₂ (FreeAbelianFunctor.map (ρ a)), ← k]; exact FunctorExtGroup.pullback_pullback₂ _ _ x
    exact (congrArg (w (a + 1)) (k' x)).trans (hw a i (FunctorExtGroup.pb (FreeAbelianFunctor.map (ρ a)) x))
  · have := (IsoUp.of_bij (functorExtGroup_pullback_bijective_of_isIso (FreeAbelianFunctor.map (ρ a)) F q) 1).comp (ai a x hx)
    rwa [one_mul] at this
theorem isAlmostFinitelyGenerated_of_rows (K : Couple.{2} (Ainf p)) (i : ℕ) (h1 : ∀ b a, Kill (p : Ainf p) (K.A b a))
    (h2 : ∀ b a, Kill (tm (pb p)) (K.A b a)) (h : ∀ b a, IsAlmostFinitelyGenerated p (Ainf p) ((K.row b).H a)) :
    IsAlmostFinitelyGenerated p (Ainf p) (K.E i 0) :=
  PhiModuleAlgebra.serre.quot _ _ (Submodule.subtype ⊤) (fun _ _ _ => ⟨⟨_, trivial⟩, rfl⟩) (K.ss (her p) i
    (fun b a _ => her_of_isAlmostFinitelyGenerated (kill_H (K.row b) (h1 b a)) (kill_H (K.row b) (h2 b a)) (h b a)) ⊤)
theorem almostFG_of_ordered_cech {G : Finset (Fin (r + 1)) ⥤ ModuleCat.{2} (Ainf p)} (h1 : ∀ J, Kill (p : Ainf p) (G.obj J))
    (h2 : ∀ J, Kill (tm (pb p)) (G.obj J)) {K : Cx.{2} (Ainf p)} (φ : Cx.Hom (RingHom.id _) K (unorderedCech G))
    (a : ℕ) (hφ : IsAlmostIso p (φ.H a)) (h : IsAlmostFinitelyGenerated p (Ainf p) ((orderedCech G).H a)) : IsAlmostFinitelyGenerated p (Ainf p) (K.H a) := by
  have k1 : Kill (p : Ainf p) ((orderedCech G).H a) := kill_H _ fun z => funext fun s => h1 _ (z s)
  have k2 : Kill (tm (pb p)) ((orderedCech G).H a) := kill_H _ fun z => funext fun s => h2 _ (z s)
  exact (PhiModuleAlgebra.almostFG_iff_of_almostIso (hφ.comp fun x _ => IsoUp.of_bij (cechUnorderedEqOrdered_holds _ _ G a) _) k1
    ⟨1, fun y => by rw [pow_one]; exact k2 y⟩).2 h
end
end PerfectRingCohomology.LP
end
section

open CategoryTheory Function PadicHodge AlgebraicGeometry UnitarySimilitudeShimura Ideal

namespace PerfectRingCohomology.LP
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ}
open K ChartCoverNerve
variable {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ} {P : FiniteMapToProjectiveSpace f r} (ha : Aff P)
def ξI {a : ℕ} (I : Fin (a + 1) → Fin (r + 1)) : ptR ι (P.W (im I)) ⟶ pt ι f :=
  ξv (R := P.W (im I)) ι (from_f ha _ (im_ne I))
theorem isI (a : ℕ) (I : Fin (a + 1) → Fin (r + 1)) :
    IsPointOf (v ha a) (ξI ι ha I) (Pi.evalRingHom (fun I => P.W (im I)) I) := fun c y => by
  rw [ChartNerveMaps.specMap_comp₉, Category.assoc, v_eval]; rfl
theorem isA (a : ℕ) : IsPointOf (v ha a) (ξv ι (v_f ha a)) (RingHom.id _) := fun _ _ => rfl
def uu (q a : ℕ) : FunctorExtGroup (FreeAbelianFunctor.obj (fib ι f (v ha a))) (onE (pt ι f) (TiltModTFunctor p)) q →ₗ[Ainf p]
    cechCochains (GG ι P q) (fun _ _ => True) a := LinearMap.pi fun s => Ψi ι (isI ι ha a s.1) q
theorem aux_family_apply_eq_point_comparison (q a x s) : uu ι ha q a x s = Ψi ι (isI ι ha a s.1) q x := rfl
theorem uu_aIso_of_good (hg : Good (UntiltModPowFunctor p 1)) (h : HasNerveCharts (P := P) d) (q a : ℕ) : IsAlmostIso p (uu ι ha q a) := by
  intro x hx
  choose T hT using h a
  obtain ⟨k1, k2⟩ := almost_iso_cohomology_prod ι hg (fun I => P.W (im I)) T hT q x hx
  have b := Ψi_bij ι (v_f ha a) (isA ι ha a) q
  have e : ∀ I z, AinfModPCohomology.ρ ι (Pi.evalAlgHom R₀ (fun I => P.W (im I)) I) q (Ψi ι (isA ι ha a) q z) =
      Ψi ι (isI ι ha a I) q z := fun I z => ρ_Ψi ι _ _ (isI ι ha a I) rfl q z
  refine ⟨fun z hz => b.1 ?_, fun z' => ?_⟩
  · rw [map_smul, map_zero]
    exact k1 _ fun I => (e I z).trans ((aux_family_apply_eq_point_comparison ι ha q a z ⟨I, trivial⟩).symm.trans (congrFun hz _))
  · obtain ⟨z, hz⟩ := k2 fun I => z' ⟨I, trivial⟩
    obtain ⟨z, rfl⟩ := b.2 z
    exact ⟨z, funext fun s => (aux_family_apply_eq_point_comparison ι ha q a z s).trans ((e s.1 z).symm.trans (hz s.1))⟩
theorem uu_pb_face_eq_cechF (q a : ℕ) (i : Fin (a + 2)) (x) :
    uu ι ha q (a + 1) (FunctorExtGroup.pb (FreeAbelianFunctor.map (fibMap ι (face P a i) (hv ha a i))) x) =
      cechFace (GG ι P q) (fun _ _ => True) (fun _ _ _ _ => trivial) a i (uu ι ha q a x) := funext fun s => by
  have k : IsPointOf (v ha a) (ξI ι ha s.1) ((Pi.evalRingHom (fun I => P.W (im I)) s.1).comp (face P a i)) :=
    fun c y => by
      rw [← RingHom.comp_assoc, ChartNerveMaps.specMap_comp₉, Category.assoc, hv]; exact isI ι ha (a + 1) s.1 c y
  rw [aux_family_apply_eq_point_comparison, cechFace_apply, aux_family_apply_eq_point_comparison, point_comparison_pullback ι _ (hv ha a i) (isI ι ha (a + 1) s.1) k q x]
  exact (ρ_Ψi ι (isI ι ha a (s.1 ∘ i.succAbove)) (P.ρ (img_face s.1 i)) k rfl q x).symm
theorem res_face (a : ℕ) (i : Fin (a + 2)) :
    res ha ι (a + 1) ≫ (nv (u0 ha ι) (surj ha ι (cov ι ha))).f a i =
      fibMap ι (face P a i) (hv ha a i) ≫ res ha ι a := by
  ext c y
  exact Subtype.ext (funext fun k => Subtype.ext (congrArg (RingHom.comp y.1) (face_comp_proj a i k).symm))
theorem row_isAlmostFinitelyGenerated (hg : Good (UntiltModPowFunctor p 1)) (h : HasNerveCharts (P := P) d) (q a : ℕ)
    (hA : IsAlmostFinitelyGenerated p (Ainf p) ((orderedCech (GG ι P q)).H a)) :
    IsAlmostFinitelyGenerated p (Ainf p) ((((nerveY ha ι (cov ι ha)).resolutionCouple (onE (pt ι f) (TiltModTFunctor p))).row q).H a) := by
  obtain ⟨φ, hφ⟩ := row_ex (u0 ha ι) (surj ha ι (cov ι ha)) (fun a => fib ι f (v ha a)) (res ha ι)
    (fun a i => fibMap ι (face P a i) (hv ha a i)) (res_face ι ha) (onE (pt ι f) (TiltModTFunctor p)) q
    (cechFace_cechFace (GG ι P q) (fun _ _ => True) fun _ _ _ _ => trivial) (uu ι ha q) (uu_pb_face_eq_cechF ι ha q)
    (uu_aIso_of_good ι ha hg h q)
  exact almostFG_of_ordered_cech (G := GG ι P q) (fun J => AinfModPCohomology.kp ι q) (fun J => AinfModPCohomology.kt ι q) φ a (hφ a) hA
include ha in
theorem all_almostFG (hg : Good (UntiltModPowFunctor p 1)) (h : HasNerveCharts (P := P) d)
    (hA : ∀ q a, IsAlmostFinitelyGenerated p (Ainf p) ((orderedCech (GG ι P q)).H a)) (i : ℕ) :
    IsAlmostFinitelyGenerated p (Ainf p) (FunctorExtGroup (ZZ (TestObjectOverScheme ι f)) (onE (pt ι f) (TiltModTFunctor p)) i) :=
  isAlmostFinitelyGenerated_of_rows ((nerveY ha ι (cov ι ha)).resolutionCouple (onE (pt ι f) (TiltModTFunctor p))) i
    (fun b _ => functorExtGroup_wittQuotient_annihilated (CategoryOfElements.π _ ⋙ PerfectTestObject.pf p) _ b (subset_span (by simp)))
    (fun b _ => functorExtGroup_wittQuotient_annihilated (CategoryOfElements.π _ ⋙ PerfectTestObject.pf p) _ b (subset_span (by simp)))
    fun b a => row_isAlmostFinitelyGenerated ι ha hg h b a (hA b a)
variable (p) in
theorem pc1 (hg : Good (UntiltModPowFunctor p 1)) (hO : T.IntegerRingApproximation p) (hA : T.AlmostFin.{2} p) (hK : LocalCohomologyAlmostBaseChange p) : T.CohomologyAlmostFiniteness p := by
  intro R₀ _ ι X f d hb hs i
  obtain ⟨r, P, hP⟩ := T.existsChartedCover_holds f d hs
  have h := nerveCharted_holds T.chartRingFunctoriality_holds f r d P hP
  exact all_almostFG ι (aff_of T.chartRingFunctoriality_holds P) hg h
    (fun b a => hA hO ι P (CohomologyQuasiCoherentSystem ι P hg h b) (QQ_loc_of_good ι P hg h hK hb b) a) i
end
end PerfectRingCohomology.LP
end
section

open Function
open scoped TensorProduct

namespace PerfectRingCohomology.KoszulBaseChange
noncomputable section
variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A'] {d : ℕ}
section
variable {N : Type} [AddCommGroup N] [Module A N]
variable (A d N) in
def koszulTermEquivSubsets (n : ℕ) : KX A d N n ≃ₗ[A] ({S : Finset (Fin d) // S.card = n} → N) where
  toFun φ S := φ.1 S.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := ⟨fun S => if h : S.card = n then ψ ⟨S, h⟩ else 0, fun _ h => dif_neg h⟩
  left_inv φ := Subtype.ext (funext fun S => by
    by_cases h : S.card = n
    · exact dif_pos h
    · exact (dif_neg h).trans (φ.2 S h).symm)
  right_inv ψ := funext fun S => dif_pos S.2
def oneTmulSemilinear : N →ₛₗ[algebraMap A A'] A' ⊗[A] N where
  toFun x := 1 ⊗ₜ x
  map_add' := TensorProduct.tmul_add _
  map_smul' a x := by rw [TensorProduct.tmul_smul, algebraMap_smul]
theorem tens_kos [Module.Flat A A'] (D : Fin d → Module.End A N) (h : ∀ i j, Commute (D i) (D j))
    (h' : ∀ i j, Commute ((D i).baseChange A') ((D j).baseChange A')) (q : ℕ) :
    Bijective (semilinearExtend ((kosMap h h' oneTmulSemilinear fun _ _ => rfl).H q)) := by
  let φ := kosMap h h' (oneTmulSemilinear (A' := A')) fun _ _ => rfl
  let ψ : Cx.Hom (RingHom.id A') ((kos D h).tensor A' A') (kos (fun j => (D j).baseChange A') h') :=
    ⟨fun n => semilinearExtend (φ.f n), fun n => semilinearExtend_comm (φ.comm n)⟩
  have hψ : ∀ n, Bijective (ψ.f n) := fun n => by
    let e := ((koszulTermEquivSubsets A d N n).baseChange A A' _ _).trans ((TensorProduct.piRight A A' A' _).trans
      (koszulTermEquivSubsets A' d (A' ⊗[A] N) n).symm)
    let f : A' ⊗[A] KX A d N n →ₗ[A'] KX A' d (A' ⊗[A] N) n := ψ.f n
    have : ∀ x, f x = e x := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | add x y a b => rw [map_add, map_add, a, b]
      | tmul a x =>
        refine (koszulTermEquivSubsets A' d (A' ⊗[A] N) n).injective
          (Eq.trans ?_ ((koszulTermEquivSubsets A' d (A' ⊗[A] N) n).apply_symm_apply _).symm)
        funext S
        change a • ((1 : A') ⊗ₜ[A] x.1 S.1) = a ⊗ₜ[A] x.1 S.1
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change Bijective f
    rw [funext this]; exact e.bijective
  obtain ⟨e, he⟩ := cohomologyFlatBaseChange_holds A (kos D h) A' A' q
  have : ∀ x, semilinearExtend (φ.H q) x = ψ.H q (e x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul a x =>
      obtain ⟨z, rfl⟩ := (kos D h).cl_surj q x
      rw [he a z (by
        change a ⊗ₜ[A] (kos D h).d q z.1 = 0
        rw [show (kos D h).d q z.1 = 0 from z.2, TensorProduct.tmul_zero]), semilinearExtend_tmul, Cx.Hom.H_cl,
        Cx.Hom.H_cl, ← map_smul]
      rfl
  rw [funext this]
  exact (ψ.H_bij hψ q).comp e.bijective
theorem fin_kos [IsNoetherianRing A] [Module.Finite A N] (D : Fin d → Module.End A N) (h) (q : ℕ) :
    Module.Finite A ((kos D h).H q) := by
  have : Module.Finite A ((kos D h).X q) := inferInstanceAs (Module.Finite A (KX A d N q))
  infer_instance
end
section
variable {N M : Type} [AddCommGroup N] [Module A' N] [AddCommGroup M] [Module A' M]
theorem retr {D : Fin d → Module.End A' N} {D' : Fin d → Module.End A' M} (h h') (i : N →ₗ[A'] M)
    (π : M →ₗ[A'] N) (hi : ∀ j x, i (D j x) = D' j (i x)) (hπ : ∀ j x, π (D' j x) = D j (π x))
    (e : ∀ x, π (i x) = x) (g : A') (u : Fin d → Module.End A' M) (hu : ∀ i j, Commute (u i) (D' j))
    (hg : ∀ x, g • (x - i (π x)) = ∑ j, D' j (u j x)) (q : ℕ) : IsoUp g ((kosMap h h' i hi).H q) := by
  refine ⟨fun y hy => ?_, fun z => ⟨g • (kosMap h' h π hπ).H q z, ?_⟩⟩
  · obtain ⟨y, rfl⟩ := (kos D h).cl_surj q y
    have := congrArg ((kosMap h' h π hπ).H q) hy
    rw [map_zero, Cx.Hom.H_cl, Cx.Hom.H_cl] at this
    have k : (kosMap h' h π hπ).z q ((kosMap h h' i hi).z q y) = y :=
      Subtype.ext (Subtype.ext (funext fun S => e (y.1.1 S)))
    rw [← k, this, smul_zero]
  · have := kosKill A' d M D' u h' hu _ rfl (fun j x => by
      simp only [LinearMap.sum_apply, Module.End.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => (congrArg (D' k) (LinearMap.congr_fun (hu k j).eq x)).trans
        (LinearMap.congr_fun (h' k j).eq _)) q z
    obtain ⟨z, rfl⟩ := (kos D' h').cl_surj q z
    rw [Cx.Hom.H_cl] at this
    rw [map_smul, Cx.Hom.H_cl, Cx.Hom.H_cl, eq_comm, ← sub_eq_zero, ← smul_sub, ← map_sub, ← map_smul,
      ← this]
    exact congrArg _ (Subtype.ext (Subtype.ext (funext fun S =>
      (hg (z.1.1 S)).trans (LinearMap.sum_apply Finset.univ (fun j => D' j * u j) _).symm)))
end
theorem isoUp_extendScalars_comp {F N M : Type*} [AddCommGroup F] [Module A F] [AddCommGroup N] [Module A' N]
    [AddCommGroup M] [Module A' M] {v : F →ₛₗ[algebraMap A A'] N} {f : N →ₗ[A'] M} {a b c : A'}
    (h : IsoUp a (semilinearExtend v)) (h' : IsoUp b f) (e : a * b = c) : IsoUp c (semilinearExtend (f.comp v)) := by
  have : semilinearExtend (f.comp v) = f ∘ₗ semilinearExtend v := LinearMap.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul s x => simp only [semilinearExtend_tmul, LinearMap.comp_apply, map_smul]
  rw [this, ← e]; exact h.comp h'
theorem diag [Module.Flat A A'] [IsNoetherianRing A] {M I I₀ : Type} [AddCommGroup M] [Module A' M]
    [Fintype I₀] (w : A) (m : I → M) (hw : ∀ a, algebraMap A A' w • m a = 0)
    (ext : ∀ (N : Type) [AddCommGroup N] [Module A' N] (f g : M →ₗ[A'] N), (∀ a, f (m a) = g (m a)) → f = g)
    (univ : ∀ (N : Type) [AddCommGroup N] [Module A' N] (n : I → N), (∀ a, algebraMap A A' w • n a = 0) →
      ∃ f : M →ₗ[A'] N, ∀ a, f (m a) = n a)
    (D : Fin d → Module.End A' M) (h : ∀ i j, Commute (D i) (D j)) (l : Fin d → I → A')
    (hD : ∀ j a, D j (m a) = l j a • m a) (e : I₀ → I) (he : Injective e) (l₀ : Fin d → I₀ → A)
    (hl : ∀ j a, algebraMap A A' (l₀ j a) = l j (e a)) (g : A')
    (hg : ∀ a, a ∉ Set.range e → ∃ j, l j a ∣ g) (q : ℕ) :
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Module A F), Module.Finite A F ∧
      ∃ v : F →ₛₗ[algebraMap A A'] (kos D h).H q, IsoUp g (semilinearExtend v) := by
  classical
  let N := I₀ → A ⧸ Ideal.span {w}
  let D₀ : Fin d → Module.End A N := fun j => LinearMap.pi fun a => l₀ j a • LinearMap.proj a
  have h₀ : ∀ i j, Commute (D₀ i) (D₀ j) := fun i j => LinearMap.ext fun x => funext fun a =>
    smul_comm (l₀ i a) (l₀ j a) (x a)
  have h₁ : ∀ i j, Commute ((D₀ i).baseChange A') ((D₀ j).baseChange A') := fun i j => by
    rw [commute_iff_eq, ← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul, (h₀ i j).eq]
  let b : I₀ → A' ⊗[A] N := fun a => 1 ⊗ₜ Pi.single a 1
  have bw : ∀ a, algebraMap A A' w • b a = 0 := fun a => by
    rw [algebraMap_smul, ← TensorProduct.tmul_smul, ← Pi.single_smul', Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self w),
      zero_mul, Pi.single_zero, TensorProduct.tmul_zero]
  have bD : ∀ j a, (D₀ j).baseChange A' (b a) = l j (e a) • b a := fun j a => by
    rw [← hl, algebraMap_smul, ← TensorProduct.tmul_smul, LinearMap.baseChange_tmul]
    congr 1; funext c
    by_cases k : c = a
    · subst k; rfl
    · change l₀ j c • Pi.single (M := fun _ => A ⧸ Ideal.span {w}) a 1 c = l₀ j a • Pi.single (M := fun _ => A ⧸ Ideal.span {w}) a 1 c
      rw [Pi.single_eq_of_ne k, smul_zero, smul_zero]
  let _ : Module A M := Module.compHom M (algebraMap A A')
  have : IsScalarTower A A' M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have bext : ∀ (P : Type) [AddCommGroup P] [Module A' P] (f f' : A' ⊗[A] N →ₗ[A'] P),
      (∀ a, f (b a) = f' (b a)) → f = f' := fun P _ _ f f' k => LinearMap.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul s x =>
      have : s ⊗ₜ[A] x = ∑ a, (s * algebraMap A A' (x a).out) • b a := by
        conv_lhs => rw [← Finset.univ_sum_single x, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_smul, algebraMap_smul, ← TensorProduct.tmul_smul, ← Pi.single_smul', Algebra.smul_def,
          Ideal.Quotient.algebraMap_eq, mul_one, Ideal.Quotient.mk_out, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one]
      simp only [this, map_sum, map_smul, k]
  let i₀ : N →ₗ[A] M := LinearMap.lsum A _ A fun a => (Ideal.span {w}).liftQ
    (LinearMap.toSpanSingleton A M (m (e a))) (by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hw _)
  let i : A' ⊗[A] N →ₗ[A'] M := LinearMap.liftBaseChange A' i₀
  have ib : ∀ a, i (b a) = m (e a) := fun a => by
    change (1 : A') • i₀ (Pi.single a 1) = _
    rw [one_smul, LinearMap.lsum_piSingle]; exact one_smul A _
  obtain ⟨π, hπ⟩ := univ _ (Function.extend e b 0) fun a => by
    by_cases k : ∃ c, e c = a
    · obtain ⟨c, rfl⟩ := k; rw [he.extend_apply, bw]
    · rw [Function.extend_apply' _ _ _ k]; exact smul_zero _
  have : ∀ a, ∃ c : Fin d → A', g • (m a - i (π (m a))) = ∑ j, l j a • c j • m a := fun a => by
    by_cases k : ∃ c, e c = a
    · obtain ⟨c, rfl⟩ := k
      exact ⟨0, by simp [hπ, he.extend_apply, ib]⟩
    · obtain ⟨j, c, hc⟩ := hg a k
      refine ⟨Pi.single j c, ?_⟩
      rw [hπ, Function.extend_apply' _ _ _ k, Finset.sum_eq_single j (fun _ _ k => by simp [k]) (by simp)]
      simp [hc, mul_smul]
  choose c hc using this
  choose u hu using fun j => univ M (fun a => c a j • m a) fun a => by rw [smul_comm, hw, smul_zero]
  have H := retr h₁ h i π
    (fun j => LinearMap.congr_fun (bext _ (i ∘ₗ (D₀ j).baseChange A') (D j ∘ₗ i) fun a => by
      simp only [LinearMap.comp_apply, bD, map_smul, ib, hD]))
    (fun j => LinearMap.congr_fun (ext _ (π ∘ₗ D j) ((D₀ j).baseChange A' ∘ₗ π) fun a => by
      simp only [LinearMap.comp_apply, hD, map_smul, hπ]
      by_cases k : ∃ c, e c = a
      · obtain ⟨c, rfl⟩ := k; rw [he.extend_apply, bD]
      · rw [Function.extend_apply' _ _ _ k]; simp))
    (LinearMap.congr_fun (bext _ (π ∘ₗ i) LinearMap.id fun a => by
      simp only [LinearMap.comp_apply, ib, hπ, he.extend_apply, LinearMap.id_apply])) g u
    (fun i j => ext _ _ _ fun a => by
      simp only [Module.End.mul_apply, hD, hu, map_smul]; exact smul_comm _ _ _)
    (fun x => (LinearMap.congr_fun (ext _ (g • (LinearMap.id - i ∘ₗ π)) (∑ j, D j ∘ₗ u j) fun a => by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, hu, map_smul, hD]
      exact (hc a).trans (Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)) x).trans
      (LinearMap.sum_apply _ _ _)) q
  exact ⟨_, _, _, fin_kos D₀ h₀ q, _, isoUp_extendScalars_comp (IsoUp.of_bij (tens_kos D₀ h₀ h₁ q) 1) H (one_mul g)⟩
end
end PerfectRingCohomology.KoszulBaseChange
end
section

open Function
open scoped TensorProduct

namespace PerfectRingCohomology.KoszulBaseChange
noncomputable section
variable (R₀ S O R : Type) [CommRing R₀] [CommRing S] [CommRing O] [CommRing R] [Algebra R₀ S]
  [Algebra R₀ O] [Algebra S O] [IsScalarTower R₀ S O] [Algebra R₀ R]
def σT : R ⊗[R₀] S →ₐ[R₀] O ⊗[R₀] R := Algebra.TensorProduct.lift Algebra.TensorProduct.includeRight
  (Algebra.TensorProduct.includeLeft.comp (IsScalarTower.toAlgHom R₀ S O)) fun _ _ => Commute.all _ _
theorem σT_r (r : R) : σT R₀ S O R (r ⊗ₜ 1) = 1 ⊗ₜ r := by simp [σT]
theorem σT_s (s : S) : σT R₀ S O R (1 ⊗ₜ s) = algebraMap S O s ⊗ₜ 1 := by
  simp [σT, ← Algebra.TensorProduct.one_def]
theorem noeth [IsNoetherianRing S] [Algebra.FiniteType R₀ R] : IsNoetherianRing (R ⊗[R₀] S) :=
  have : IsNoetherianRing (S ⊗[R₀] R) := Algebra.FiniteType.isNoetherianRing S _
  isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm R₀ S R).toRingEquiv
theorem push [Module.Flat S O] : letI := (σT R₀ S O R).toRingHom.toAlgebra
    Module.Flat (R ⊗[R₀] S) (O ⊗[R₀] R) ∧ ∀ (F : Type) [AddCommGroup F] [Module (R ⊗[R₀] S) F],
      letI : Module S F := Module.compHom F
        (Algebra.TensorProduct.includeRight : S →ₐ[R₀] R ⊗[R₀] S).toRingHom
      ∃ e : (O ⊗[R₀] R) ⊗[R ⊗[R₀] S] F ≃+ F ⊗[S] O,
        ∀ (o : O) (y : F), e ((o ⊗ₜ[R₀] (1 : R)) ⊗ₜ y) = y ⊗ₜ o := by
  let _ := (σT R₀ S O R).toRingHom.toAlgebra
  let _ : Algebra S (R ⊗[R₀] S) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra R (O ⊗[R₀] R) := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower S (R ⊗[R₀] S) (O ⊗[R₀] R) :=
    IsScalarTower.of_algebraMap_eq fun s => (σT_s R₀ S O R s).symm
  have : IsScalarTower R (R ⊗[R₀] S) (O ⊗[R₀] R) :=
    IsScalarTower.of_algebraMap_eq fun r => (σT_r R₀ S O R r).symm
  have : IsScalarTower R₀ (R ⊗[R₀] S) (O ⊗[R₀] R) :=
    IsScalarTower.of_algebraMap_eq fun r => ((σT R₀ S O R).commutes r).symm
  have : Algebra.IsPushout S O (R ⊗[R₀] S) (O ⊗[R₀] R) :=
    (Algebra.IsPushout.comp_iff R₀ S R (R ⊗[R₀] S)).1 inferInstance
  refine ⟨Module.Flat.isBaseChange (R := S) (M := O) _ _ this.symm.out, fun F _ _ => ?_⟩
  let _ : Module S F := Module.compHom F
    (Algebra.TensorProduct.includeRight : S →ₐ[R₀] R ⊗[R₀] S).toRingHom
  have : IsScalarTower S (R ⊗[R₀] S) F := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let e := Algebra.IsPushout.cancelBaseChange S O (R ⊗[R₀] S) (O ⊗[R₀] R) F
  refine ⟨e.toAddEquiv.trans (TensorProduct.comm S O F).toAddEquiv, fun o y => ?_⟩
  have : e ((o ⊗ₜ[R₀] (1 : R)) ⊗ₜ y) = o ⊗ₜ y :=
    e.symm_apply_eq.1 (Algebra.IsPushout.cancelBaseChange_symm_tmul S O _ _ F o y) |>.symm
  exact congrArg (TensorProduct.comm S O F) this
theorem flat_baseChange_comparison [Module.Flat S O] {F : Type} [AddCommGroup F] [Module (R ⊗[R₀] S) F] {H : Type*}
    [AddCommGroup H] [Module (O ⊗[R₀] R) H] (x : O) : letI := (σT R₀ S O R).toRingHom.toAlgebra
    ∀ v : F →ₛₗ[algebraMap (R ⊗[R₀] S) (O ⊗[R₀] R)] H, IsoUp (x ⊗ₜ[R₀] (1 : R)) (semilinearExtend v) →
    (∀ z : H, ∃ (n : ℕ) (y : Fin n → F) (b : Fin n → O),
      (x ⊗ₜ[R₀] (1 : R)) • z = ∑ i, (b i ⊗ₜ[R₀] (1 : R)) • v (y i)) ∧
    ∀ (n : ℕ) (y : Fin n → F) (b : Fin n → O), ∑ i, (b i ⊗ₜ[R₀] (1 : R)) • v (y i) = 0 →
      letI : Module S F := Module.compHom F
        (Algebra.TensorProduct.includeRight : S →ₐ[R₀] R ⊗[R₀] S).toRingHom
      ∑ i, y i ⊗ₜ[S] (x * b i) = (0 : F ⊗[S] O) := by
  let _ := (σT R₀ S O R).toRingHom.toAlgebra
  let _ : Module S F := Module.compHom F
    (Algebra.TensorProduct.includeRight : S →ₐ[R₀] R ⊗[R₀] S).toRingHom
  obtain ⟨e, he⟩ := (push R₀ S O R).2 F
  intro v hv
  refine ⟨fun z => ?_, fun n y b h => ?_⟩
  · obtain ⟨w, hw⟩ := hv.2 z
    obtain ⟨n, y, b, k⟩ := TensorProduct.exists_sum_tmul_eq (e w)
    refine ⟨n, y, b, ?_⟩
    rw [← hw, e.injective (k.trans ((Finset.sum_congr rfl fun i _ => (he _ _).symm).trans
      (map_sum e _ _).symm)), map_sum]
    rfl
  · have := congrArg e (hv.1 (∑ i, (b i ⊗ₜ[R₀] (1 : R)) ⊗ₜ y i) (by rw [map_sum]; exact h))
    rw [map_zero, Finset.smul_sum, map_sum] at this
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, he]
end
end PerfectRingCohomology.KoszulBaseChange
end
section

open Function PadicHodge Ideal
open scoped TensorProduct

namespace PerfectRingCohomology.KoszulBaseChange
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
theorem ex_m (y : Fl p) (h : nF y < 1) : ∃ m, zeta p (m + 1) - 1 ∣ y.untilt := by
  have p0 : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast hp.out.ne_zero)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one p0 h
  obtain ⟨a, ha⟩ := (fl1 (p := p)).surj (zeta p (m + 1 + 1) - 1)
  refine ⟨m + 1, ha ▸ map_dvd PreTilt.untilt (((fl1 (p := p)).dvd a y).2 ?_)⟩
  have e2 : rtF (1 + (m + 1)) (ε₀ p) ^ p ^ (m + 1) = ep p := by
    rw [tiltRoot_add_pow]
    exact (congrArg (rtF 1) (by rw [pow_one]; rfl)).trans ((Pf.O p).iterateRoot_of_pow 1 (ep p))
  have e3 : nF (rtF (1 + (m + 1)) (ε₀ p) - 1) ^ (p ^ (m + 1) * (p - 1)) = ‖(p : ℂ_[p])‖ := by
    rw [pow_mul, ← CrystallinePoincareLemma.nF_pow, sub_pow_char_pow, e2, one_pow]
    exact (fl1 (p := p)).epsilonValuation _ (fl1 (p := p)).ep.1 (fl1 (p := p)).ep.2
  have e4 : nF (rtF (1 + (m + 1)) (ε₀ p) - 1) ≤ max ‖(p : ℂ_[p])‖ (nF a) := by
    have := CrystallinePoincareLemma.CrystallineGluing.tiltNorm_sub_le_max (rtF (1 + (m + 1)) (ε₀ p)) 1
    rwa [nF, nF, ha, add_comm (m + 1) 1, zeta, map_one] at *
  have n0 : ∀ x : Fl p, 0 ≤ nF x := fun x => norm_nonneg _
  have hN : m + 1 < p ^ (m + 1) * (p - 1) := (Nat.lt_pow_self hp.out.one_lt).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.out.one_lt))
  by_contra k
  rw [not_le] at k
  rcases le_max_iff.1 e4 with k' | k'
  · have := pow_le_pow_left₀ (n0 _) k' (p ^ (m + 1) * (p - 1))
    rw [e3] at this
    exact absurd (pow_lt_self_of_lt_one₀ p0 CrystallinePoincareLemma.p_lt (by omega)) (not_lt.2 this)
  · have := pow_le_pow_left₀ (n0 _) (k'.trans k.le) (p ^ (m + 1) * (p - 1))
    rw [e3] at this
    exact absurd ((pow_le_pow_of_le_one (n0 y) h.le (by omega)).trans_lt hm) (not_lt.2 this)
variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p}
theorem ex_L (hb : Base ι) (m : ℕ) : ∃ L : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] L ∧
    (∀ a, ι a ∈ AlmostQuasiCoherent.IntegerSubring p L) ∧ zeta p m ∈ AlmostQuasiCoherent.IntegerSubring p L := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) (p ^ m)
  obtain ⟨i, -, hi⟩ := (hz.map_of_injective (algebraMap (Qp p) ℂ_[p]).injective).eq_pow_of_pow_eq_one
    (ξ := (zeta p m : ℂ_[p])) (by exact_mod_cast congrArg Subtype.val (zeta_pow (p := p) m))
  let k := IntermediateField.fixedField (Fix ι)
  have e : k.fixingSubgroup = Fix ι :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨Fix ι, (Fix ι).isClosed_of_isOpen hb.op⟩
  have : FiniteDimensional ℚ_[p] k := (InfiniteGalois.isOpen_iff_finite k).1 (by rw [e]; exact hb.op)
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z)
  refine ⟨k ⊔ IntermediateField.adjoin ℚ_[p] {z}, inferInstance, fun a => ?_, z ^ i,
    pow_mem ((le_sup_right : _ ≤ k ⊔ _) (IntermediateField.mem_adjoin_simple_self _ z)) _, ?_⟩
  · obtain ⟨b, h⟩ := hb.alg a
    refine ⟨b, (le_sup_left : k ≤ _) ((IntermediateField.mem_fixedField_iff _ _).2 fun g hg => ?_), h⟩
    apply (algebraMap (Qp p) ℂ_[p]).injective
    exact (σC_coe g b).symm.trans ((congrArg (σC g) h.symm).trans ((congrArg Subtype.val (hg a)).trans h))
  · rw [← hi, ← map_pow]; rfl
variable {R : Type} [CommRing R] [Algebra R₀ R] {d : ℕ} (T : Fin d → R)
def mkS : ToricTowerRing ι T →ₗ[IntegralBaseChange ι R] ToricTowerModPow ι T 1 := (Ideal.Quotient.mkₐ (IntegralBaseChange ι R) _).toLinearMap
theorem towerModPMk_surjective : Surjective (mkS (ι := ι) T) := Ideal.Quotient.mk_surjective
theorem towerModPMk_lift {N : Type} [AddCommGroup N] [Module (IntegralBaseChange ι R) N] (g : ToricTowerRing ι T →ₗ[IntegralBaseChange ι R] N)
    (h : ∀ x, (p : IntegralBaseChange ι R) • g x = 0) : ∃ f : ToricTowerModPow ι T 1 →ₗ[IntegralBaseChange ι R] N, ∀ x, f (mkS T x) = g x :=
  ⟨(LinearMap.ker (mkS T)).liftQ g (fun x hx => by
      obtain ⟨y, rfl⟩ := mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
      rw [LinearMap.mem_ker, pow_one, ← h y, ← map_smul, Algebra.smul_def, map_natCast]) ∘ₗ
    ((mkS T).quotKerEquivOfSurjective (towerModPMk_surjective T)).symm.toLinearMap, fun x =>
    congrArg _ (((mkS T).quotKerEquivOfSurjective (towerModPMk_surjective T)).symm_apply_eq.2 rfl :
      _ = Submodule.Quotient.mk x)⟩
variable (p d) in
abbrev I0 (m : ℕ) : Type := {a : Fin d → FractionalExponent p // ∀ j, ∃ n : ℕ, ((a j).1 : ℚ) * p ^ m = n}
instance (m : ℕ) : Finite (I0 p d m) := by
  have p0 : (0 : ℚ) < p ^ m := pow_pos (by exact_mod_cast hp.out.pos) _
  refine Finite.of_injective (fun a j => (⟨(a.2 j).choose, ?_⟩ : Fin (p ^ m))) fun a b h => ?_
  · have := mul_lt_mul_of_pos_right (a.1 j).2 p0
    rw [(a.2 j).choose_spec, one_mul] at this
    exact_mod_cast this
  · refine Subtype.ext (funext fun j => Subtype.ext (Subtype.ext (mul_right_cancel₀ p0.ne' ?_)))
    rw [(a.2 j).choose_spec, (b.2 j).choose_spec]
    exact congrArg (fun n : Fin _ => ((n : ℕ) : ℚ)) (congrFun h j)
theorem kos_S (hT : Chart R₀ T) {A : Type} [CommRing A] [Algebra A (IntegralBaseChange ι R)] [Module.Flat A (IntegralBaseChange ι R)]
    [IsNoetherianRing A] (m : ℕ) (z : A) (hz : algebraMap A (IntegralBaseChange ι R) z = IntegralBaseChange.o ι R (zeta p m)) (q : ℕ) :
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Module A F), Module.Finite A F ∧
      ∃ v : F →ₛₗ[algebraMap A (IntegralBaseChange ι R)] (ToricTowerModPow.sm ι T 1).kos.H q,
        IsoUp (IntegralBaseChange.o ι R (zeta p (m + 1) - 1)) (semilinearExtend v) := by
  obtain ⟨b, hb⟩ := (L.ac ι T hT).2.1.bas
  have := Fintype.ofFinite (I0 p d m)
  have : ∀ (j : Fin d) (a : I0 p d m), ∃ l : A,
      algebraMap A (IntegralBaseChange ι R) l = IntegralBaseChange.o ι R (chi (Pi.single j 1) (FractionalExponent.m a.1) - 1) := fun j a => by
    choose n hn using a.2
    exact ⟨∏ i, (z ^ (PadicInt.toZModPow m (Pi.single (M := fun _ => ℤ_[p]) j 1 i)).val) ^ n i - 1, by
      rw [chi_dvd (FractionalExponent.m a.1) hn]; simp only [map_sub, map_one, map_prod, map_pow, hz]⟩
  choose l₀ hl using this
  refine diag (M := ToricTowerModPow ι T 1) (p : A) (fun a => mkS T (b a)) (fun a => ?_) (fun N _ _ f g h => ?_)
    (fun N _ _ n h => ?_) (ToricTowerModPow.sm ι T 1).D _ (fun j a => IntegralBaseChange.o ι R (chi (Pi.single j 1) (FractionalExponent.m a) - 1))
    (fun j a => ?_) Subtype.val Subtype.val_injective l₀ hl _ (fun a h => ?_) q
  · refine (Algebra.smul_def (A := ToricTowerModPow ι T 1) _ _).trans ?_
    rw [map_natCast, map_natCast, ← pow_one (p : ToricTowerModPow ι T 1), K.CubeChainAlternatingForms.p_Sq, zero_mul]
  · exact LinearMap.ext fun x => (towerModPMk_surjective T x).elim fun y e => e ▸
      LinearMap.congr_fun (b.ext (f₁ := f ∘ₗ mkS T) (f₂ := g ∘ₗ mkS T) h) y
  · rw [map_natCast] at h
    obtain ⟨f, hf⟩ := towerModPMk_lift T (b.constr (IntegralBaseChange ι R) n) (LinearMap.congr_fun
      (b.ext (f₁ := (p : IntegralBaseChange ι R) • b.constr (IntegralBaseChange ι R) n) (f₂ := 0) fun a => by simp [h]))
    exact ⟨f, fun a => (hf _).trans (b.constr_basis _ _ _)⟩
  · change mkS T (ToricTowerRing.act ι T (Pi.single j 1) (b a)) - mkS T (b a) = _
    rw [K.CubeChainAlternatingForms.act_b b hb, map_smul, map_sub, map_one]
    exact ((sub_smul _ _ (mkS T (b a))).trans (by rw [one_smul])).symm
  · obtain ⟨j, hj⟩ := not_forall.1 fun k => h ⟨⟨a, k⟩, rfl⟩
    exact ⟨j, map_dvd _ (L.den (FractionalExponent.m a) j m fun n e => hj ⟨n, e⟩)⟩
end
end PerfectRingCohomology.KoszulBaseChange

namespace PerfectRingCohomology.LP
open KoszulBaseChange
noncomputable section
theorem localCohomologyAlmostBaseChange_of {p : ℕ} [Fact p.Prime] (hO : T.IntegerRingApproximation p) (hK : T.KosCont.{0}) (hG : Good (UntiltModPowFunctor p 1)) : LocalCohomologyAlmostBaseChange p := by
  intro R₀ _ ι hb R _ _ d T hT q x hx
  obtain ⟨y, hy, hyx⟩ := exists_root (R := IntegralBaseChange ι R) 2 x hx
  obtain ⟨m, hm⟩ := ex_m y hy
  obtain ⟨L, hL, h1, h2⟩ := ex_L hb m
  refine ⟨L, hL, h1, ?_⟩
  let _ : Algebra R₀ (AlmostQuasiCoherent.IntegerSubring p L) := (ι.codRestrict _ h1).toAlgebra
  let _ : Algebra (AlmostQuasiCoherent.IntegerSubring p L) (Oι ι) := inferInstanceAs (Algebra (AlmostQuasiCoherent.IntegerSubring p L) (PadicComplexIntegers₃ p))
  have : IsScalarTower R₀ (AlmostQuasiCoherent.IntegerSubring p L) (Oι ι) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Flat (AlmostQuasiCoherent.IntegerSubring p L) (Oι ι) := hO.2.1 L hL
  have := hO.1 L hL
  have : Algebra.FiniteType R₀ R := by
    rw [← RingHom.finiteType_algebraMap, ← (MvPolynomial.aeval (R := R₀) T).comp_algebraMap]
    exact (RingHom.FiniteType.of_finitePresentation hT.2.finitePresentation).comp
      (RingHom.finiteType_algebraMap.2 inferInstance)
  have := noeth R₀ (AlmostQuasiCoherent.IntegerSubring p L) R
  let _ := (σT R₀ (AlmostQuasiCoherent.IntegerSubring p L) (Oι ι) R).toRingHom.toAlgebra
  have := (push R₀ (AlmostQuasiCoherent.IntegerSubring p L) (Oι ι) R).1
  obtain ⟨F, _, _, hF, v, hv⟩ := kos_S (ι := ι) T hT (A := R ⊗[R₀] AlmostQuasiCoherent.IntegerSubring p L) m (1 ⊗ₜ ⟨_, h2⟩)
    (σT_s R₀ _ (Oι ι) R _) q
  obtain ⟨κ, -, hκ⟩ := hK (IntegralBaseChange ι R) p d (ToricTowerModPow.sm ι T 1)
  let e := LinearEquiv.ofBijective _ (hκ (K.CubeChainAlternatingForms.exists_pow_smul_sm_eq_zero ι T 1) q)
  have hc := (PerfectRingCohomology.L.cmp' ι T hT (toricTowerModPowData ι T 1) ((PerfectRingCohomology.L.ac ι T hT).2.2 1 hG (PerfectRingCohomology.L.fntAll.an 1))).2.2.2 q y hy
  have H := isoUp_extendScalars_comp hv ((IsoUp.of_bij e.symm.bijective 1).comp hc) rfl
  have ht : ∀ x : Fl p, algebraMap (Ainf p) (IntegralBaseChange ι R) (tm x) = IntegralBaseChange.o ι R x.untilt := fun x =>
    congrArg (IntegralBaseChange.o ι R) (WittVector.fontaineTheta_teichmuller x)
  have H' := H.mono (b := IntegralBaseChange.o ι R x.untilt) (by
    rw [one_mul, ← ht x]
    refine (mul_dvd_mul_right (map_dvd _ hm) _).trans ?_
    rwa [← ht, ← sq])
  obtain ⟨u, hu⟩ : ∃ u : F →ₛₗ[algebraMap (R ⊗[R₀] AlmostQuasiCoherent.IntegerSubring p L) (IntegralBaseChange ι R)] K.AffineModPowCohomology ι R 1 q,
      IsoUp (IntegralBaseChange.o ι R x.untilt) (semilinearExtend u) := ⟨_, H'⟩
  obtain ⟨c1, c2⟩ := flat_baseChange_comparison R₀ (AlmostQuasiCoherent.IntegerSubring p L) (Oι ι) R x.untilt u hu
  refine ⟨F, _, _, hF, u.toAddMonoidHom, fun w z => ?_, fun s z => ?_, c1, c2⟩
  · exact (u.map_smulₛₗ _ z).trans (congrArg (· • u z) (σT_r R₀ _ (Oι ι) R w))
  · exact (u.map_smulₛₗ _ z).trans (congrArg (· • u z) (σT_s R₀ _ (Oι ι) R s))
end
end PerfectRingCohomology.LP
end
section

namespace PerfectRingCohomology.LP
variable {p : ℕ} [Fact p.Prime]
theorem good_untiltModPowFunctor (n : ℕ) : Good (UntiltModPowFunctor p n) := (good_coef E.good_modT_finsupp).2.2.1 n
theorem pc1' (hA : T.AlmostFin.{2} p) : T.CohomologyAlmostFiniteness p :=
  pc1 p (good_untiltModPowFunctor 1) FiniteLevelApproximation.almost_finiteness_aux_statement hA (localCohomologyAlmostBaseChange_of FiniteLevelApproximation.almost_finiteness_aux_statement kosCont (good_untiltModPowFunctor 1))
end PerfectRingCohomology.LP
end
