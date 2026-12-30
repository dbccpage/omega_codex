import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.GermSpectrum
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Continuity
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.GermFibreProduct
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace SpecLimitCohomologyClasses
open InverseSystemSeparation PointLocalRingStrictlyHenselian LimitLocalizationHenselian
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem exists_class_restricting {T T' : SmallScheme₂} (b : T' ⟶ T) (a : T ⟶ X) (a' : T' ⟶ X) (hw : b ≫ a = a') (M : ModuleCat.{0} Λ) (n : ℤ)
    (y' : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) a n) (x : EtaleHypercohomology ((singleTerm₂ Λ T').obj ((cst Λ T').obj M)) n)
    {ε : DerivedArrowOver (𝟙 T') 0 _ _} (hε : ε.comp (DerivedArrowOver.cartesianArrow a' _) a' 0 = DerivedArrowOver.cst a' M) (hx : ε.act (y'.res b a' hw) n = x) :
    ∃ y : EtaleHypercohomology ((singleTerm₂ Λ T).obj ((cst Λ T).obj M)) n, (DerivedArrowOver.cst b M).act y n = x := by
  obtain ⟨η, hη, -⟩ := exists_acyclic_constant_pullback_arrow a M
  refine ⟨η.act y' n, ?_⟩
  rw [← hx, PullbackHypercohomologyAlong.res,
    DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add _) (zero_add _) (add_zero 0),
    DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add _) (zero_add _) (add_zero 0)]
  congr 1
  apply ((DerivedArrowOver.cart_isCartesianOfDegree a _).bij b a' hw 0 0 rfl _).1
  show DerivedArrowOver.comp _ _ _ _ _ _ = DerivedArrowOver.comp _ _ _ _ _ _
  rw [DerivedArrowOver.comp_assoc _ _ _ _ (Category.id_comp _) _ _ (add_zero 0), hη,
    DerivedArrowOver.comp_assoc _ _ _ _ hw _ _ (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart, hε, DerivedArrowOver.cst_comp]
variable {T : Type} [TopologicalSpace T] [CHaus T] {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
  {R : I → Type} [∀ i, TopologicalSpace (R i)] [∀ i, CHaus (R i)] {π : ∀ i, C(T, R i)}
  {ρ : ∀ i j, i ≤ j → C(R j, R i)} (S : Sys T I R π ρ)
set_option linter.unusedSectionVars false
include S in
theorem rho_id (i : I) (h : i ≤ i) : ρ i i h = ContinuousMap.id _ := by
  ext x
  obtain ⟨t, rfl⟩ := S.surj i x
  exact DFunLike.congr_fun (S.comp i i h) t
include S in
theorem rho_comp {i j k : I} (h : i ≤ j) (h' : j ≤ k) : (ρ i j h).comp (ρ j k h') = ρ i k (h.trans h') := by
  ext x
  obtain ⟨t, rfl⟩ := S.surj k x
  show ρ i j h (ρ j k h' (π k t)) = ρ i k _ (π k t)
  have e1 := DFunLike.congr_fun (S.comp j k h') t
  have e2 := DFunLike.congr_fun (S.comp i k (h.trans h')) t
  have e3 := DFunLike.congr_fun (S.comp i j h) t
  simp only [ContinuousMap.comp_apply] at e1 e2 e3
  rw [e1, e2, e3]
def rF : I ⥤ CommRingCat.{0} where
  obj i := .of C(R i, ℂ)
  map {i j} h := CommRingCat.ofHom (ContinuousMap.compRightAlgHom ℂ ℂ (ρ i j (leOfHom h))).toRingHom
  map_id i := by
    apply CommRingCat.hom_ext
    ext g : 1
    show g.comp (ρ i i _) = g
    rw [rho_id S]; rfl
  map_comp {i j k} a b := by
    apply CommRingCat.hom_ext
    ext g : 1
    show g.comp (ρ i k _) = (g.comp (ρ i j _)).comp (ρ j k _)
    rw [← rho_comp S (leOfHom a) (leOfHom b)]; rfl
def rC : Cocone (rF S) where
  pt := .of (FiniteLevelFunctions π S)
  ι := { app i := CommRingCat.ofHom (upB S i)
         naturality {i j} h := by
          exact (congrArg CommRingCat.ofHom (upB_comp_transition S (leOfHom h))).trans (Category.comp_id _).symm }
theorem upB_injective (i : I) : Function.Injective (upB S i) := fun g h e => by
  ext x
  obtain ⟨t, rfl⟩ := S.surj i x
  exact DFunLike.congr_fun (congrArg Subtype.val e) t
def rColim : IsColimit (rC S) :=
  haveI := reflectsColimit_of_reflectsIsomorphisms (rF S) (forget CommRingCat)
  isColimitOfReflects (forget CommRingCat) (Types.FilteredColimit.isColimitOf' _ _
    (fun x : FiniteLevelFunctions π S => by
      obtain ⟨_, i, g, rfl⟩ := x
      exact ⟨i, g, rfl⟩)
    (fun i x y h => ⟨i, 𝟙 i, by
      have : x = y := upB_injective S i h
      rw [this]⟩))
def rO : Iᵒᵖ ⥤ Over (Sp ℂ) where
  obj i := Over.mk (specStructureMap (R i.unop))
  map h := Over.homMk (Spec.map ((rF S).map h.unop)) (Spec.map_comp _ _).symm
  map_id _ := Over.OverMorphism.ext (by simp; exact Spec.map_id _)
  map_comp a b := Over.OverMorphism.ext (by simp; exact Spec.map_comp _ _)
def rCone : Cone (rO S) where
  pt := Over.mk (specMapOfRingHom₂ (algebraMap ℂ (FiniteLevelFunctions π S)))
  π := { app i := Over.homMk (specMapOfRingHom₂ (upB S i.unop)) (Spec.map_comp _ _).symm
         naturality i j h := Over.OverMorphism.ext ((Category.id_comp _).trans (by
          show specMapOfRingHom₂ (upB S j.unop) = specMapOfRingHom₂ (upB S i.unop) ≫ Spec.map ((rF S).map h.unop)
          exact (congrArg Spec.map ((rC S).w h.unop).symm).trans (Spec.map_comp _ _))) }
def rLim : IsLimit (rCone S) :=
  haveI := IsCofiltered.isConnected Iᵒᵖ
  isLimitOfReflects (Over.forget _) (isLimitOfPreserves Scheme.Spec (rColim S).op)
abbrev pI (i : I) : Sp (FiniteLevelFunctions π S) ⟶ SpecContinuousFunctions (R i) := specMapOfRingHom₂ (upB S i)
instance quasiCompactSeparated_levelSpec (i : Iᵒᵖ) : IsQuasiCompactSeparated ((rO S).obj i).left := 
  show IsQuasiCompactSeparated (SpecContinuousFunctions (R i.unop)) from ⟨inferInstance, inferInstance⟩
instance isAffineHom_levelSpec_map {i j : Iᵒᵖ} (a : i ⟶ j) : IsAffineHom ((rO S).map a).left :=
  inferInstanceAs (IsAffineHom (Spec.map _))
theorem lim_cls (M : ModuleCat.{0} Λ) (n : ℤ) (x : EtaleHypercohomology ((singleTerm₂ Λ (Sp (FiniteLevelFunctions π S))).obj ((cst Λ _).obj M)) n) :
    ∃ (i : I) (y : EtaleHypercohomology ((singleTerm₂ Λ (SpecContinuousFunctions (R i))).obj ((cst Λ _).obj M)) n), (DerivedArrowOver.cst (pI S i) M).act y n = x := by
  obtain ⟨ε, hε, aε⟩ := exists_acyclic_constant_pullback_arrow (Λ := Λ) (rCone S).pt.hom M
  obtain ⟨x', hx'⟩ := (aε n n (zero_add _)).2 x
  obtain ⟨i, y', hy'⟩ := EtaleCohomologyTheory.lim_surj (rO S) (rCone S) (rLim S) _ (bounded_single₂ _) n x'
  obtain ⟨y, hy⟩ := exists_class_restricting (pI S i.unop) (specStructureMap (R i.unop)) (rCone S).pt.hom (Over.w ((rCone S).π.app i)) M n y' x hε
    ((congrArg (fun z => ε.act z n) hy').trans hx')
  exact ⟨i.unop, y, hy⟩
end SpecLimitCohomologyClasses
end UniformisedCohomology
end
end
section
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace AcyclicityTransport
variable {Λ : Type} [CommRing Λ]

theorem acyc_of_eq {W V Z S : SmallScheme₂} {s : W ⟶ V} {u : W ⟶ Z} {e : V ⟶ S} {b : Z ⟶ S} (hsu : u ≫ b = s ≫ e)
    {K : D Λ Z} {L : D Λ S} {J₁ J₂ : D Λ W} {N N' : D Λ V}
    (κ₁ : DerivedArrowOver u 0 J₁ K) (κ₂ : DerivedArrowOver u 0 J₂ K) (hκ₁ : κ₁.IsCartesianOfDegree) (hκ₂ : κ₂.IsCartesianOfDegree)
    (ψ : DerivedArrowOver b 0 K L) (cL : DerivedArrowOver e 0 N' L) (hcL : cL.IsCartesianOfDegree)
    (β₁ : DerivedArrowOver s 0 J₁ N) (γ : DerivedArrowOver (𝟙 V) 0 N N') (β₂ : DerivedArrowOver s 0 J₂ N')
    (h₁ : (β₁.comp γ s 0).comp cL (s ≫ e) 0 = κ₁.comp ψ (s ≫ e) 0 hsu)
    (h₂ : β₂.comp cL (s ≫ e) 0 = κ₂.comp ψ (s ≫ e) 0 hsu)
    (hβ₁ : β₁.Acyc) (hβ₂ : β₂.Acyc) : γ.Acyc := by
  obtain ⟨τ, hτ⟩ := (hκ₂.bij (𝟙 W) u (by simp) 0 0 rfl J₁).2 κ₁
  change τ.comp κ₂ u 0 = κ₁ at hτ
  have hτc : τ.IsCartesianOfDegree := by
    have h' : (τ.comp κ₂ u 0).IsCartesianOfDegree := by rw [hτ]; exact hκ₁
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h' hκ₂
  have hτa : τ.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree τ).2 hτc).acyc
  have e1 : β₁.comp γ s 0 = τ.comp β₂ s 0 := by
    apply (hcL.bij s (s ≫ e) rfl 0 0 rfl J₁).1
    change (β₁.comp γ s 0).comp cL (s ≫ e) 0 = (τ.comp β₂ s 0).comp cL (s ≫ e) 0
    rw [h₁, DerivedArrowOver.comp_assoc τ β₂ cL (ef := s) (fg := s ≫ e) (efg := s ≫ e) (a := 0) (b := 0) (c := 0) (by simp) rfl rfl rfl rfl rfl, h₂,
      ← DerivedArrowOver.comp_assoc τ κ₂ ψ (ef := u) (fg := s ≫ e) (efg := s ≫ e) (a := 0) (b := 0) (c := 0) (by simp) hsu hsu rfl rfl rfl]
    congr 1
    exact hτ.symm
  have : (β₁.comp γ s 0).Acyc := by rw [e1]; exact hτa.comp hβ₂ _ _
  exact DerivedArrowOver.Acyc.of_comp_left _ _ this hβ₁

end AcyclicityTransport
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace PointwiseCartesian
variable {Λ : Type} [CommRing Λ]

theorem isCartesianOfDegree_evalPoint (hPB : PushforwardStalkAcyclic Λ) {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T']
    {X Y Z : SmallScheme₂} {f : Y ⟶ Sp ℂ} {p : X ⟶ Y} {ε : SpecContinuousFunctions T ⟶ Y} {ε' : SpecContinuousFunctions T' ⟶ X} {φ : C(T', T)}
    {a : Z ⟶ X} {b : Z ⟶ SpecContinuousFunctions T} {r : SpecContinuousFunctions T' ⟶ Z} (hp : UniversalPushforwardBaseChange Λ p) (hε : IsAnalyticModel f ε) (hε' : IsAnalyticModel (p ≫ f) ε')
    (sq : IsPullback a b p ε) (ha : r ≫ a = ε') (hb : r ≫ b = spc φ)
    (exists_place_above₆ : ∀ (y : Pts f) (F : SmallScheme₂) (i : F ⟶ X) (q : F ⟶ Sp ℂ), IsPullback i q p y.1 →
      ∀ (W : Type) [TopologicalSpace W] [CHaus W] (e : SpecContinuousFunctions W ⟶ F), IsAnalyticModel q e → AcycMap Λ e)
    {K : D Λ Z} (hK : Bdd K) {L M : D Λ (SpecContinuousFunctions T)} (ψ : DerivedArrowOver b 0 K L) (hψ : ψ.IsPush)
    (χ : DerivedArrowOver (spc φ) 0 ((derivedEtalePullback Λ r).obj K) M) (hχ : χ.IsPush) (α : DerivedArrowOver (𝟙 _) 0 M L)
    (hα : χ.comp α (spc φ) 0 = (DerivedArrowOver.cartesianArrow r K).comp ψ (spc φ) 0 hb) (t : T) :
    ((DerivedArrowOver.cartesianArrow (evalPoint t) M).comp α (evalPoint t ≫ 𝟙 _) 0).IsCartesianOfDegree := by
  have : ∀ R : CommRingCat.{0}, IsQuasiCompactSeparated (Spec R) := fun R => ⟨inferInstance, inferInstance⟩
  have : CHaus (φ ⁻¹' {t} : Set T') := CHaus.closed (isClosed_singleton.preimage φ.continuous)
  set ι := incl (φ ⁻¹' {t})
  have hι : Function.Injective ι := Subtype.val_injective
  have hr : Set.range ι = φ ⁻¹' {t} := Subtype.range_coe
  have h := AnalytificationFibre.spc_comp_spc_of_const φ t ι (fun w => w.2)
  have hrK : Bdd ((derivedEtalePullback Λ r).obj K) := (DerivedArrowOver.cart_isCartesianOfDegree r K).bdd hK
  obtain ⟨b₂, hb₂⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (evalPoint t) M).bij (specStructureMap _) (specStructureMap _ ≫ evalPoint t) rfl 0 0 rfl _).2
    ((DerivedArrowOver.cartesianArrow (spc ι) ((derivedEtalePullback Λ r).obj K)).comp χ (specStructureMap _ ≫ evalPoint t) 0 h)
  change b₂.comp _ (specStructureMap _ ≫ evalPoint t) 0 = _ at hb₂
  have hb₂a := hPB T T' φ 0 _ M χ hrK hχ t _ ι hι hr h b₂ hb₂
  have sq' := IsPullback.of_hasPullback b (evalPoint t)
  obtain ⟨φ', hBC⟩ := exists_isBC sq' ψ (DerivedArrowOver.cartesianArrow (pullback.fst b (evalPoint t)) K) (DerivedArrowOver.cartesianArrow (evalPoint t) L)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := hp b a ε sq (evalPoint t) φ' ψ _ _ hBC hK hψ
  have hsu : (spc ι ≫ r) ≫ b = specStructureMap _ ≫ evalPoint t := by rw [Category.assoc, hb, h]
  set e := sq'.lift (spc ι ≫ r) (specStructureMap _) hsu
  have he := exists_place_above₆ (hε.pts t) _ _ _ (sq'.paste_horiz sq) _ e
    (AnalytificationFibre.isAn_lift_fibre hε hε' sq ha hb t sq' ι hι hr h)
  have hgK : Bdd ((derivedEtalePullback Λ (pullback.fst b (evalPoint t))).obj K) := (DerivedArrowOver.cart_isCartesianOfDegree _ K).bdd hK
  have hβ₂ : ((DerivedArrowOver.cartesianArrow e _).comp φ' (specStructureMap _) 0 (sq'.lift_snd _ _ _)).Acyc :=
    (he _ hgK).comp hφ'.acyc _ _
  obtain ⟨γ, hγ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (evalPoint t) L).bij (𝟙 _) (evalPoint t ≫ 𝟙 _) (by simp) 0 0 rfl _).2
    ((DerivedArrowOver.cartesianArrow (evalPoint t) M).comp α (evalPoint t ≫ 𝟙 _) 0)
  change γ.comp _ (evalPoint t ≫ 𝟙 _) 0 = _ at hγ
  have hγa : γ.Acyc := by
    refine AcyclicityTransport.acyc_of_eq hsu ((DerivedArrowOver.cartesianArrow (spc ι) _).comp (DerivedArrowOver.cartesianArrow r K) (spc ι ≫ r) 0)
      ((DerivedArrowOver.cartesianArrow e _).comp (DerivedArrowOver.cartesianArrow _ K) (spc ι ≫ r) 0 (sq'.lift_fst _ _ _))
      ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _)
      ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _) ψ (DerivedArrowOver.cartesianArrow (evalPoint t) L) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      b₂ γ _ ?_ ?_ hb₂a hβ₂
    · rw [DerivedArrowOver.comp_assoc b₂ γ _ (ef := specStructureMap _) (fg := evalPoint t ≫ 𝟙 _) (efg := specStructureMap _ ≫ evalPoint t) (a := 0) (b := 0)
        (c := 0) (by simp) (by simp) rfl rfl rfl rfl, hγ,
        ← DerivedArrowOver.comp_assoc b₂ _ α (ef := specStructureMap _ ≫ evalPoint t) (fg := evalPoint t ≫ 𝟙 _) (efg := specStructureMap _ ≫ evalPoint t) (a := 0)
        (b := 0) (c := 0) rfl rfl (by simp) rfl rfl rfl, hb₂,
        DerivedArrowOver.comp_assoc _ χ α (ef := specStructureMap _ ≫ evalPoint t) (fg := spc φ) (efg := specStructureMap _ ≫ evalPoint t) (a := 0) (b := 0)
        (c := 0) h (by simp) (by simp) rfl rfl rfl, hα,
        ← DerivedArrowOver.comp_assoc _ _ ψ (ef := spc ι ≫ r) (fg := spc φ) (efg := specStructureMap _ ≫ evalPoint t) (a := 0) (b := 0)
        (c := 0) rfl hb hsu rfl rfl rfl]
    · rw [DerivedArrowOver.comp_assoc _ φ' _ (ef := specStructureMap _) (fg := pullback.fst b (evalPoint t) ≫ b) (efg := specStructureMap _ ≫ evalPoint t)
        (a := 0) (b := 0) (c := 0) (sq'.lift_snd _ _ _) sq'.w.symm rfl rfl rfl rfl, hBC.w,
        ← DerivedArrowOver.comp_assoc _ _ ψ (ef := spc ι ≫ r) (fg := pullback.fst b (evalPoint t) ≫ b) (efg := specStructureMap _ ≫ evalPoint t)
        (a := 0) (b := 0) (c := 0) (sq'.lift_fst _ _ _) rfl hsu rfl rfl rfl]
  rw [← hγ]
  exact ((DerivedArrowOver.isCartesianOfDegree_iff_acyc γ).2 hγa).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _

end PointwiseCartesian
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology

theorem stRel {Λ : Type} [CommRing Λ] (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) (hPB : PushforwardStalkAcyclic Λ) : StRel Λ := by
  intro T T' _ _ _ _ X Y Z _ f p _ _ ε ε' φ a b r hp hε hε' sq ha hb exists_place_above₆ K hK
  obtain ⟨a0, ha0⟩ := hK
  obtain ⟨L, ψ, -, hψ⟩ := DerivedArrowOver.exists_push b K a0
  obtain ⟨a1, ha1⟩ : Bdd ((derivedEtalePullback Λ r).obj K) := (DerivedArrowOver.cart_isCartesianOfDegree r K).bdd ⟨a0, ha0⟩
  obtain ⟨M, χ, -, hχ⟩ := DerivedArrowOver.exists_push (spc φ) ((derivedEtalePullback Λ r).obj K) a1
  obtain ⟨α, hα⟩ := (hχ.bij (𝟙 _) (spc φ) (by simp) 0 0 rfl L).2 ((DerivedArrowOver.cartesianArrow r K).comp ψ (spc φ) 0 hb)
  change χ.comp α (spc φ) 0 = _ at hα
  have hαa : α.Acyc := closedPointIsoCriterion₂ T 0 M L α (hχ.bdd ⟨a1, ha1⟩) (hψ.bdd ⟨a0, ha0⟩)
    (fun t => PointwiseCartesian.isCartesianOfDegree_evalPoint hPB hp hε hε' sq ha hb exists_place_above₆ ⟨a0, ha0⟩ ψ hψ χ hχ α hα t)
  have : ((DerivedArrowOver.cartesianArrow r K).comp ψ (spc φ) 0 hb).Acyc := by
    rw [← hα]; exact hχ.acyc.comp hαa _ _
  exact DerivedArrowOver.Acyc.of_comp_right _ _ this hψ.acyc

end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace AcyclicityBaseChange
variable {Λ : Type} [CommRing Λ]

theorem acyclicMap_baseChange {X Y Z S : SmallScheme₂} [IsQuasiCompactSeparated Y] [IsQuasiCompactSeparated S] {p : X ⟶ Y} {e : S ⟶ Y} {a : Z ⟶ X} {b : Z ⟶ S}
    (sq : IsPullback a b p e) (hp : UniversalPushforwardBaseChange Λ p) (he : AcycMap Λ e) : AcycMap Λ a := by
  intro K hK
  obtain ⟨a0, ha0⟩ := hK
  obtain ⟨L, φ, -, hφ⟩ := DerivedArrowOver.exists_push p K a0
  obtain ⟨φ', hbc⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow a K) (DerivedArrowOver.cartesianArrow e L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h1 : φ'.IsPush := hp p (𝟙 _) (𝟙 _) (IsPullback.id_horiz p) e φ' φ _ _ hbc ⟨a0, ha0⟩ hφ
  have h3 : ((DerivedArrowOver.cartesianArrow a K).comp φ (a ≫ p) 0).Acyc := by
    rw [← hbc.w]; exact DerivedArrowOver.Acyc.comp h1.acyc (he.acyc (DerivedArrowOver.cart_isCartesianOfDegree _ _) (hφ.bdd ⟨a0, ha0⟩)) _ _
  exact DerivedArrowOver.Acyc.of_comp_right _ _ h3 hφ.acyc

theorem cmp_comp {X Y : SmallScheme₂} [IsQuasiCompactSeparated Y] {f : Y ⟶ Sp ℂ} [IsSeparated f] {p : X ⟶ Y} [QuasiCompact p]
    [IsSeparated p] (hFun : StFun) (hRel : StRel Λ) (hp : UniversalPushforwardBaseChange Λ p)
    (hY : ∃ (T : Type) (_ : TopologicalSpace T) (_ : CHaus T) (ε : SpecContinuousFunctions T ⟶ Y), IsAnalyticModel f ε) (hf : Cmp Λ f)
    (exists_place_above₆ : ∀ (y : Pts f) (F : SmallScheme₂) (i : F ⟶ X) (q : F ⟶ Sp ℂ), IsPullback i q p y.1 → Cmp Λ q) :
    Cmp Λ (p ≫ f) := by
  intro T' _ _ ε' hε'
  obtain ⟨T, _, _, ε, hε⟩ := hY
  obtain ⟨φ, hφ⟩ := hFun T T' Y f ε (ε' ≫ p) hε (by rw [Category.assoc]; exact hε'.ovr)
  have sq := IsPullback.of_hasPullback p ε
  have hr := hRel T T' X Y (pullback p ε) f p ε ε' φ (pullback.fst p ε) (pullback.snd p ε)
    (pullback.lift ε' (spc φ) hφ.symm) hp hε hε' sq (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (fun y F i q h => exists_place_above₆ y F i q h)
  have ha := acyclicMap_baseChange sq hp (hf T ε hε)
  have := am_comp4i hr ha
  rwa [pullback.lift_fst] at this

theorem cmp_cover {X Y : SmallScheme₂} [IsQuasiCompactSeparated Y] {f : Y ⟶ Sp ℂ} (μ : X ⟶ Y) [IsIntegralHom μ] [Surjective μ]
    (hInt : StInt) (hRel : StRel Λ) (hC0 : ComparisonIntegralOverComplex Λ) (h : Cmp Λ (μ ≫ f)) : Cmp Λ f := by
  intro T _ _ ε hε
  obtain ⟨T', _, _, ε', φ, hε', hc, -⟩ := hInt T Y X f ε μ hε
  have sq := IsPullback.of_hasPullback μ ε
  have hr := hRel T T' X Y (pullback μ ε) f μ ε ε' φ (pullback.fst μ ε) (pullback.snd μ ε)
    (pullback.lift ε' (spc φ) hc.symm) (universalPushforwardBaseChange_integral μ) hε hε' sq (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) (fun y F i q hq W _ _ e he => by
      have : IsIntegralHom q := MorphismProperty.of_isPullback (P := @IsIntegralHom) hq inferInstance
      exact hC0 F q W e he)
  have ha : AcycMap Λ (pullback.fst μ ε) := am_cancel4i hr (by rw [pullback.lift_fst]; exact h T' ε' hε')
  apply acycMap_of_embed ε
  intro F
  have := mono_unit (Λ := Λ) μ F
  refine ⟨(push Λ μ).obj ((pb Λ μ).obj F), (etalePullbackPushAdj Λ μ).homEquiv F _ (𝟙 _), mono_homEquiv_id (etalePullbackPushAdj Λ _) F, ?_⟩
  exact cart_acyc_of_isPush_integral sq _ (DerivedArrowOver.counit_isPush ((pb Λ μ).obj F)) (bounded_single₂ _) (ha _ (bounded_single₂ _))

end AcyclicityBaseChange
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ProjectiveSpaceComparison
variable {Λ : Type} [CommRing Λ]

theorem inv_c {n : ℕ} (hn : n ≠ 0) : Inv n (Sp ℂ) := inv_of_isUnit (Nat.cast_ne_zero.2 hn).isUnit

theorem comparison_projectiveSpace {n : ℕ} [Tor Λ n] (hFun : StFun) (hInt : StInt) (hPP : ProjectiveSpaceAnalytification) (hRel : StRel Λ) (hC0 : ComparisonIntegralOverComplex Λ)
    (hCP1 : ComparisonProjectiveLine Λ n) (M : ℕ) : Cmp Λ (ProjSpace.π ℂ M) := by
  induction M with
  | zero => have := isFinite_projSpace_zero ℂ; exact hC0 _ _
  | succ M ih =>
    obtain ⟨Q⟩ := P1.nonempty (PP ℂ M)
    obtain ⟨μ, h₁, h₂, h₃⟩ := exists_mu ℂ M Q
    have : IsQuasiCompactSeparated (PP ℂ M) := IsQuasiCompactSeparated.of_hom (ProjSpace.π ℂ M)
    have : IsQuasiCompactSeparated (PP ℂ (M + 1)) := IsQuasiCompactSeparated.of_hom (ProjSpace.π ℂ (M + 1))
    have hY : ∃ (T : Type) (_ : TopologicalSpace T) (_ : CHaus T) (ε : SpecContinuousFunctions T ⟶ PP ℂ M),
        IsAnalyticModel (ProjSpace.π ℂ M) ε := by
      obtain ⟨T, _, _, ε, hε, -⟩ := hPP M; exact ⟨T, inferInstance, inferInstance, ε, hε⟩
    have h₄ : Cmp Λ (Q.p ≫ ProjSpace.π ℂ M) := by
      refine AcyclicityBaseChange.cmp_comp (f := ProjSpace.π ℂ M) hFun hRel (properBaseChange_projLine ((inv_c (Tor.ne (Λ := Λ))).pull (ProjSpace.π ℂ M)) Q) hY ih
        fun y F i q hq => ?_
      obtain ⟨Q', e, -, -, hp, -⟩ := Q.bc hq
      subst e
      simp only [eqToHom_refl, Category.id_comp] at hp
      subst hp
      exact hCP1 Q'
    rw [← h₃] at h₄
    exact AcyclicityBaseChange.cmp_cover μ hInt hRel hC0 h₄

end ProjectiveSpaceComparison

theorem stCAll {Λ : Type} [CommRing Λ] {n : ℕ} [Tor Λ n] (hFun : StFun) (hInt : StInt) (hPP : ProjectiveSpaceAnalytification)
    (hRel : StRel Λ) (hC0 : ComparisonIntegralOverComplex Λ) (hCP1 : ComparisonProjectiveLine Λ n) : StCAll Λ n := by
  intro X f hf
  obtain ⟨M, i, hi, rfl⟩ := hf
  have : IsQuasiCompactSeparated (PP ℂ M) := IsQuasiCompactSeparated.of_hom (ProjSpace.π ℂ M)
  refine AcyclicityBaseChange.cmp_comp hFun hRel (universalPushforwardBaseChange_integral i) ?_ (ProjectiveSpaceComparison.comparison_projectiveSpace hFun hInt hPP hRel hC0 hCP1 M)
    fun y F j q hq => ?_
  · obtain ⟨T, _, _, ε, hε, -⟩ := hPP M; exact ⟨T, inferInstance, inferInstance, ε, hε⟩
  · have : IsIntegralHom q := MorphismProperty.of_isPullback (P := @IsIntegralHom) hq inferInstance
    exact hC0 F q

theorem stEx {Λ : Type} [CommRing Λ] (hInt : StInt) (hPP : ProjectiveSpaceAnalytification) (hCD0 : CohDimTotallyDisconnected Λ) (hCD1 : CohDimEuclideanSubspace Λ)
    (hCD2 : CohDimFibreBound Λ) : StEx Λ := by
  intro X f hf
  obtain ⟨M, i, hi, rfl⟩ := hf
  obtain ⟨T, _, _, ε, hε, k, φ, hφ⟩ := hPP M
  obtain ⟨T', _, _, ε', ψ, hε', -, htd⟩ := hInt T _ X (ProjSpace.π ℂ M) ε i hε
  refine ⟨T', inferInstance, inferInstance, ε', hε', k + 0, hCD2 T T' ψ k 0 (hCD1 T k φ hφ) fun t => ?_⟩
  have : CHaus (ψ ⁻¹' {t} : Set T') := CHaus.closed (isClosed_singleton.preimage ψ.continuous)
  exact hCD0 _

end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace GermRingAcyclicity
open InverseSystemSeparation PointLocalRingStrictlyHenselian LimitLocalizationHenselian GermRingSpectrum
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ]
variable {T : Type} [TopologicalSpace T] [CHaus T] {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
  {R : I → Type} [∀ i, TopologicalSpace (R i)] [∀ i, CHaus (R i)] {π : ∀ i, C(T, R i)}
  {ρ : ∀ i j, i ≤ j → C(R j, R i)} (S : Sys T I R π ρ)
theorem dvd_B (t : T) (f : C(T, ℂ)) (hf : f t ≠ 0) : ∃ b : FiniteLevelFunctions π S, b.1 t ≠ 0 ∧ f ∣ b.1 := by
  obtain ⟨w, hw⟩ := inv_near f t hf
  obtain ⟨a, c, hac, ha, hc⟩ := sep S t _ hw
  refine ⟨a, ha, w * a.1, ContinuousMap.ext fun x => ?_⟩
  show a.1 x = f x * (w x * a.1 x)
  by_cases hx : (f * w) x = 1
  · rw [← mul_assoc, show f x * w x = 1 from hx, one_mul]
  · have h1 : a.1 x * c.1 x = 0 := DFunLike.congr_fun (congrArg Subtype.val hac) x
    rw [(mul_eq_zero.1 h1).resolve_right (hc x hx)]; simp
theorem gm_loc (t : T) : IsLocalization (((RingHom.ker (eB S t)).primeCompl).map (al S)) (gm t) := by
  refine (IsLocalization.iff_of_le_of_exists_dvd _ (RingHom.ker (ev0 t)).primeCompl ?_ ?_).2 inferInstance
  · rintro _ ⟨b, hb, rfl⟩ hm
    exact hb hm
  · intro f hf
    obtain ⟨b, hb, hd⟩ := dvd_B S t f fun h => hf h
    exact ⟨_, ⟨b, fun h => hb h, rfl⟩, hd⟩
def tau (t : T) : PointLocalRing (eB S t) →+* gm t :=
  IsLocalization.lift (M := (RingHom.ker (eB S t)).primeCompl) (S := PointLocalRing (eB S t))
    (g := (algebraMap C(T, ℂ) (gm t)).comp (al S)) fun y =>
    IsLocalization.map_units (gm t) (⟨al S y, fun hm => y.2 hm⟩ : (RingHom.ker (ev0 t)).primeCompl)
theorem tau_comp (t : T) : (tau S t).comp (algebraMap _ (PointLocalRing (eB S t))) = (algebraMap C(T, ℂ) (gm t)).comp (al S) :=
  IsLocalization.lift_comp _
abbrev gS : SpecContinuousFunctions T ⟶ Sp (FiniteLevelFunctions π S) := specMapOfRingHom₂ (al S)
abbrev lB (t : T) : Sp (PointLocalRing (eB S t)) ⟶ Sp (FiniteLevelFunctions π S) := specMapOfRingHom₂ (algebraMap _ (PointLocalRing (eB S t)))
abbrev limitClosedPoint (t : T) : Sp ℂ ⟶ Sp (FiniteLevelFunctions π S) := specMapOfRingHom₂ (eB S t)
theorem sq (t : T) : IsPullback (lc t) (specMapOfRingHom₂ (tau S t)) (gS S) (lB S t) := by
  have := gm_loc S t
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization (al S) (tau S t) (tau_comp S t) (RingHom.ker (eB S t)).primeCompl)
theorem acyc_cancel {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (ab : X ⟶ Z) (h : a ≫ b = ab) (ha : AcycMap Λ a)
    (hab : AcycMap Λ ab) : AcycMap Λ b := fun K hK => by
  have hc : (DerivedArrowOver.tr K a b ab h).Acyc := ha.acyc (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) ((DerivedArrowOver.cart_isCartesianOfDegree b K).bdd hK)
  have e := DerivedArrowOver.tr_comp_cart_eq_cart K a b ab h
  exact DerivedArrowOver.Acyc.of_comp_left _ _ (e ▸ hab K hK) hc
theorem evg_comp_tau (t : T) : (germEval t).comp (tau S t) = localRingEval (eB S t) := by
  apply IsLocalization.ringHom_ext (RingHom.ker (eB S t)).primeCompl
  rw [RingHom.comp_assoc, tau_comp, ← RingHom.comp_assoc, germEval_comp_algebraMap, evl_comp_algebraMap]
theorem tau_acyc (t : T) : AcycMap Λ (specMapOfRingHom₂ (tau S t)) := by
  have := strictlyHenselian_localization_eB S t
  have := GermRingHenselian.gm_sh t
  refine acyc_cancel (specMapOfRingHom₂ (germEval t)) (specMapOfRingHom₂ (tau S t)) (specMapOfRingHom₂ (localRingEval (eB S t))) ?_ (IdempotentClopenBasis.acyc_local _) (IdempotentClopenBasis.acyc_local _)
  unfold specMapOfRingHom₂
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, evg_comp_tau]
theorem x_eq (t : T) : specMapOfRingHom₂ (localRingEval (eB S t)) ≫ lB S t = limitClosedPoint S t := by
  unfold specMapOfRingHom₂
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, evl_comp_algebraMap]
abbrev ConstantSheafComplex (X : SmallScheme₂) (M : ModuleCat.{0} Λ) : D Λ X := (singleTerm₂ Λ X).obj ((cst Λ X).obj M)
theorem acyc_loc (t : T) (M : ModuleCat.{0} Λ) {L : D Λ (Sp (FiniteLevelFunctions π S))} (φ : DerivedArrowOver (gS S) 0 (ConstantSheafComplex _ M) L) (hφ : φ.IsPush)
    (ψ : DerivedArrowOver (𝟙 _) 0 L (ConstantSheafComplex _ M)) (hψ : φ.comp ψ (gS S) 0 = DerivedArrowOver.cst (gS S) M)
    (γ : DerivedArrowOver (𝟙 _) 0 ((derivedEtalePullback Λ (lB S t)).obj L) ((derivedEtalePullback Λ (lB S t)).obj (ConstantSheafComplex _ M)))
    (hγ : γ.comp (DerivedArrowOver.cartesianArrow (lB S t) _) (lB S t) 0 = (DerivedArrowOver.cartesianArrow (lB S t) L).comp ψ (lB S t) 0) : γ.Acyc := by
  have hq : ∀ R : CommRingCat.{0}, IsQuasiCompactSeparated (Spec R) := fun R => ⟨inferInstance, inferInstance⟩
  have := hq (.of C(T, ℂ))
  have := hq (.of (FiniteLevelFunctions π S))
  have hsq := sq S t
  obtain ⟨φ', hBC⟩ := exists_isBC hsq φ (DerivedArrowOver.cartesianArrow (lc t) _) (DerivedArrowOver.cartesianArrow (lB S t) L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := bcAlong_of_isProEt (gS S) (lB S t) (isProEt_localization _) φ' φ _ _ hBC (bounded_single₂ _) hφ
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (lB S t) (ConstantSheafComplex _ M)).bij (specMapOfRingHom₂ (tau S t)) _ rfl 0 0 rfl _).2
    ((DerivedArrowOver.cartesianArrow (lc t) (ConstantSheafComplex _ M)).comp (DerivedArrowOver.cst (gS S) M) (specMapOfRingHom₂ (tau S t) ≫ lB S t) 0 hsq.w)
  change β.comp _ (specMapOfRingHom₂ (tau S t) ≫ lB S t) 0 = _ at hβ
  have hβc : β.IsCartesianOfDegree := by
    have : (β.comp (DerivedArrowOver.cartesianArrow (lB S t) (ConstantSheafComplex _ M)) (specMapOfRingHom₂ (tau S t) ≫ lB S t) 0).IsCartesianOfDegree := by
      rw [hβ]; exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cst_isCartesianOfDegree M) _ _
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ this (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hβa : β.Acyc := (tau_acyc S t).acyc hβc ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd (bounded_single₂ _))
  refine AcyclicityTransport.acyc_of_eq hsq.w (DerivedArrowOver.cartesianArrow (lc t) _) (DerivedArrowOver.cartesianArrow (lc t) _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cst (gS S) M) (DerivedArrowOver.cartesianArrow (lB S t) _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) φ' γ β ?_ hβ hφ'.acyc hβa
  rw [DerivedArrowOver.comp_assoc φ' γ _ (ef := specMapOfRingHom₂ (tau S t)) (fg := lB S t) (efg := specMapOfRingHom₂ (tau S t) ≫ lB S t) (a := 0) (b := 0)
      (c := 0) (by simp) (by simp) rfl rfl rfl rfl, hγ,
    ← DerivedArrowOver.comp_assoc φ' _ ψ (ef := lc t ≫ gS S) (fg := lB S t) (efg := specMapOfRingHom₂ (tau S t) ≫ lB S t) (a := 0) (b := 0)
      (c := 0) hsq.w.symm (by simp) (by simp [hsq.w]) rfl rfl rfl, hBC.w,
    DerivedArrowOver.comp_assoc _ φ ψ (ef := lc t ≫ gS S) (fg := gS S) (efg := specMapOfRingHom₂ (tau S t) ≫ lB S t) (a := 0) (b := 0)
      (c := 0) rfl (by simp) (by simp [hsq.w]) rfl rfl rfl, hψ]
end GermRingAcyclicity
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace AcyclicityFromPointCartesian
open InverseSystemSeparation PointLocalRingStrictlyHenselian LimitLocalizationHenselian SpecLimitCohomologyClasses GermRingAcyclicity GermRingSpectrum
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ]
theorem isCartesianOfDegree_closedPoint_of_acyc {V Y : SmallScheme₂} (p : Sp ℂ ⟶ V) (l : V ⟶ Y) (x : Sp ℂ ⟶ Y) (hx : p ≫ l = x) (hpA : AcycMap Λ p)
    {L K : D Λ Y} (hL : Bdd L) (hK : Bdd K) (a : DerivedArrowOver (𝟙 Y) 0 L K) (γ : DerivedArrowOver (𝟙 V) 0 ((derivedEtalePullback Λ l).obj L) ((derivedEtalePullback Λ l).obj K))
    (hγ : γ.comp (DerivedArrowOver.cartesianArrow l K) l 0 = (DerivedArrowOver.cartesianArrow l L).comp a l 0) (hγa : γ.Acyc) :
    ((DerivedArrowOver.cartesianArrow x L).comp a x 0).IsCartesianOfDegree := by
  have hL' : Bdd ((derivedEtalePullback Λ l).obj L) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hL
  have hA' : Bdd ((derivedEtalePullback Λ l).obj K) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hK
  obtain ⟨γ₂, hγ₂⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree p ((derivedEtalePullback Λ l).obj K)).bij (𝟙 _) p (by simp) 0 0 rfl _).2
    ((DerivedArrowOver.cartesianArrow p ((derivedEtalePullback Λ l).obj L)).comp γ p 0)
  change γ₂.comp _ p 0 = _ at hγ₂
  have hγ₂a : γ₂.Acyc := by
    have : (γ₂.comp (DerivedArrowOver.cartesianArrow p ((derivedEtalePullback Λ l).obj K)) p 0).Acyc := by
      rw [hγ₂]; exact (hpA _ hL').comp hγa _ _
    exact DerivedArrowOver.Acyc.of_comp_right _ _ this (hpA _ hA')
  have hγ₂c : γ₂.IsCartesianOfDegree := (DerivedArrowOver.isCartesianOfDegree_iff_acyc γ₂).2 hγ₂a
  have cL : ((DerivedArrowOver.cartesianArrow p ((derivedEtalePullback Λ l).obj L)).comp (DerivedArrowOver.cartesianArrow l L) x 0 hx).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  have cA : ((DerivedArrowOver.cartesianArrow p ((derivedEtalePullback Λ l).obj K)).comp (DerivedArrowOver.cartesianArrow l K) x 0 hx).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  obtain ⟨τ, hτ⟩ := (cL.bij (𝟙 _) x (by simp) 0 0 rfl _).2 (DerivedArrowOver.cartesianArrow x L)
  change τ.comp _ x 0 = _ at hτ
  have hτc : τ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hτ ▸ DerivedArrowOver.cart_isCartesianOfDegree _ _) cL
  have key : ((DerivedArrowOver.cartesianArrow p ((derivedEtalePullback Λ l).obj L)).comp (DerivedArrowOver.cartesianArrow l L) x 0 hx).comp a x 0 =
      γ₂.comp ((DerivedArrowOver.cartesianArrow p ((derivedEtalePullback Λ l).obj K)).comp (DerivedArrowOver.cartesianArrow l K) x 0 hx) x 0 := by
    rw [DerivedArrowOver.comp_assoc _ _ a (ef := x) (fg := l) (efg := x) (a := 0) (b := 0) (c := 0) hx (by simp)
        (by simp) rfl rfl rfl, ← hγ,
      ← DerivedArrowOver.comp_assoc γ₂ _ _ (ef := p) (fg := x) (efg := x) (a := 0) (b := 0) (c := 0) (by simp) hx hx rfl rfl rfl,
      hγ₂, DerivedArrowOver.comp_assoc _ γ _ (ef := p) (fg := l) (efg := x) (a := 0) (b := 0) (c := 0) (by simp) (by simp) hx rfl rfl rfl]
  rw [← hτ, DerivedArrowOver.comp_assoc τ _ a (ef := x) (fg := x) (efg := x) (a := 0) (b := 0) (c := 0) (by simp) (by simp)
    (by simp) rfl rfl rfl, key]
  exact hτc.comp (hγ₂c.comp cA _ _) _ _
section
variable {T : Type} [TopologicalSpace T] [CHaus T] {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
  {R : I → Type} [∀ i, TopologicalSpace (R i)] [∀ i, CHaus (R i)] {π : ∀ i, C(T, R i)}
  {ρ : ∀ i j, i ≤ j → C(R j, R i)} (S : Sys T I R π ρ)
theorem isCartesianOfDegree_closedPoint (t : T) (M : ModuleCat.{0} Λ) {L : D Λ (Sp (FiniteLevelFunctions π S))} (φ : DerivedArrowOver (gS S) 0 (ConstantSheafComplex _ M) L) (hφ : φ.IsPush)
    (ψ : DerivedArrowOver (𝟙 _) 0 L (ConstantSheafComplex _ M)) (hψ : φ.comp ψ (gS S) 0 = DerivedArrowOver.cst (gS S) M) :
    ((DerivedArrowOver.cartesianArrow (limitClosedPoint S t) L).comp ψ (limitClosedPoint S t) 0).IsCartesianOfDegree := by
  have := strictlyHenselian_localization_eB S t
  obtain ⟨γ, hγ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (lB S t) (ConstantSheafComplex _ M)).bij (𝟙 _) (lB S t) (by simp) 0 0 rfl _).2
    ((DerivedArrowOver.cartesianArrow (lB S t) L).comp ψ (lB S t) 0)
  change γ.comp _ (lB S t) 0 = _ at hγ
  exact isCartesianOfDegree_closedPoint_of_acyc _ (lB S t) _ (x_eq S t) (IdempotentClopenBasis.acyc_local _) (hφ.bdd (bounded_single₂ _)) (bounded_single₂ _) ψ γ hγ
    (acyc_loc S t M φ hφ ψ hψ γ hγ)
end
theorem acyc_of_core {X : SmallScheme₂} {ι : Type} (x : ι → (Sp ℂ ⟶ X))
    (core : ∀ K : D Λ X, Bdd K → (∀ i, IsZero ((derivedEtalePullback Λ (x i)).obj K)) → ∀ n, Subsingleton (EtaleHypercohomology K n))
    {K L : D Λ X} (a : DerivedArrowOver (𝟙 X) 0 K L) (hK : Bdd K) (hL : Bdd L)
    (h : ∀ i, ((DerivedArrowOver.cartesianArrow (x i) K).comp a (x i) 0).IsCartesianOfDegree) : a.Acyc := by
  obtain ⟨C, Tr, rfl⟩ := Tri.exists_cone a
  have hC : Bdd C := Tr.bdd₃ hL hK
  have hz : ∀ n, Subsingleton (EtaleHypercohomology C n) := core C hC fun i => by
    obtain ⟨T', hT'⟩ := Tri.exists_pull Tr (x i) (DerivedArrowOver.cartesianArrow (x i) L) (DerivedArrowOver.cartesianArrow (x i) K) (DerivedArrowOver.cartesianArrow (x i) C)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have e : (T'.a.comp (DerivedArrowOver.cartesianArrow (x i) L) (x i) 0).IsCartesianOfDegree := by
      rw [hT'.a]; exact h i
    exact T'.isCartesianOfDegree_a_iff.1 (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ e (DerivedArrowOver.cart_isCartesianOfDegree _ _))
  intro n k hk
  obtain rfl : n = k := by omega
  refine ⟨?_, fun c => ?_⟩
  · have hinj : Function.Injective (DerivedArrowOver.actLinearMap Tr.a n n (by omega)) := by
      refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
      have hy' : Tr.a.comp y (𝟙 X) n = 0 := by
        rw [← DerivedArrowOver.act_id_map]; exact hy
      obtain ⟨w, rfl⟩ := Tr.ex₁ (n - 1) n (by omega) _ y hy'
      rw [Subsingleton.elim w 0, DerivedArrowOver.comp_zero]
    exact hinj
  · have h0 : Tr.b.comp c (𝟙 X) n = 0 := Subsingleton.elim (h := hz n) _ _
    obtain ⟨y, hy⟩ := Tr.ex₂ n _ c h0
    exact ⟨y, by show DerivedArrowOver.act _ _ _ _ = _; rw [DerivedArrowOver.act_id_map]; exact hy⟩
end AcyclicityFromPointCartesian
end UniformisedCohomology
end
end
