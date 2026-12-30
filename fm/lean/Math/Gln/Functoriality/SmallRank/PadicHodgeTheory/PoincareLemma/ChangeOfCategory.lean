import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.AmaxFlat
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.TotalComplexes
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Statement
import Gln.Functoriality.SmallRank.Schemes.TopForms.LogarithmicDerivations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.ChartLifts
section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function
open scoped TensorProduct

namespace PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
noncomputable section
section
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {G₁ G₂ : C' ⥤ C} (τ : G₁ ⟶ G₂)
abbrev tw (E : Fab C) : G₁ ⋙ E ⟶ G₂ ⋙ E := Functor.whiskerRight τ E
theorem tw_nat {E Y : Fab C} (u : E ⟶ Y) :
    tw τ E ≫ Functor.whiskerLeft G₂ u = Functor.whiskerLeft G₁ u ≫ tw τ Y :=
  NatTrans.ext (funext fun c => u.naturality (τ.app c))
theorem ext_nat (q : ℕ) : ∀ {P E : Fab C} (x : Ext.{2} P E q),
    (extWhiskerHom G₁ x).comp (Ext.mk₀ (tw τ E)) (add_zero q) =
      (Ext.mk₀ (tw τ P)).comp (extWhiskerHom G₂ x) (zero_add q) := by
  induction q with
  | zero =>
    intro P E x
    rw [← Ext.mk₀_addEquiv₀_apply x, extWhiskerHom_mk_zero, extWhiskerHom_mk_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    exact congrArg Ext.mk₀ (tw_nat τ _).symm
  | succ q ih =>
    intro P E x
    let π := Projective.π P
    let S : ShortComplex (Fab C) := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π)
        mono_f := inferInstanceAs (Mono (kernel.ι π))
        epi_g := inferInstanceAs (Epi π) }
    have h0 : (Ext.mk₀ S.g).comp x (zero_add _) = 0 := by
      have : Projective S.X₂ := inferInstanceAs (Projective (Projective.over P))
      exact Ext.eq_zero_of_projective _
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS _ x h0 (add_comm 1 q)
    have e₁ := extWhiskerHom_extClass G₁ hS
    have e₂ := extWhiskerHom_extClass G₂ hS
    let f : S.map (wh G₁) ⟶ S.map (wh G₂) :=
      { τ₁ := tw τ S.X₁, τ₂ := tw τ S.X₂, τ₃ := tw τ S.X₃
        comm₁₂ := tw_nat τ S.f
        comm₂₃ := tw_nat τ S.g }
    have hn := ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact (wh G₁))
      (hS.map_of_exact (wh G₂)) f
    have hn' : (extWhiskerHom G₁ hS.extClass).comp (Ext.mk₀ (tw τ S.X₁)) (add_zero 1) =
        (Ext.mk₀ (tw τ S.X₃)).comp (extWhiskerHom G₂ hS.extClass) (zero_add 1) :=
      (congrArg (Ext.comp · (Ext.mk₀ (tw τ S.X₁)) (add_zero 1)) e₁).trans
        (hn.trans (congrArg (Ext.comp (Ext.mk₀ (tw τ S.X₃)) · (zero_add 1)) e₂.symm))
    rw [extWhiskerHom_comp, extWhiskerHom_comp, Ext.comp_assoc_of_third_deg_zero, ih y,
      ← Ext.comp_assoc_of_second_deg_zero, hn']
    exact Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 q) (by omega)
end
section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {N L : Type*} {N' L' U : Type*}
  [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L] [AddCommGroup N'] [Module S N']
  [AddCommGroup L'] [Module S L'] [AddCommGroup U] [Module S U]
theorem isoUp_tr {f : N →ₛₗ[algebraMap R S] N'} {g : L →ₛₗ[algebraMap R S] L'} (B : L →ₗ[R] N)
    (hB : Bijective B) (A₁ : N' →ₗ[S] U) (A₂ : L' →ₗ[S] U) (h₁ : Bijective A₁) (h₂ : Bijective A₂)
    (h : ∀ x, A₁ (f (B x)) = A₂ (g x)) {c : S} (hc : IsoUp c (semilinearExtend f)) : IsoUp c (semilinearExtend g) := by
  let Be := LinearEquiv.ofBijective B hB
  let Bt : S ⊗[R] L ≃ₗ[S] S ⊗[R] N := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) Be
  have key : ∀ z, A₁ (semilinearExtend f (Bt z)) = A₂ (semilinearExtend g z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul s x =>
      change A₁ (semilinearExtend f (s ⊗ₜ B x)) = _
      rw [semilinearExtend_tmul, semilinearExtend_tmul, map_smul, map_smul, h]
  refine ⟨fun z hz => Bt.injective ?_, fun w => ?_⟩
  · rw [map_smul, map_zero]
    exact hc.1 _ (h₁.1 (by rw [key, hz, map_zero, map_zero]))
  · obtain ⟨v, hv⟩ := h₁.2 (A₂ w)
    obtain ⟨y, hy⟩ := hc.2 v
    refine ⟨Bt.symm y, h₂.1 ?_⟩
    rw [← key, LinearEquiv.apply_symm_apply, hy, map_smul, map_smul, hv]
end
end
end PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
end
section

open CategoryTheory AlgebraicGeometry Function Ideal UnitarySimilitudeShimura PadicHodge

namespace PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ}
  {P : FiniteMapToProjectiveSpace f r}
theorem chartCoverNerve_proj_comp_algebraMap (a : ℕ) (i : Fin (a + 1)) :
    (ChartCoverNerve.pr P a i).comp (algebraMap R₀ (ChartCoverNerve.NerveRing P 0)) = algebraMap R₀ (ChartCoverNerve.NerveRing P a) :=
  RingHom.ext fun x => funext fun I => (P.ρ (ChartCoverNerve.im_const I i)).commutes x
variable (ha : ChartCoverNerve.Aff P)
theorem v_f (a : ℕ) : ChartCoverNerve.v ha a ≫ f = spectrumMap₂ (algebraMap R₀ (ChartCoverNerve.NerveRing P a)) := by
  obtain ⟨-, -, -, ha', h, -⟩ := _root_.PerfectRingCohomology.T.chartRingFunctoriality_holds f r P
  refine ChartNerveMaps.ext_pi _ _ _ fun I => ?_
  rw [← Category.assoc, ChartCoverNerve.v_eval, ← ChartNerveMaps.specMap_comp₉]
  exact h _ (ChartCoverNerve.im_ne I)
section
variable {W : Type} [CommRing W] (ν : R₀ →+* W ⧸ span {(p : W)}) {R : Type} [CommRing R]
  [Algebra R₀ R] (v₀ : Sp R ⟶ X)
def hT : Th p W ⥤ Type where
  obj B := {g : Sp (B.B ⧸ B.J) ⟶ X // ∃ y : (ptT ν R).obj B, spectrumMap₂ y.1 ≫ v₀ = g}
  map {B C} a := TypeCat.ofHom fun g => ⟨spectrumMap₂ a.q ≫ g.1, by
    obtain ⟨y, hy⟩ := g.2
    exact ⟨(ptT ν R).map a y, by
      change spectrumMap₂ (a.q.comp y.1) ≫ v₀ = _
      rw [ChartNerveMaps.specMap_comp₉, Category.assoc, hy]⟩⟩
  map_id B := by
    ext g
    change spectrumMap₂ (Th.Hom.q (𝟙 B)) ≫ g.1 = g.1
    rw [Th.q_id]
    simp [spectrumMap₂]
  map_comp {B C D} a b := by
    ext g
    change spectrumMap₂ (Th.Hom.q (a ≫ b)) ≫ g.1 = spectrumMap₂ b.q ≫ spectrumMap₂ a.q ≫ g.1
    rw [Th.q_comp, ChartNerveMaps.specMap_comp₉, Category.assoc]
def uT : ptT ν R ⟶ hT ν v₀ where
  app B := TypeCat.ofHom fun y => ⟨spectrumMap₂ y.1 ≫ v₀, y, rfl⟩
  naturality B C a := by
    ext y
    refine Subtype.ext ?_
    change spectrumMap₂ (a.q.comp y.1) ≫ v₀ = spectrumMap₂ a.q ≫ spectrumMap₂ y.1 ≫ v₀
    rw [ChartNerveMaps.specMap_comp₉, Category.assoc]
theorem uT_app_surjective (B : Th p W) : Surjective ((uT ν v₀).app B) := fun g => by
  obtain ⟨y, hy⟩ := g.2
  exact ⟨y, Subtype.ext hy⟩
end
section
variable {W : Type} [CommRing W] (ν : R₀ →+* W ⧸ span {(p : W)})
def resT (a : ℕ) : ptT ν (ChartCoverNerve.NerveRing P a) ⟶ cechNerveTuples (uT ν (ChartCoverNerve.v ha 0)) a where
  app B := TypeCat.ofHom fun Y => ⟨fun i => ⟨Y.1.comp (ChartCoverNerve.pr P a i), by
    rw [RingHom.comp_assoc, chartCoverNerve_proj_comp_algebraMap]; exact Y.2⟩, fun i j => Subtype.ext (by
    change spectrumMap₂ (Y.1.comp (ChartCoverNerve.pr P a i)) ≫ _ = spectrumMap₂ (Y.1.comp (ChartCoverNerve.pr P a j)) ≫ _
    rw [ChartNerveMaps.specMap_comp₉, ChartNerveMaps.specMap_comp₉, Category.assoc, Category.assoc, ChartCoverNerve.hp, ChartCoverNerve.hp])⟩
  naturality _ _ _ := rfl
theorem resT_bij (a : ℕ) (B : Th p W) : Bijective ((resT ha ν a).app B) := by
  refine ⟨fun Y₁ Y₂ h => Subtype.ext (ChartCoverNerve.inj ha Y₁.1 Y₂.1 ?_ fun i => ?_), fun t => ?_⟩
  · have e : Y₁.1.comp (ChartCoverNerve.pr P a 0) = Y₂.1.comp (ChartCoverNerve.pr P a 0) :=
      congrArg (fun z : (cechNerveTuples (uT ν (ChartCoverNerve.v ha 0)) a).obj B => (z.1 0).1) h
    have := congrArg (· ≫ ChartCoverNerve.v ha 0) (congrArg spectrumMap₂ e)
    simpa only [ChartNerveMaps.specMap_comp₉, Category.assoc, ChartCoverNerve.hp] using this
  · exact congrArg (fun z : (cechNerveTuples (uT ν (ChartCoverNerve.v ha 0)) a).obj B => (z.1 i).1) h
  · have hy : ∀ i, spectrumMap₂ (t.1 i).1 ≫ ChartCoverNerve.v ha 0 = spectrumMap₂ (t.1 0).1 ≫ ChartCoverNerve.v ha 0 := fun i =>
      congrArg Subtype.val (t.2 i 0)
    have pr_eq := ChartCoverNerve.tuple_map_comp_proj ha _ hy
    refine ⟨⟨ChartCoverNerve.Y ha _ hy, ?_⟩, Subtype.ext (funext fun i => Subtype.ext (pr_eq i))⟩
    rw [← chartCoverNerve_proj_comp_algebraMap a 0, ← RingHom.comp_assoc, pr_eq]
    exact (t.1 0).2
end
end
end PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
end
section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Function Ideal UnitarySimilitudeShimura PadicHodge

namespace PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ}
  {P : FiniteMapToProjectiveSpace f r} {ι : R₀ →+* PadicComplexIntegers₃ p} (D : ResidueFieldData ι)
section
variable {C : Type 1} [Category.{0} C] {R : Type} [CommRing R] {F : C ⥤ ModuleCat.{0} R}
theorem pullback_bijective_of_isIso {P P' : Fab C} (u : P' ⟶ P) [IsIso u] (q : ℕ) :
    Bijective (FunctorExtGroup.pb (F := F) (q := q) u) := by
  refine ⟨fun x y h => ?_, fun y => ⟨FunctorExtGroup.pb (inv u) y, ?_⟩⟩
  · have := congrArg (FunctorExtGroup.pb (inv u)) h
    simpa [FunctorExtGroup.pullback_pullback₂, FunctorExtGroup.pullback_id₂] using this
  · simp [FunctorExtGroup.pullback_pullback₂, FunctorExtGroup.pullback_id₂]
end
variable (f) in
abbrev TestObjectsToThickenings : TestObjectOverScheme ι f ⥤ Th p D.W := CategoryOfElements.π (pt ι f) ⋙ D.G
section
variable {R : Type} [CommRing R] [Algebra R₀ R] (v : Sp R ⟶ X) (hv : v ≫ f = spectrumMap₂ (algebraMap R₀ R))
include hv in
theorem fib_alg (c : TestObjectOverScheme ι f) (y : (fib ι f v).obj c) :
    y.1.comp (algebraMap R₀ R) = c.1.o.comp ι := by
  have h : spectrumMap₂ (y.1.comp (algebraMap R₀ R)) = spectrumMap₂ (c.1.o.comp ι) := by
    rw [ChartNerveMaps.specMap_comp₉, ← hv, ← Category.assoc, y.2]; exact c.2.2
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
def fibreToAffinePoints : fib ι f v ⟶ CategoryOfElements.π (pt ι f) ⋙ ptR ι R where
  app c := TypeCat.ofHom fun y => ⟨y.1, fib_alg v hv c y⟩
  naturality _ _ _ := rfl
theorem fibreToAffinePoints_isTot : IsTot (fibreToAffinePoints (ι := ι) v hv) := fun c => by
  refine ⟨?_, fun y => ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have e : y.1 = y'.1 := congrArg Subtype.val h
    obtain rfl : x = x' := Subtype.ext (y.2.symm.trans ((congrArg (fun z => spectrumMap₂ z ≫ v) e).trans y'.2))
    obtain rfl : y = y' := Subtype.ext e
    rfl
  · refine ⟨⟨⟨spectrumMap₂ y.1 ≫ v, ?_⟩, ⟨y.1, rfl⟩⟩, rfl⟩
    rw [Category.assoc, hv, ← ChartNerveMaps.specMap_comp₉, y.2]
def frobeniusPowerPoint : fib ι f v ⟶ TestObjectsToThickenings f D ⋙ ptT D.ν R :=
  fibreToAffinePoints v hv ≫ Functor.whiskerLeft (CategoryOfElements.π (pt ι f)) (D.up R)
end
variable (ha : ChartCoverNerve.Aff P) (hc : ChartCoverNerve.Cov ha ι)
def tT : (Functor.const _).obj PUnit ⟶ TestObjectsToThickenings f D ⋙ hT D.ν (ChartCoverNerve.v ha 0) where
  app c := TypeCat.ofHom fun _ => ⟨spectrumMap₂ (lam c.1 D.m) ≫ c.2.1, by
    obtain ⟨y⟩ := hc c
    refine ⟨(frobeniusPowerPoint D _ (v_f ha 0)).app c y, ?_⟩
    change spectrumMap₂ ((lam c.1 D.m).comp y.1) ≫ _ = _
    rw [ChartNerveMaps.specMap_comp₉, Category.assoc]
    exact congrArg _ y.2⟩
  naturality c c' u := by
    ext _
    refine Subtype.ext ?_
    change spectrumMap₂ (lam c'.1 D.m) ≫ c'.2.1 = spectrumMap₂ ((D.th.map u.1.f).q) ≫ spectrumMap₂ (lam c.1 D.m) ≫ c.2.1
    have e1 : spectrumMap₂ (lam c'.1 D.m) ≫ spectrumMap₂ u.1.g = spectrumMap₂ ((D.th.map u.1.f).q) ≫ spectrumMap₂ (lam c.1 D.m) :=
      (ChartNerveMaps.specMap_comp₉ _ _).symm.trans ((congrArg spectrumMap₂ (D.lam_nat u.1)).trans (ChartNerveMaps.specMap_comp₉ _ _))
    have e2 : c'.2.1 = spectrumMap₂ u.1.g ≫ c.2.1 := (congrArg Subtype.val u.2).symm
    exact (congrArg (spectrumMap₂ (lam c'.1 D.m) ≫ ·) e2).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c.2.1) e1).trans (Category.assoc _ _ _)))
theorem tT_e : ChartCoverNerve.u0 ha ι ≫ tT D ha hc = frobeniusPowerPoint D _ (v_f ha 0) ≫ (TestObjectsToThickenings f D).whiskerLeft (uT D.ν (ChartCoverNerve.v ha 0)) := by
  ext c y
  refine Subtype.ext ?_
  change spectrumMap₂ (lam c.1 D.m) ≫ c.2.1 = spectrumMap₂ ((lam c.1 D.m).comp y.1) ≫ _
  rw [ChartNerveMaps.specMap_comp₉, Category.assoc]
  exact congrArg _ y.2.symm
abbrev rT : Res (Th p D.W) := nerve (uT D.ν (ChartCoverNerve.v ha 0)) (uT_app_surjective D.ν _)
abbrev rO : Res (TestObjectOverScheme ι f) := ChartCoverNerve.nerveY ha ι hc
def φT : Res.Hom (rO ha hc) ((rT D ha).wh (TestObjectsToThickenings f D)) :=
  nerveResolutionHom Φ₀ (uT D.ν (ChartCoverNerve.v ha 0)) (uT_app_surjective D.ν _) (ChartCoverNerve.u0 ha ι) (ChartCoverNerve.surj ha ι hc) (TestObjectsToThickenings f D)
    (frobeniusPowerPoint D _ (v_f ha 0)) (tT D ha hc) (tT_e D ha hc)
abbrev aP (n : ℕ) : (ab D.W).obj (TestObjectsToThickenings f D ⋙ ThickeningModPowModule p D.W n) ⟶ (ab (AmaxRing p)).obj (onE (pt ι f) (AmaxModPowFunctor p n)) :=
  Functor.whiskerLeft (CategoryOfElements.π (pt ι f)) (D.a n)
theorem aP_semi (n : ℕ) : Semi (algebraMap D.W (AmaxRing p)) (aP (f := f) D n) := (D.a_semi n).wh _
def changeCategoryCoupleHom (n : ℕ) : Couple.Hom (algebraMap D.W (AmaxRing p)) ((rT D ha).resolutionCouple (ThickeningModPowModule p D.W n))
    ((rO ha hc).resolutionCouple (onE (pt ι f) (AmaxModPowFunctor p n))) :=
  (((rT D ha).resolutionCoupleRestrict (TestObjectsToThickenings f D) (ThickeningModPowModule p D.W n)).comp ((φT D ha hc).resolutionCouplePullback (TestObjectsToThickenings f D ⋙ ThickeningModPowModule p D.W n))).comp
    ((rO ha hc).resolutionCoupleMapSemilinear (aP D n) (aP_semi D n))
theorem changeCategoryCoupleHom_f (n q a : ℕ) (x) : (changeCategoryCoupleHom D ha hc n).f q a x =
    FunctorExtGroup.semilinearMap₂ (aP D n) (aP_semi D n) (FunctorExtGroup.pb ((φT D ha hc).x a) (FunctorExtGroup.res (TestObjectsToThickenings f D) x)) := rfl
theorem changeCategoryCoupleHom_e (n q : ℕ) (x) : (changeCategoryCoupleHom D ha hc n).e q 0 x =
    cmp (TestObjectsToThickenings f D) (FreeAbelianFunctor.map (tT D ha hc)) (aP D n) (aP_semi D n) q x := rfl
end
end PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
end
section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Function Ideal UnitarySimilitudeShimura PadicHodge

namespace PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
noncomputable section
section
variable {C C' C'' : Type 1} [Category.{0} C] [Category.{0} C'] [Category.{0} C'']
  {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} (G : C' ⥤ C) (π : C'' ⥤ C')
  {P P₁ : Fab C} {P' : Fab C'} {P'' P₁'' : Fab C''} {F : C ⥤ ModuleCat.{0} R}
  {F' : C' ⥤ ModuleCat.{0} R'}
theorem pb_res_cmp_pb_eq_pb_mapS (e : P' ⟶ G ⋙ P) (a : (ab R).obj (G ⋙ F) ⟶ (ab R').obj F') (h : Semi σ a)
    (u : P ⟶ P₁) (η : P'' ⟶ π ⋙ P') (w : P'' ⟶ P₁'') (φ : P₁'' ⟶ (π ⋙ G) ⋙ P₁)
    (hk : η ≫ Functor.whiskerLeft π e ≫ Functor.whiskerLeft (π ⋙ G) u = w ≫ φ) (q : ℕ)
    (x : FunctorExtGroup P₁ F q) :
    FunctorExtGroup.pb η (FunctorExtGroup.res π (cmp G e a h q (FunctorExtGroup.pb u x))) =
      FunctorExtGroup.pb w (FunctorExtGroup.semilinearMap₂ (F := π ⋙ G ⋙ F) (F' := π ⋙ F') (Functor.whiskerLeft π a) (h.wh π)
        (FunctorExtGroup.pb (F := π ⋙ G ⋙ F) φ (FunctorExtGroup.res (π ⋙ G) x))) := by
  change FunctorExtGroup.pb η (FunctorExtGroup.res π (FunctorExtGroup.semilinearMap₂ a h (FunctorExtGroup.pb e (FunctorExtGroup.res G (FunctorExtGroup.pb u x))))) = _
  have e₁ : FunctorExtGroup.res π (FunctorExtGroup.res G x) = FunctorExtGroup.res (π ⋙ G) x := ((resComp C C' C'' G π P₁ R F q x).1).symm
  rw [FunctorExtGroup.res_pullback G, FunctorExtGroup.pullback_pullback₂, FunctorExtGroup.res_semilinearMap, FunctorExtGroup.res_pullback π, e₁]
  refine (FunctorExtGroup.mapSemilinear_precomp (F := π ⋙ G ⋙ F) (F' := π ⋙ F') (Functor.whiskerLeft π a) (h.wh π) _ _ _).symm.trans
    (Eq.trans ?_ (FunctorExtGroup.mapSemilinear_precomp (F := π ⋙ G ⋙ F) (F' := π ⋙ F') (Functor.whiskerLeft π a) (h.wh π) _ _ _))
  refine congrArg _ ?_
  exact (FunctorExtGroup.pullback_pullback₂ (F := π ⋙ G ⋙ F) _ _ _).trans ((congrArg (fun z => FunctorExtGroup.pb (F := π ⋙ G ⋙ F) z
    (FunctorExtGroup.res (π ⋙ G) x)) hk).trans (FunctorExtGroup.pullback_pullback₂ (F := π ⋙ G ⋙ F) _ _ _).symm)
end
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ}
  {P : FiniteMapToProjectiveSpace f r} {ι : R₀ →+* PadicComplexIntegers₃ p} (D : ResidueFieldData ι) (ha : ChartCoverNerve.Aff P) (hc : ChartCoverNerve.Cov ha ι)
instance {W : Type} [CommRing W] (ν : R₀ →+* W ⧸ span {(p : W)}) (a : ℕ) : IsIso (resT ha ν a) := by
  have : ∀ c, IsIso ((resT ha ν a).app c) := fun c => (isIso_iff_bijective _).2 (resT_bij ha ν a c)
  exact NatIso.isIso_of_isIso_app _
theorem key_a (a : ℕ) : fibreToAffinePoints (ι := ι) (ChartCoverNerve.v ha a) (v_f ha a) ≫
    Functor.whiskerLeft (CategoryOfElements.π (pt ι f)) (D.up (ChartCoverNerve.NerveRing P a)) ≫
      Functor.whiskerLeft (TestObjectsToThickenings f D) (resT ha D.ν a) =
    ChartCoverNerve.res ha ι a ≫ cechNerveMap (uT D.ν (ChartCoverNerve.v ha 0)) (ChartCoverNerve.u0 ha ι) (TestObjectsToThickenings f D) (frobeniusPowerPoint D _ (v_f ha 0))
      (tT D ha hc) (tT_e D ha hc) a := by
  ext c Y
  rfl
theorem A_iso {c : AmaxRing p} (hL : ∀ a n q, IsoUp c (semilinearExtend (cmp D.G (P := FreeAbelianFunctor.obj (ptT D.ν (ChartCoverNerve.NerveRing P a)))
    (P' := FreeAbelianFunctor.obj (ptR ι (ChartCoverNerve.NerveRing P a))) (FreeAbelianFunctor.map (D.up _)) (D.a n) (D.a_semi n) q))) (n q a : ℕ) :
    IsoUp c (semilinearExtend ((changeCategoryCoupleHom D ha hc n).f q a)) := by
  refine isoUp_tr (FunctorExtGroup.pb (FreeAbelianFunctor.map (resT ha D.ν a))) (pullback_bijective_of_isIso _ _)
    (FunctorExtGroup.sl (fibreToAffinePoints (ι := ι) (ChartCoverNerve.v ha a) (v_f ha a)) (PerfectTestObject.pf p ⋙ AmaxModPowFunctor p n) q)
    (FunctorExtGroup.pb (FreeAbelianFunctor.map (ChartCoverNerve.res ha ι a))) (FunctorExtGroup.sl_bij _ (fibreToAffinePoints_isTot _ _) _ _) (pullback_bijective_of_isIso _ _) (fun x => ?_)
    (hL a n q)
  refine pb_res_cmp_pb_eq_pb_mapS D.G (CategoryOfElements.π (pt ι f)) _ _ _ _ _ _ _ ?_ q x
  have := congrArg FreeAbelianFunctor.map (key_a D ha hc a)
  rw [FreeAbelianFunctor.map_comp, FreeAbelianFunctor.map_comp, FreeAbelianFunctor.map_comp] at this
  exact this
theorem E_iso [Module.Flat D.W (AmaxRing p)] {c : AmaxRing p} (hL : ∀ a n q, IsoUp c (semilinearExtend (cmp D.G
    (P := FreeAbelianFunctor.obj (ptT D.ν (ChartCoverNerve.NerveRing P a))) (P' := FreeAbelianFunctor.obj (ptR ι (ChartCoverNerve.NerveRing P a))) (FreeAbelianFunctor.map (D.up _)) (D.a n)
    (D.a_semi n) q))) (n q : ℕ) : IsoUp (c ^ ((q + 1) * (q + 2)))
    (semilinearExtend (cmp (TestObjectsToThickenings f D) (P := FreeAbelianFunctor.obj (hT D.ν (ChartCoverNerve.v ha 0))) (P' := ZZ (TestObjectOverScheme ι f)) (FreeAbelianFunctor.map (tT D ha hc))
      (aP D n) (aP_semi D n) q)) :=
  Couple.Hom.fl (changeCategoryCoupleHom D ha hc n).ext (fun q a => (isoUpS_iff _ _).2 (A_iso D ha hc hL n q a)) q 0
end
end PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
end
section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Function Ideal UnitarySimilitudeShimura PadicHodge

namespace PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
noncomputable section
section
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {R : Type} [CommRing R]
  (G : C' ⥤ C) (S : C' ⥤ C') (τ : S ⋙ G ⟶ G) {P : Fab C} {F : C ⥤ ModuleCat.{0} R} {E : Fab C'}
  (ψ : ZZ C' ⟶ G ⋙ P) (a : G ⋙ (ab R).obj F ⟶ E) (e : S ⋙ E ⟶ E)
theorem pull_inv (h₁ : tw τ ((ab R).obj F) ≫ a = Functor.whiskerLeft S a ≫ e)
    (h₂ : (Functor.whiskerLeft S ψ : ZZ C' ⟶ _) ≫ tw τ P = ψ) (q : ℕ) (x : FunctorExtGroup P F q) :
    pull S e q (((Ext.mk₀ ψ).comp (extWhiskerHom G x) (zero_add q)).comp (Ext.mk₀ a) (add_zero q)) =
      ((Ext.mk₀ ψ).comp (extWhiskerHom G x) (zero_add q)).comp (Ext.mk₀ a) (add_zero q) := by
  have hn := ext_nat τ q (P := P) (E := (ab R).obj F) x
  have hr : extWhiskerHom S (extWhiskerHom G x) = extWhiskerHom (S ⋙ G) x := (extRestrict_comp G S q P x).symm
  rw [pull_eq, extWhiskerHom_comp, extWhiskerHom_comp, extWhiskerHom_mk_zero, extWhiskerHom_mk_zero, hr, post_post, ← h₁]
  refine (post_post _ _ _).symm.trans (congrArg (Ext.comp · (Ext.mk₀ a) (add_zero q)) ?_)
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
  refine (congrArg (Ext.comp (Ext.mk₀ (Functor.whiskerLeft S ψ)) · (zero_add q)) hn).trans ?_
  exact (Ext.mk₀_comp_mk₀_assoc (Functor.whiskerLeft S ψ) (tw τ P) (extWhiskerHom G x)).trans
    (congrArg (fun z => (Ext.mk₀ z).comp (extWhiskerHom G x) (zero_add q)) h₂)
end
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ}
  {P : FiniteMapToProjectiveSpace f r} {ι : R₀ →+* PadicComplexIntegers₃ p} (D : ResidueFieldData ι) (g : Fix ι)
theorem tw_map (c : Pf p) (x : D.W) :
    WittVector.map (c.tw g).s (WittVector.map D.κ x) = WittVector.map c.s (WittVector.map D.κ x) :=
  WittVector.ext fun n => by
    simp only [WittVector.map_coeff]
    change c.s (opaqueCopy (σF g) (D.κ _)) = _
    rw [opaqueCopy_eq, D.fix g g.2]
    exact congrArg c.s (WittVector.map_coeff D.κ x n).symm
theorem tw_ω (c : Pf p) (x : D.W) : (algebraMap (AmaxRing p) c.M (D.ω₀ x) : c.M) =
    (algebraMap (AmaxRing p) (c.tw g).M (D.ω₀ x) : (c.tw g).M) := by
  refine (mM_algebraMap_eq_algebraMap_map c.perfectStructureMap.f c.perfectStructureMap.tI (WittVector.map D.κ x)).trans ?_
  refine Eq.trans (congrArg (algebraMap (WittVector p c.T) c.M) (tw_map D g c x).symm) ?_
  exact (mM_algebraMap_eq_algebraMap_map (c.tw g).perfectStructureMap.f (c.tw g).perfectStructureMap.tI (WittVector.map D.κ x)).symm
def τT : twE ι f g ⋙ TestObjectsToThickenings f D ⟶ TestObjectsToThickenings f D where
  app c := ⟨RingHom.id c.1.toPf.M, RingHom.ext fun x => (tw_ω D g c.1.toPf x).symm, fun _ h => h⟩
  naturality _ _ _ := Th.Hom.ext (RingHom.ext fun _ => rfl)
set_option maxHeartbeats 1000000 in
theorem wittToAmaxModP_twist (B : Pf p) (g : Γ p) (m : ℕ) (x : WittVector p B.T) :
    (wittToAmaxModP (B.tw g) m x : B.M ⧸ span {(p : B.M)}) = wittToAmaxModP B m x := rfl
set_option maxHeartbeats 1000000 in
theorem lam_tw' (c : PerfectTestObject p) (g : Γ p) (m : ℕ) (a : c.A) :
    (lam (c.tw g) m a : c.M ⧸ span {(p : c.M)}) = lam c m a := by
  obtain ⟨x, rfl⟩ := c.surj a
  exact (lam_θ (c.tw g) m x).trans ((wittToAmaxModP_twist c.toPf g m x).trans (lam_θ c m x).symm)
set_option maxHeartbeats 1000000 in
theorem τq (c : TestObjectOverScheme ι f) (y : c.1.M ⧸ span {(p : c.1.M)}) : ((τT (f := f) D g).app c).q y = y := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rfl
theorem lam_tw (c : TestObjectOverScheme ι f) (a : c.1.A) :
    ((τT (f := f) D g).app c).q (lam (c.1.tw g) D.m a) = lam c.1 D.m a :=
  (τq D g c _).trans (lam_tw' c.1 g D.m a)
variable (ha : ChartCoverNerve.Aff P) (hc : ChartCoverNerve.Cov ha ι)
theorem tT_tw : Functor.whiskerLeft (twE ι f g) (tT D ha hc) ≫
    Functor.whiskerRight (τT (f := f) D g) (hT D.ν (ChartCoverNerve.v ha 0)) = tT D ha hc := by
  ext c _
  refine Subtype.ext ?_
  change spectrumMap₂ ((τT (f := f) D g).app c).q ≫ spectrumMap₂ (lam (c.1.tw g) D.m) ≫ c.2.1 = spectrumMap₂ (lam c.1 D.m) ≫ c.2.1
  have e : spectrumMap₂ ((τT (f := f) D g).app c).q ≫ spectrumMap₂ (lam (c.1.tw g) D.m) = spectrumMap₂ (lam c.1 D.m) :=
    (ChartNerveMaps.specMap_comp₉ _ _).symm.trans (congrArg spectrumMap₂ (RingHom.ext (lam_tw D g c)))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c.2.1) e)
end
end PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
end
section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Function Ideal UnitarySimilitudeShimura PadicHodge

namespace PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ}
  {P : FiniteMapToProjectiveSpace f r} {ι : R₀ →+* PadicComplexIntegers₃ p} (D : ResidueFieldData ι) (g : Fix ι)
variable (ha : ChartCoverNerve.Aff P) (hc : ChartCoverNerve.Cov ha ι)
set_option maxHeartbeats 1000000 in
theorem τQ (c : TestObjectOverScheme ι f) (n : ℕ) (y : c.1.toPf.AmaxModPow n) : ((τT (f := f) D g).app c).Q n y = y := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rfl
set_option maxHeartbeats 1000000 in
theorem h₁T (n : ℕ) : tw (τT (f := f) D g) ((ab D.W).obj (ThickeningModPowModule p D.W n)) ≫ aP D n =
    Functor.whiskerLeft (twE ι f g) (aP D n) ≫ AmaxModPowCohomology.e ι f g n := by
  refine NatTrans.ext (funext fun c => AddCommGrpCat.ext fun y => ?_)
  refine ULift.ext _ _ ?_
  exact τQ D g c n y.down
set_option maxHeartbeats 2000000 in
theorem act_cmp (n i : ℕ) (x : FunctorExtGroup (FreeAbelianFunctor.obj (hT D.ν (ChartCoverNerve.v ha 0))) (ThickeningModPowModule p D.W n) i) :
    AmaxModPowCohomology.act ι f g i n (cmp (TestObjectsToThickenings f D) (P := FreeAbelianFunctor.obj (hT D.ν (ChartCoverNerve.v ha 0))) (P' := ZZ (TestObjectOverScheme ι f))
      (FreeAbelianFunctor.map (tT D ha hc)) (aP D n) (aP_semi D n) i x) =
    cmp (TestObjectsToThickenings f D) (P := FreeAbelianFunctor.obj (hT D.ν (ChartCoverNerve.v ha 0))) (P' := ZZ (TestObjectOverScheme ι f))
      (FreeAbelianFunctor.map (tT D ha hc)) (aP D n) (aP_semi D n) i x := by
  let ψ : ZZ (TestObjectOverScheme ι f) ⟶ TestObjectsToThickenings f D ⋙ FreeAbelianFunctor.obj (hT D.ν (ChartCoverNerve.v ha 0)) := FreeAbelianFunctor.map (tT D ha hc)
  have h₂ : (Functor.whiskerLeft (twE ι f g) ψ : ZZ (TestObjectOverScheme ι f) ⟶ _) ≫
      tw (τT (f := f) D g) (FreeAbelianFunctor.obj (hT D.ν (ChartCoverNerve.v ha 0))) = ψ := by
    have := congrArg FreeAbelianFunctor.map (tT_tw D g ha hc)
    rw [FreeAbelianFunctor.map_comp] at this
    exact this
  exact pull_inv (TestObjectsToThickenings f D) (twE ι f g) (τT D g) (P := FreeAbelianFunctor.obj (hT D.ν (ChartCoverNerve.v ha 0))) (F := ThickeningModPowModule p D.W n)
    (E := (ab (AmaxRing p)).obj (onE (pt ι f) (AmaxModPowFunctor p n))) ψ (aP D n) (AmaxModPowCohomology.e ι f g n)
    (h₁T D g n) h₂ i x
end
end PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
end
section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Function Ideal UnitarySimilitudeShimura PadicHodge

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace CrystallineGluing
variable {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ} {P : FiniteMapToProjectiveSpace f r}
theorem UJ_im_const_eq_U (k : Fin (r + 1)) : P.ChartIntersection (ChartCoverNerve.im fun _ : Fin 1 => k) = P.U k := by
  have : ChartCoverNerve.im (fun _ : Fin 1 => k) = {k} := by
    ext x; simp [ChartCoverNerve.im]
  rw [FiniteMapToProjectiveSpace.ChartIntersection, this, Finset.inf_singleton]
theorem cov_of_aff (ha : ChartCoverNerve.Aff P) (ι : R₀ →+* PadicComplexIntegers₃ p) : ChartCoverNerve.Cov ha ι := fun c => by
  obtain ⟨n, e, k, he, hk⟩ := (PerfectTestObject.genA (c := c.1)).cov' X c.2.1 (Fin (r + 1)) P.U (fun q _ => by
    have : c.2.1 q ∈ (⨆ j, P.U j) := by rw [P.cov]; trivial
    exact TopologicalSpace.Opens.mem_iSup.1 this)
  have hy : ∀ j, ∃ φ : P.W (ChartCoverNerve.im fun _ : Fin 1 => k j) →+* c.1.A ⧸ span {1 - e j},
      spectrumMap₂ φ ≫ (ha _ (ChartCoverNerve.im_ne _)).fromSpec = spectrumMap₂ (ChartNerveMaps.q (e j)) ≫ c.2.1 := fun j => by
    refine ChartNerveMaps.lift _ _ ?_
    obtain ⟨y, hy⟩ := hk j (CommRingCat.of (c.1.A ⧸ span {1 - e j})) (CommRingCat.ofHom (ChartNerveMaps.q (e j)))
      (by
        change IsUnit (ChartNerveMaps.q (e j) (e j))
        rw [ChartNerveMaps.q_e]; exact isUnit_one)
    refine (congrArg (fun z => Set.range z) (congrArg (fun z : Sp (c.1.A ⧸ span {1 - e j}) ⟶ X => (z : _ → _)) hy.symm)).le.trans ?_
    refine (ChartNerveMaps.range_comp_le _ _).trans ?_
    rw [UJ_im_const_eq_U, Scheme.Opens.range_ι]
  choose φ hφ using hy
  let Φ := RingEquiv.ofBijective _ (ChartNerveMaps.pi_bij he)
  let Y : ChartCoverNerve.NerveRing P 0 →+* c.1.A := (Φ.symm : _ →+* c.1.A).comp
    (RingHom.pi fun j => (φ j).comp (Pi.evalRingHom (fun I : Fin 1 → Fin (r + 1) => P.W (ChartCoverNerve.im I)) fun _ => k j))
  have qY : ∀ j, (ChartNerveMaps.q (e j)).comp Y =
      (φ j).comp (Pi.evalRingHom (fun I : Fin 1 → Fin (r + 1) => P.W (ChartCoverNerve.im I)) fun _ => k j) :=
    fun j => RingHom.ext fun a => congrFun (RingEquiv.apply_symm_apply Φ _) j
  refine ⟨⟨Y, ChartNerveMaps.hom_ext he _ _ fun j => ?_⟩⟩
  rw [← Category.assoc, ← ChartNerveMaps.specMap_comp₉, qY, ChartNerveMaps.specMap_comp₉, Category.assoc, ChartCoverNerve.v_eval]
  exact hφ j
section
variable {C : Type 1} [Category.{0} C] {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'}
  {Q : Fab C} {F₁ F₂ : C ⥤ ModuleCat.{0} R} {F₁' F₂' : C ⥤ ModuleCat.{0} R'}
theorem functorExtGroup_map_mapSemilinear (v : F₁ ⟶ F₂) (u : F₁' ⟶ F₂') (a₁ : (ab R).obj F₁ ⟶ (ab R').obj F₁')
    (a₂ : (ab R).obj F₂ ⟶ (ab R').obj F₂') (h₁ : Semi σ a₁) (h₂ : Semi σ a₂)
    (e : a₁ ≫ (ab R').map u = (ab R).map v ≫ a₂) {q : ℕ} (x : FunctorExtGroup Q F₁ q) :
    FunctorExtGroup.map u (FunctorExtGroup.semilinearMap₂ a₁ h₁ x) = FunctorExtGroup.semilinearMap₂ a₂ h₂ (FunctorExtGroup.map v x) :=
  (post_post x a₁ ((ab R').map u)).trans
    ((congrArg (fun z => Ext.comp x (Ext.mk₀ z) (add_zero q)) e).trans
      (post_post x ((ab R).map v) a₂).symm)
theorem functorExtGroup_smul_eq_zero₂ (r : R) (h : ∀ c (x : F₁.obj c), r • x = 0) {q : ℕ} (x : FunctorExtGroup Q F₁ q) : r • x = 0 := by
  have e : r • 𝟙 F₁ = (0 : R) • 𝟙 F₁ := by
    rw [zero_smul]
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun y => ?_))
    exact h c y
  rw [FunctorExtGroup.smul_def, e, ← FunctorExtGroup.smul_def, zero_smul]
end
variable {ι : R₀ →+* PadicComplexIntegers₃ p} (D : ResidueFieldData ι)
theorem on_kill (n : ℕ) (B : Th p D.W) (x : (ThickeningModPowModule p D.W n).obj B) : (p : D.W) ^ n • x = 0 := by
  change (B.pr n) (B.ω ((p : D.W) ^ n)) * (show B.Q n from x) = 0
  rw [map_pow, map_natCast, map_pow, map_natCast,
    show ((p : B.Q n) ^ n) = B.pr n ((p : B.B) ^ n) by rw [map_pow, map_natCast],
    show B.pr n ((p : B.B) ^ n) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _),
    zero_mul]
variable (ha : ChartCoverNerve.Aff P) (hc : ChartCoverNerve.Cov ha ι) (i : ℕ)
abbrev βT (n : ℕ) : FunctorExtGroup (FreeAbelianFunctor.obj (hT D.ν (ChartCoverNerve.v ha 0))) (ThickeningModPowModule p D.W n) i →ₛₗ[algebraMap D.W (AmaxRing p)]
    AmaxModPowCohomology ι f i n :=
  cmp (TestObjectsToThickenings f D) (P := FreeAbelianFunctor.obj (hT D.ν (ChartCoverNerve.v ha 0))) (P' := ZZ (TestObjectOverScheme ι f)) (FreeAbelianFunctor.map (tT D ha hc)) (aP D n)
    (aP_semi D n) i
theorem βT_r (n m : ℕ) (h : m ≤ n) (x) : AmaxModPowCohomology.r ι f i h (βT D ha hc i n x) =
    βT D ha hc i m (FunctorExtGroup.map (ThickeningModPowModule.r h) x) := by
  have e : aP (f := f) D n ≫ (ab (AmaxRing p)).map (Functor.whiskerLeft _ (Functor.whiskerLeft _ (AmaxModPowFunctor.r h))) =
      (ab D.W).map (Functor.whiskerLeft (TestObjectsToThickenings f D) (ThickeningModPowModule.r h)) ≫ aP D m := by
    refine NatTrans.ext (funext fun c => AddCommGrpCat.ext fun y => ULift.ext _ _ ?_)
    obtain ⟨y⟩ := y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl
  refine (functorExtGroup_map_mapSemilinear (Functor.whiskerLeft (TestObjectsToThickenings f D) (ThickeningModPowModule.r h)) _ (aP D n) (aP D m) (aP_semi D n)
    (aP_semi D m) e _).trans (congrArg (FunctorExtGroup.semilinearMap₂ (aP D m) (aP_semi D m)) ?_)
  refine (FunctorExtGroup.map_pre _ _ _ _).trans (congrArg (FunctorExtGroup.pb _) (FunctorExtGroup.res_map _ _ _).symm)
end CrystallineGluing
open CrystallineGluing in
theorem glob : T.Glob p := fun g1 rs fr loc {R₀} _ ι X f d hb sp i => by
  obtain ⟨r, P, hP⟩ := g1 f d sp
  obtain ⟨D⟩ := rs ι hb
  obtain ⟨hdom, hfree⟩ := fr
  obtain ⟨hflat, J, e, he⟩ := hfree ι D
  obtain ⟨c, hc0, hc⟩ := loc ι D d
  have ha : ChartCoverNerve.Aff P := ChartCoverNerve.aff_of _root_.PerfectRingCohomology.T.chartRingFunctoriality_holds P
  have hCh := ChartCoverNerve.nerveCharted_holds _root_.PerfectRingCohomology.T.chartRingFunctoriality_holds f r d P hP
  have hCov : ChartCoverNerve.Cov ha ι := cov_of_aff ha ι
  have hL : ∀ a n q, IsoUp c (semilinearExtend (cmp D.G (P := FreeAbelianFunctor.obj (ptT D.ν (ChartCoverNerve.NerveRing P a)))
      (P' := FreeAbelianFunctor.obj (ptR ι (ChartCoverNerve.NerveRing P a))) (FreeAbelianFunctor.map (D.up _)) (D.a n) (D.a_semi n) q)) := fun a n q => by
    obtain ⟨T, hT⟩ := chart_pi (R₀ := R₀) (d := d) (S := fun I : Fin (a + 1) → Fin (r + 1) => P.W (ChartCoverNerve.im I)) (hCh a)
    exact hc (ChartCoverNerve.NerveRing P a) T hT n q
  refine ⟨(c ^ ((i + 1) * (i + 2))) ^ 2, pow_ne_zero _ (pow_ne_zero _ hc0), fun x hx => ?_⟩
  obtain ⟨y, hy, hs⟩ := limit (W := D.W) (Λ := AmaxRing p)
    (H := fun n => FunctorExtGroup (FreeAbelianFunctor.obj (hT D.ν (ChartCoverNerve.v ha 0))) (ThickeningModPowModule p D.W n) i) (M := fun n => AmaxModPowCohomology ι f i n)
    (fun h => FunctorExtGroup.map (ThickeningModPowModule.r h)) (fun h => AmaxModPowCohomology.r ι f i h) (fun n => βT D ha hCov i n)
    (fun n m h x => βT_r D ha hCov i n m h x) e
    (fun n => he _ n fun x => functorExtGroup_smul_eq_zero₂ _ (on_kill D n) x) (c ^ ((i + 1) * (i + 2)))
    (fun n => E_iso D ha hCov hL n i) x hx
  refine ⟨J, e, fun j n => βT D ha hCov i n (y j n), fun j n m h => ?_, fun j n g => ?_, hs⟩
  · rw [βT_r, hy]
  · exact act_cmp D g ha hCov n i _
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
