import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.StandardCorank.KernelSize
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RowFunctor
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Inverse.KoszulHomology.Depth
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Roof.Rows

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Standard

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational CochainComplex HomologicalComplex Transport.Frame Robustness.Ranks
open RamanujanBound.Descent (cone coneCongr nine)
open Language.Thick (coh)
open scoped ENNReal Pointwise

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  [Ring R] [BigLength R] {K L N K' L' : GradedComplex 𝒜 R} {T U : Set G} {e : ℝ≥0∞} {V : Ordinary 𝒜} {n : ℕ}

local notation "𝐪" => HomotopyCategory.quotient _ (ComplexShape.up ℤ)

def hom (K : GradedComplex 𝒜 R) (c : G) (j : ℤ) : ℝ≥0∞ := elen ((K.homology j).obj c)

theorem hom_eq (K : GradedComplex 𝒜 R) (c j) : hom K c j = elen ((PartCohomology 𝒜 R c j).obj K) := (objectLength_congr ((Serre.homologyIso (GrMod.eval 𝒜 _ c) j).app K)).symm

abbrev Tri (K L N : GradedComplex 𝒜 R) : Prop := IsExt ((𝐪).obj K) ((𝐪).obj L) ((𝐪).obj N)

theorem isTri_cone (f : K ⟶ L) : IsTri ((𝐪).map f) ((𝐪).map (mappingCone.inr f)) := ⟨_, HomotopyCategory.mappingCone_triangleh_distinguished f⟩

theorem exact_eq {T : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (h : T.Exact) (c) : erank (T.f.app c) + erank (T.g.app c) = elen (T.X₂.obj c) := by
  simpa [elength_zero ((ShortComplex.exact_iff_isZero_homology _).1 ((GrMod.exact_iff _).1 h c))] using! imageLength_add_elen_homology (T.map (GrMod.eval 𝒜 _ c))

theorem Tri.le (t : Tri K L N) (c j) : hom L c j ≤ hom K c j + hom N c j ∧ hom K c j ≤ hom N c (j - 1) + hom L c j ∧ hom N c j ≤ hom L c j + hom K c (j + 1) := by
  obtain ⟨_, _, _, t⟩ := t
  have k {T : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (h : T.Exact) := (exact_eq h c).ge.trans (add_le_add (imageLength_le_src _) (imageLength_le_tgt _))
  have e (K : GradedComplex 𝒜 R) j : hom K c j = _ := (objectLength_congr ((GrMod.eval 𝒜 _ c).mapIso ((HomotopyCategory.homologyFunctorFactors _ _ j).app K))).symm
  let H := HomotopyCategory.homologyFunctor (GrMod 𝒜 (ModuleCat.{0} R)) (.up ℤ) 0
  simp only [e]
  exact ⟨k (H.homologySequence_exact₂ _ t j), k (H.homologySequence_exact₁ _ t (j - 1) j (by simp)), k (H.homologySequence_exact₃ _ t j _ rfl)⟩

theorem Tri.product (t : Tri K L N) (V : Ordinary 𝒜) : Tri ((V.operation 𝔸 R).F.obj K) ((V.operation 𝔸 R).F.obj L) ((V.operation 𝔸 R).F.obj N) := by
  induction V generalizing K L N with
  | nil => exact t
  | cons x V ih =>
    let τ := (onModules 𝒜 R).map x.hom
    have k {K L : GradedComplex 𝒜 R} (e : (𝐪).obj K ≅ (𝐪).obj L) : (𝐪).obj ((naturalConeFunctor τ).obj K) ≅ (𝐪).obj ((naturalConeFunctor τ).obj L) :=
      let i A := (((onModules 𝒜 R).obj A).mapHomotopyCategory _).mapIso e
      (isTri_cone ((τ.mapHomologicalComplex _).app K)).coneIso.symm ≪≫ (coneCongr (i _) (i _) ((τ.mapHomotopyCategory _).naturality e.hom).symm).symm ≪≫
        (isTri_cone ((τ.mapHomologicalComplex _).app L)).coneIso
    obtain ⟨_, _, _, t⟩ := t
    obtain ⟨S, s, ⟨i⟩⟩ := (HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit _).1 t
    have : Tri ((naturalConeFunctor τ).obj S.X₁) ((naturalConeFunctor τ).obj S.X₂) ((naturalConeFunctor τ).obj S.X₃) := ⟨_, _, _, (HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit _).2
      ⟨_, fun n => (Splits.cone τ (fun n => ⟨s n⟩) n).some, ⟨.refl _⟩⟩⟩
    exact ih (this.of_iso (k (Pretriangulated.Triangle.π₁.mapIso i.symm)) (k (Pretriangulated.Triangle.π₂.mapIso i.symm)) (k (Pretriangulated.Triangle.π₃.mapIso i.symm)))

variable (U e) in
def Small (N : GradedComplex 𝒜 R) : Prop := ∀ c ∈ U, ∀ j, hom N c j ≤ e

theorem Tri.small {e'} (t : Tri K L N) (k : Small U e K) (l : Small U e' L) : Small U (e' + e) N := fun c m j => (t.le c j).2.2.trans (add_le_add (l c m _) (k c m _))

theorem small_product (v : V.IsIn T) (w : Narrow V n) (s : Small (U + V.length • T) e N) : Small U ((2 * n) ^ V.length * e) ((V.operation 𝔸 R).F.obj N) := by
  induction V generalizing N e with
  | nil => simpa using! s
  | cons x V ih =>
    obtain ⟨⟨t, v⟩, size, w⟩ := And.intro (List.forall_mem_cons.1 v) (List.forall_mem_cons.1 w)
    rw [List.length_cons, succ_nsmul, ← add_assoc] at s
    have k {A : Mat_ (Deg 𝒜)} (t : ∀ i, (A.X i).g ∈ T) : Small (U + V.length • T) (Fintype.card A.ι * e) ((onComplex N).obj A) := fun c m j => by
      rw [hom_eq, ← nsmul_eq_mul]
      refine ((objectLength_congr (matSum (onComplex N ⋙ PartCohomology 𝒜 R c j) A)).trans (objectLength_biproduct _)).trans_le (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_)
      exact ((objectLength_congr ((PartCohomology 𝒜 R c j).mapIso (onComplexIso N _))).trans (hom_eq N (c + (A.X i).g) j).symm).trans_le (s _ (Set.add_mem_add m (t i)) j)
    rw [List.length_cons, pow_succ, mul_assoc]
    exact ih v w fun c m j => (Tri.small (isTri_cone ((onComplex N).map x.hom)).isExt (k t.1) (k t.2) c m j).trans (by grw [size.1, size.2, two_mul, add_mul])

theorem saturated_product (s : ∀ c, 𝔸.Saturated K c) (V : Ordinary 𝒜) : ∀ c, 𝔸.Saturated ((V.operation 𝔸 R).F.obj K) c := by
  induction V generalizing K with
  | nil => exact s
  | cons x V ih =>
    suffices ∀ A c, 𝔸.Saturated ((onComplex K).obj A) c from ih fun c => Infinity.True.Inverse.Down.saturated_cone ((onComplex K).map x.hom) (this _ c) (this _ c)
    intro A c j
    let τ := Functor.whiskerLeft (onComplex K) (𝔸.toH R c j)
    let E i := (Mat_.embedding _).obj (A.X i)
    have this i : IsIso (τ.app (E i)) := (𝔸.saturated_twist.2 (s _)).of_iso (onComplexIso K _).symm j
    suffices e : τ.app (⨁ E) = (Functor.mapBiproduct _ E ≪≫ biproduct.mapIso (fun i => asIso (τ.app (E i))) ≪≫ (Functor.mapBiproduct _ E).symm).hom from
      (NatTrans.isIso_app_iff_of_iso τ A.isoBiproductEmbedding).2 (e ▸ Iso.isIso_hom _)
    rw [← Iso.trans_assoc, Iso.trans_hom, Iso.symm_hom, Iso.eq_comp_inv]
    refine biproduct.hom_ext _ _ fun i => ?_
    rw [Iso.trans_hom, Category.assoc, Category.assoc, biproduct.mapIso_hom, biproduct.map_π, Functor.mapBiproduct_hom, Functor.mapBiproduct_hom, biproduct.lift_π]
    erw [biproduct.lift_π_assoc]; exact (τ.naturality (biproduct.π E i)).symm

theorem small_cone (u : K ⟶ L) (h : ∀ c ∈ U, IsIso ((toQuot R).map ((homologyMap u 0).app c)) ∧ hom L c 0 ≠ ∞ ∧ ∀ j ≠ 0, hom K c j ≤ e ∧ hom L c j ≤ e) :
    Small U (e + e) (mappingCone u) := fun c m j => by
  obtain ⟨iso, fin, le⟩ := h c m
  obtain ⟨g, δ, _, _, _, x, y, z⟩ := Infinity.True.Inverse.Down.cone_exact u j
  obtain ⟨a, b⟩ := (ObjectProperty.SerreClassLocalization.isIso_map_iff (toQuot R) (BigLength.null R) _).1 iso
  have p := RamanujanBound.elen_kernel_add_imageLength ((homologyMap u 0).app c); have q := Transport.Frame.length_cokernel_add_erank ((homologyMap u 0).app c)
  rw [show elen _ = 0 from a, zero_add] at p; rw [show elen _ = 0 from b, zero_add] at q
  refine (exact_eq y c).ge.trans (add_le_add ?_ ?_)
  · obtain rfl | ne := eq_or_ne j 0
    exacts [ENNReal.le_of_add_le_add_left (q.trans_ne fin) (((exact_eq x c).trans q.symm).trans_le le_self_add), (imageLength_le_src _).trans (le j ne).2]
  obtain rfl | ne := eq_or_ne j (-1)
  exacts [ENNReal.le_of_add_le_add_right (q.trans_ne fin) (((exact_eq z c).trans p.symm).trans_le le_add_self), (imageLength_le_tgt _).trans (le (j + 1) (by omega)).1]

def toHomology (K : GradedComplex 𝒜 R) : (truncLE K 0).X 0 ⟶ K.homology 0 := K.liftCycles ((K.ιTruncLE 0).f 0) 1 (by simp)
  (by rw [Hom.comm, ((truncLE K 0).isZero_of_isStrictlyLE 0 1).eq_of_tgt ((truncLE K 0).d 0 1) 0, zero_comp]) ≫ K.homologyπ 0

theorem exists_single {M} (p : K.homology 0 ⟶ M) (h : ∀ c ∈ U, IsIso ((toQuot R).map (p.app c)) ∧ hom K c 0 ≠ ∞ ∧ elen (M.obj c) ≠ ∞ ∧ ∀ j ≠ 0, hom K c j ≤ e) :
    ∃ u : truncLE K 0 ⟶ (single _ _ 0).obj M, u.f 0 = (toHomology K ≫ p) ≫ (singleObjXSelf _ _ M).inv ∧ Small U (e + e) (mappingCone u) ∧
      Small U (e + e) (mappingCone (K.ιTruncLE 0)) := by
  have iso j (l : j ≤ 0) : IsIso (homologyMap (K.ιTruncLE 0) j) := have := K.quasiIsoAt_ιTruncLE 0 j l; inferInstance
  have zero {K : GradedComplex 𝒜 R} {c j} (z : K.ExactAt j) : hom K c j ≤ e := (elength_zero ((GrMod.eval 𝒜 _ c).map_isZero z.isZero_homology)).trans_le zero_le
  have le c m j ne : hom (truncLE K 0) c j ≤ e := (le_or_gt j 0).elim (fun l => have := iso j l
    (objectLength_congr ((GrMod.eval 𝒜 _ c).mapIso (asIso (homologyMap (K.ιTruncLE 0) j)))).trans_le ((h c m).2.2.2 j ne)) fun l => zero (exactAt_of_isLE _ 0 j)
  have := iso 0 le_rfl
  let u : truncLE K 0 ⟶ (single _ _ 0).obj M := mkHomToSingle (toHomology K ≫ p) fun i _ => by
    rw [toHomology, Category.assoc, comp_liftCycles_assoc, K.liftCycles_homologyπ_eq_zero_of_boundary_assoc _ _ _ _ (Hom.comm ..).symm, zero_comp]
  have eq : homologyMap u 0 = homologyMap (K.ιTruncLE 0) 0 ≫ p ≫ (singleObjHomologySelfIso _ _ M).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, ← cancel_epi ((truncLE K 0).homologyπ 0)]
    have : (truncLE K 0).iCycles 0 ≫ toHomology K = cyclesMap (K.ιTruncLE 0) 0 ≫ K.homologyπ 0 :=
      (Category.assoc ..).symm.trans (((cancel_mono (K.iCycles 0)).1 (by simp)) =≫ _)
    simp [singleObjCyclesSelfIso_hom, u, reassoc_of% this]
  refine ⟨u, mkHomToSingle_f .., small_cone u fun c m => ⟨?_, ?_, fun j ne => ⟨le c m j ne, zero (exactAt_single_obj _ _ _ _ ne)⟩⟩,
    small_cone _ fun c m => ⟨(GrMod.eval 𝒜 _ c ⋙ toQuot R).map_isIso _, (h c m).2.1, fun j ne => ⟨le c m j ne, (h c m).2.2.2 j ne⟩⟩⟩
  · have : IsIso ((GrMod.eval 𝒜 _ c ⋙ toQuot R).map p) := (h c m).1
    change IsIso ((GrMod.eval 𝒜 _ c ⋙ toQuot R).map _)
    rw [eq, Functor.map_comp, Functor.map_comp]; infer_instance
  · exact (objectLength_congr ((GrMod.eval 𝒜 _ c).mapIso (singleObjHomologySelfIso _ _ M))).trans_ne (h c m).2.2.1

abbrev onRows {X Y : 𝔸.Mod R} (g : X ⟶ Y) : rowsOf X ⟶ rowsOf Y := (rowModuleFunctor R 𝒜).map (cohMap g)

variable (𝔸) in
theorem exists_rows (v : V.IsIn T) (narrow : Narrow V n) (c : G) : letI C : ℝ≥0∞ := 8 * (2 * n) ^ V.length; ∀ {R : Type} [Ring R] [BigLength R] {X Y : 𝔸.Mod R} (g : X ⟶ Y) {e},
    (∀ a ∈ {c} + V.length • T, ∀ j ≠ 0, X.obj.hl a j ≤ e ∧ Y.obj.hl a j ≤ e) → ∀ j,
      letI x := (V.apply ((Shear.tw 𝔸 R c).obj (cone g))).obj.hl 0 j; letI y := hom ((V.operation 𝔸 R).F.obj (mappingCone ((single _ _ 0).map (onRows g)))) c j
      x ≤ y + C * e ∧ y ≤ x + C * e := by
  intro R _ _ X Y g e reg j
  have small {N e} := small_product (𝔸 := 𝔸) (R := R) (U := {c}) (N := N) (e := e) v narrow
  generalize {c} + V.length • T = U, (2 * n : ℝ≥0∞) ^ V.length = C at *
  have key {K L K' L' : GradedComplex 𝒜 R} {f : K ⟶ L} {f' : K' ⟶ L'} {u w} (comm : f ≫ w = u ≫ f') (a : Small U (e + e) (mappingCone u)) (b : Small U (e + e) (mappingCone w)) :
      letI x {K L} (f : K ⟶ L) := hom ((V.operation 𝔸 R).F.obj (mappingCone f)) c j; x f' ≤ x f + C * (4 * e) ∧ x f ≤ x f' + C * (4 * e) := by
    obtain ⟨x, -, t⟩ := nine (isTri_cone f) (isTri_cone f') (a := (𝐪).map u) (b := (𝐪).map w) (congrArg (𝐪).map comm)
    have n := small (Tri.small (N := (cone x).as) (t.of_iso (isTri_cone u).coneIso (isTri_cone w).coneIso (.refl _)) a b) c rfl
    obtain ⟨p, q, -⟩ := (Tri.product (𝔸 := 𝔸) (N := (cone x).as) (RamanujanBound.Descent.ext_cone x) V).le c j
    grw [n] at p q
    exact ⟨p.trans_eq (by ring), q.trans_eq (by ring)⟩
  obtain ⟨K, L, f, a, b, comm, k, l⟩ : ∃ (K L : _) (f : K ⟶ L) (a : X.obj ≅ (𝔸.Q R).obj K) (b : Y.obj ≅ _), g.hom ≫ b.hom = a.hom ≫ (𝔸.Q R).map f ∧
      (∀ c, 𝔸.Saturated K c) ∧ ∀ c, 𝔸.Saturated L c := by
    obtain ⟨S, -, ⟨i⟩⟩ := exists_splits (RamanujanBound.Descent.tri_cone g.hom)
    refine ⟨_, _, (𝔸.cech R).map S.f, ShortComplex.π₁.mapIso i ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app _)),
      ShortComplex.π₂.mapIso i ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app _)), ?_, 𝔸.saturated_cech _, 𝔸.saturated_cech _⟩
    exact (i.hom.comm₁₂_assoc _).symm.trans ((_ ≫= (Functor.whiskerRight (𝔸.toCech R) (𝔸.Q R)).naturality S.f).trans (Category.assoc ..).symm)
  let p {X : 𝔸.Mod R} {K} (a : X.obj ≅ (𝔸.Q R).obj K) : (K.homology 0).map (toQuot R) ⟶ (coh 0 X).map (isFinite R).ι :=
    (Rate.Roof.toRows 𝔸 R 0).app K ≫ (Rate.Roof.Rows 𝔸 R 0).map a.inv
  have hl {X K c} (a : X ≅ (𝔸.Q R).obj K) (k : 𝔸.Saturated K c) (j) : X.hl c j = hom K c j :=
    have := k j; (Large.cohomologyLength_congr₂ a c j).trans ((Large.cohomologyLength_Qh_obj ..).trans ((hom_eq ..).trans (objectLength_congr (asIso ((𝔸.toH R c j).app K)))).symm)
  have one {X : 𝔸.Mod R} {K} (a : X.obj ≅ (𝔸.Q R).obj K) (k : ∀ c, 𝔸.Saturated K c) (reg : ∀ c ∈ U, ∀ j ≠ 0, X.obj.hl c j ≤ e) :=
    exists_single (U := U) (e := e) (liftToModuleHom (p a)) fun c m => by
      have : IsIso ((p a).app c) := IsIso.comp_isIso' (Rate.Roof.isIso_toRows (k c) 0) ((Rate.Roof.Rows 𝔸 R 0 ⋙ GrMod.eval 𝒜 _ c).map_isIso _)
      simp only [← hl a (k c)]
      refine ⟨?_, Large.cohomologyLength_ne_top₂ X.2 _ _, (length_gradedPoints_obj ..).trans_ne ENNReal.ofReal_ne_top, reg c m⟩
      change IsIso ((toQuot R).map ((toPoints R).app _ ≫ (points R).map ((p a).app c)))
      rw [Functor.map_comp]; infer_instance
  obtain ⟨u, hu, u₁, u₂⟩ := one a k (reg · · · · |>.1)
  obtain ⟨w, hw, w₁, w₂⟩ := one b l (reg · · · · |>.2)
  have nat : homologyMap f 0 ≫ liftToModuleHom (p b) = liftToModuleHom (p a) ≫ onRows g := by
    have : (GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)).map (homologyMap f 0) ≫ p b = p a ≫ (Rate.Roof.Rows 𝔸 R 0).map g.hom := by
      refine ((Rate.Roof.toRows 𝔸 R 0).naturality_assoc f _).trans ?_
      rw [Category.assoc, Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
      congr 2; rw [Iso.eq_inv_comp, ← Category.assoc, ← comm]; simp
    refine GrMod.hom_ext fun c => ((toPoints R).naturality_assoc ((homologyMap f 0).app c) _).trans (.trans (_ ≫= ?_) (Category.assoc ..).symm)
    exact ((points R).map_comp ..).symm.trans ((congrArg _ (GrMod.congr_app this c)).trans ((points R).map_comp ..))
  have x := key (ιTruncLE_naturality f 0) u₂ w₂
  have y := key (f := truncLEMap f 0) (f' := (single _ _ 0).map (onRows g)) (to_single_hom_ext <| by
    have : (truncLEMap f 0).f 0 ≫ toHomology L = toHomology K ≫ homologyMap f 0 := by
      simp [toHomology, comp_liftCycles_assoc, ← HomologicalComplex.comp_f]
    simp [hu, hw, single_map_f_self, reassoc_of% this, reassoc_of% nat]) u₁ w₁
  obtain ⟨i⟩ := V.apply_twist (X := (Shear.tw 𝔸 R c).obj (cone g)) (K := mappingCone f) c
    ((Model.twist c).on ((RamanujanBound.Descent.coneMap (isFin _).ι g).symm ≪≫ (coneCongr a b comm).symm ≪≫ (𝔸.isTri_cone f).coneIso))
  rw [Large.cohomologyLength_congr₂ (i ≪≫ ((𝔸.twistQ R c).app _).symm), Functor.comp_obj, cohomologyLength_twist₂, zero_add,
    hl (.refl _) (saturated_product (fun c => Infinity.True.Inverse.Down.saturated_cone f (k c) (l c)) V c)]
  exact ⟨(x.1.trans (add_le_add y.2 le_rfl)).trans_eq (by ring), (y.1.trans (add_le_add x.2 le_rfl)).trans_eq (by ring)⟩

end FormsAsCovers.Summit.Far.Standard
