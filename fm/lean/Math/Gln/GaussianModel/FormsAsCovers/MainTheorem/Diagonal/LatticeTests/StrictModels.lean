import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.LatticeRounding

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large GenericFibreTheory.Rational Rate.Roof Transport.Frame
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R V W : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {ρ : B →+* Module.End R V}
  [BigLength R] {a : G} {K L : GradedComplex 𝒜 R} {X : 𝔸.Large R}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

attribute [local instance] HasDerivedCategory.standard

variable (𝒜 ρ) in
abbrev ambientComplex : GradedComplex 𝒜 R := (HomologicalComplex.single _ (.up ℤ) 0).obj (amb 𝒜 ρ)

theorem IsAmbient.exists_strict (h : IsAmbient 𝔸 ρ) (f : X ⟶ (𝔸.of R).obj (amb 𝒜 ρ)) :
    ∃ (K : _) (u : K ⟶ ambientComplex 𝒜 ρ) (e : (𝔸.Q R).obj K ≅ X), (∀ a, 𝔸.Saturated K a) ∧ e.hom ≫ f = (𝔸.Q R).map u := by
  obtain ⟨K, rfl⟩ := X.exists_Q
  obtain ⟨P, u, s, _, e⟩ := exists_right_fraction f
  let c := (𝔸.toCech R).app (ambientComplex 𝒜 ρ)
  have : QuasiIso c := ⟨fun j => (quasiIsoAt_iff_isIso_homologyMap ..).2 <| (GrMod.isIso_iff _).2 fun a =>
    (NatIso.isIso_map_iff (Serre.homologyIso (GrMod.eval 𝒜 _ a) j) c).1 ((h.good a).isIso_HP (𝔸.saturated_cech _ a) c j)⟩
  obtain ⟨L, t, i, g, k⟩ := DerivedCategory.right_fac (DerivedCategory.Q.map ((𝔸.cech R).map u) ≫ inv (DerivedCategory.Q.map c))
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ t).1 i
  replace k : DerivedCategory.Q.map (t ≫ (𝔸.cech R).map u) = DerivedCategory.Q.map (g ≫ c) := by simp [(IsIso.comp_inv_eq _).1 k]
  replace k := ((areEqualizedByLocalization_iff DerivedCategory.Q (HomologicalComplex.quasiIso ..) _ _).2 k).map_eq_of_isInvertedBy (𝔸.Q R)
    fun _ _ f (_ : QuasiIso f) => inferInstance
  refine ⟨L, g, asIso ((𝔸.Q R).map t) ≪≫ (asIso ((𝔸.Q R).map ((𝔸.toCech R).app P))).symm ≪≫ asIso ((𝔸.Q R).map s),
    𝔸.saturated_of_loc ((𝔸.loc R).prop_of_iso (asIso (DerivedCategory.Q.map t)).symm (𝔸.loc_cech P)), (cancel_mono ((𝔸.Q R).map c)).1 ?_⟩
  have n : u ≫ c = _ := (𝔸.toCech R).naturality u
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Category.assoc]
  rw [← Category.assoc _ f, e, ← Functor.map_comp _ u, n, Functor.map_comp, IsIso.inv_hom_id_assoc, ← Functor.map_comp, k, Functor.map_comp]

variable (𝔸) in
def Shows (K : GradedComplex 𝒜 R) : Prop := ∀ a j, IsIso ((toQuot R).map ((𝔸.toH R a j).app K))

theorem shows_of (h : ∀ a, 𝔸.Saturated K a) : Shows 𝔸 K := fun a j => have := h a j; inferInstance

theorem Shows.hrank (k : Shows 𝔸 K) (l : Shows 𝔸 L) (u : K ⟶ L) (a j) : hrank ((𝔸.Q R).map u) a j = erank ((PartCohomology 𝒜 R a j).map u) := by
  have := k a j; have := l a j
  rw [← serreQuotientRank_map, ← serreQuotientRank_comp_mono _ ((toQuot R).map ((𝔸.toH R a j).app L)), ← Functor.map_comp, NatTrans.naturality, Functor.map_comp, serreQuotientRank_epi_comp, serreQuotientRank_map]
  exact hrank_largeLocalisation_map ..

theorem Shows.hl (k : Shows 𝔸 K) (a j) : ((𝔸.Q R).obj K).hl a j = elen ((PartCohomology 𝒜 R a j).obj K) := by
  have := k.hrank k (𝟙 K) a j
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, imageLength_of_epi] at this

def onRow (u : K ⟶ ambientComplex 𝒜 ρ) (a : G) : (PartCohomology 𝒜 R a 0).obj K ⟶ .of R V := (PartCohomology 𝒜 R a 0).map u ≫ (singleIso 𝒜 R a).hom.app (amb 𝒜 ρ)

def img (u : K ⟶ ambientComplex 𝒜 ρ) (a : G) : Submodule R V := (onRow u a).hom.range

variable (𝔸 R) in
def complexToSections (a : G) : PartCohomology 𝒜 R a 0 ⟶ 𝔸.Q R ⋙ Sec 𝔸 R a :=
  𝔸.toH R a 0 ≫ Functor.whiskerLeft (𝔸.ComplexHypercohomology R a 0) (toPoints R) ≫ Functor.whiskerRight (rowIso 𝔸 R a 0).hom (points R)

theorem map_img (u : K ⟶ ambientComplex 𝒜 ρ) : (img u a).map (up 𝔸 ρ a) = ((complexToSections 𝔸 R a).app K).hom.range.map ((Sec 𝔸 R a).map ((𝔸.Q R).map u)).hom := by
  have e : onRow u a ≫ (toSec 𝔸 R a).app (amb 𝒜 ρ) = _ := .trans (by simp [onRow, toSec, complexToSections, toH₀]) ((complexToSections 𝔸 R a).naturality u)
  rw [img, ← LinearMap.range_comp, ← LinearMap.range_comp]; exact congr(($e).hom.range)

theorem img_le (u : K ⟶ ambientComplex 𝒜 ρ) : (img u a).map (up 𝔸 ρ a) ≤ rng ((𝔸.Q R).map u) a := (map_img u).trans_le LinearMap.map_le_range

theorem Shows.rng_le (k : Shows 𝔸 K) (u : K ⟶ ambientComplex 𝒜 ρ) : 𝔤 (rng ((𝔸.Q R).map u) a) ((img u a).map (up 𝔸 ρ a)) = 0 := by
  rw [map_img, rng, ← Submodule.map_top]
  refine le_zero_iff.1 (((𝔤).map_le ..).trans (null_of_isIso _ ?_).2.le)
  have := k a 0
  simp only [complexToSections, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.map_comp]; infer_instance

theorem Shows.gauge (k : Shows 𝔸 K) (h : IsAmbient 𝔸 ρ) (u : K ⟶ ambientComplex 𝒜 ρ) (N : Submodule R V) :
    𝔤 (rng ((𝔸.Q R).map u) a) (N.map (up 𝔸 ρ a)) = 𝔤 (img u a) N ∧ 𝔤 (N.map (up 𝔸 ρ a)) (rng ((𝔸.Q R).map u) a) = 𝔤 N (img u a) := by
  rw [← h.gauge (a := a), ← h.gauge (a := a)]
  exact ⟨le_antisymm (by grw [(𝔤).triangle _ ((img u a).map (up 𝔸 ρ a)), k.rng_le, zero_add]) ((𝔤).mono_left (img_le u)),
    le_antisymm ((𝔤).anti_right (img_le u)) (by grw [(𝔤).triangle _ (rng ((𝔸.Q R).map u) a), k.rng_le, add_zero])⟩

def cyc (K : GradedComplex 𝒜 R) (j : ℤ) (a : G) : Submodule R ((K.X j).obj a) := ((K.d j (j + 1)).app a).hom.ker

def boundary₂ (K : GradedComplex 𝒜 R) (j : ℤ) (a : G) : Submodule R ((K.X j).obj a) := ((K.d (j - 1) j).app a).hom.range

theorem erank_homology {j b} {φ : (K.homology j).obj a ⟶ (L.homology j).obj b} (ψ)
    (e : (K.homologyπ j).app a ≫ φ ≫ (L.homologyι j).app b = (K.iCycles j).app a ≫ ψ ≫ (L.pOpcycles j).app b) : erank φ = 𝔤 ((cyc K j a).map ψ.hom) (boundary₂ L j b) := by
  have i := ((GrMod.exact_iff _).1 (ShortComplex.exact_of_f_is_kernel (.mk _ _ (K.iCycles_d j (j + 1))) (K.cyclesIsKernel j _ (by simp))) a).moduleCat_range_eq_ker
  have p := ((GrMod.exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (L.d_pOpcycles (j - 1) j)) (L.opcyclesIsCokernel _ j (by simp))) b).moduleCat_range_eq_ker
  rw [← serreQuotientRank_map, ← serreQuotientRank_comp_mono _ ((toQuot R).map ((L.homologyι j).app b)), ← serreQuotientRank_epi_comp ((toQuot R).map ((K.homologyπ j).app a)), ← Functor.map_comp,
    ← Functor.map_comp, e, serreQuotientRank_map, erank_eq, ← Category.assoc, ModuleCat.hom_comp, LinearMap.range_comp, (𝔤).map_bot, ModuleCat.hom_comp, LinearMap.range_comp]
  exact congr(𝔤 (.map ψ.hom $i) $p.symm)

theorem erank_act (K : GradedComplex 𝒜 R) (j a b x) : erank ((K.homology j).act a b x) = 𝔤 ((cyc K j a).map ((K.X j).act a b x).hom) (boundary₂ K j b) :=
  erank_homology _ (by rw [GrMod.Hom.comm, GrMod.Hom.comm, ← Category.assoc, ← Category.assoc]; exact congr($(K.homology_π_ι j).app a) =≫ _)

theorem elen_HP_eq_cyc_bdy (K : GradedComplex 𝒜 R) (j a) : elen ((PartCohomology 𝒜 R a j).obj K) = 𝔤 (cyc K j a) (boundary₂ K j a) :=
  (objectLength_congr ((Serre.homologyIso (GrMod.eval 𝒜 _ a) j).app K)).trans (by simpa [imageLength_of_epi] using erank_act K j a a 1)

theorem Shows.times (k : Shows 𝔸 K) (e : (𝔸.Q R).obj K ≅ X) (x g a j) : Large.hrank (X.times x g) a j = erank ((K.homology j).act a (a + g) x) := by
  let c := (𝔸.toCech R).app K
  have iso a : IsIso ((toQuot R).map ((HomologicalComplex.homologyMap c j).app a)) := by
    refine (NatIso.isIso_map_iff (Functor.isoWhiskerRight (Serre.homologyIso (GrMod.eval 𝒜 _ a) j) (toQuot R)) c).1 ?_
    have := k a j
    have n := congrArg (toQuot R).map ((𝔸.toH R a j).naturality c)
    rw [Functor.map_comp, Functor.map_comp] at n
    exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ inferInstance (@IsIso.comp_isIso _ _ _ _ _ _ _ this inferInstance) n
  rw [hrank_times (𝔸.saturated_cech K) (e.symm ≪≫ asIso ((𝔸.Q R).map c)), ← serreQuotientRank_map, ← serreQuotientRank_epi_comp ((toQuot R).map ((HomologicalComplex.homologyMap c j).app a)),
    ← Functor.map_comp, ← GrMod.Hom.comm, Functor.map_comp, serreQuotientRank_comp_mono, serreQuotientRank_map]; try rfl

def atZero (u : K ⟶ ambientComplex 𝒜 ρ) : K.X 0 ⟶ amb 𝒜 ρ := u.f 0 ≫ (HomologicalComplex.singleObjXSelf ..).hom

open HomologicalComplex in
theorem img_eq (u : K ⟶ ambientComplex 𝒜 ρ) : img u a = (cyc K 0 a).map ((atZero u).app a).hom := by
  have i := ((GrMod.exact_iff _).1 (ShortComplex.exact_of_f_is_kernel (.mk _ _ (K.iCycles_d 0 1)) (K.cyclesIsKernel 0 _ (by simp))) a).moduleCat_range_eq_ker
  have k : K.homologyπ 0 ≫ homologyMap u 0 ≫ (singleObjHomologySelfIso ..).hom = K.iCycles 0 ≫ atZero u := by simp [atZero, singleObjCyclesSelfIso_hom]
  have e : ((K.homologyπ 0).app a ≫ (Serre.homologyIso (GrMod.eval 𝒜 _ a) 0).inv.app K) ≫ onRow u a = _ :=
    (Category.assoc ..).trans ((_ ≫= ((Serre.homologyIso (GrMod.eval 𝒜 (ModuleCat R) a) 0).inv.naturality_assoc u _).symm.trans
      (_ ≫= Iso.inv_hom_id_app_assoc ..)).trans congr(($k).app a))
  rw [img, ← LinearMap.range_comp_of_range_eq_top _ (ModuleCat.range_eq_top_of_epi ((K.homologyπ 0).app a ≫ (Serre.homologyIso (GrMod.eval 𝒜 _ a) 0).inv.app K))]
  exact congr(($e).hom.range).trans ((LinearMap.range_comp ..).trans (congrArg _ i))

structure Gives (K : GradedComplex 𝒜 R) (v : K.X 0 ⟶ amb 𝒜 ρ) (f : X ⟶ (𝔸.of R).obj (amb 𝒜 ρ)) : Prop where
  zero : K.d (-1) 0 ≫ v = 0
  hl (a j) : X.hl a j = 𝔤 (cyc K j a) (boundary₂ K j a)
  times (x g a j) : hrank (X.times x g) a j = 𝔤 ((cyc K j a).map ((K.X j).act a (a + g) x).hom) (boundary₂ K j (a + g))
  le (a N) : 𝔤 (rng f a) (.map (up 𝔸 ρ a) N) = 𝔤 ((cyc K 0 a).map (v.app a).hom) N
  ge (a N) : 𝔤 (.map (up 𝔸 ρ a) N) (rng f a) = 𝔤 N ((cyc K 0 a).map (v.app a).hom)

theorem Gives.hrank {v} {f : X ⟶ (𝔸.of R).obj (amb 𝒜 ρ)} (h : Gives K v f) (a) : hrank f a 0 = 𝔤 ((cyc K 0 a).map (v.app a).hom) ⊥ := by
  rw [← h.le, Submodule.map_bot, gauge_rng]

theorem Shows.gives (k : Shows 𝔸 K) (h : IsAmbient 𝔸 ρ) (e : (𝔸.Q R).obj K ≅ X) {u : K ⟶ ambientComplex 𝒜 ρ} {f} (w : e.hom ≫ f = (𝔸.Q R).map u) : Gives K (atZero u) f := by
  have n a : rng f a = rng ((𝔸.Q R).map u) a := w ▸ (rng_comp_le ..).antisymm' (by simpa using rng_comp_le (a := a) e.inv (e.hom ≫ f))
  exact ⟨by simp [atZero, ← u.comm_assoc], fun a j => by rw [← cohomologyLength_congr₂ e, k.hl, elen_HP_eq_cyc_bdy], fun _ _ _ _ => by rw [k.times e, erank_act],
    fun a N => by rw [n, (k.gauge h u N).1, img_eq], fun a N => by rw [n, (k.gauge h u N).2, img_eq]⟩

theorem IsAmbient.exists_gives (h : IsAmbient 𝔸 ρ) (f : X ⟶ (𝔸.of R).obj (amb 𝒜 ρ)) : ∃ K v, (∀ a, 𝔸.Saturated K a) ∧ Gives K v f :=
  let ⟨K, _, e, s, w⟩ := h.exists_strict f; ⟨K, _, s, (shows_of s).gives h e w⟩

theorem Shows.exists_gives (k : Shows 𝔸 K) (h : IsAmbient 𝔸 ρ) {v : K.X 0 ⟶ amb 𝒜 ρ} (z : K.d (-1) 0 ≫ v = 0) : ∃ f : (𝔸.Q R).obj K ⟶ _, Gives K v f := by
  have := k.gives h (.refl _) (u := HomologicalComplex.mkHomToSingle v fun i (e : i + 1 = 0) => eq_neg_of_add_eq_zero_left e ▸ z) (Category.id_comp _)
  exact ⟨_, by simpa [atZero, HomologicalComplex.mkHomToSingle_f] using this⟩

variable {G' B' S' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {𝔸' : Axes 𝒜' r}

variable (ρ) in
def resIso (deg : G' →+ G) (φ : B' →+* B) (mem) : (amb 𝒜 ρ).restrict (𝒜' := 𝒜') deg φ mem ≅ amb 𝒜' (ρ.comp φ) := Hom.isoMk' (fun _ => .refl _) fun a b x m => by
  rw [GrMod.restrict_act _ _ mem _ m, GrMod.mk'_act m, GrMod.mk'_act (map_sub deg b a ▸ mem _ _ m)]; rfl

theorem IsAmbient.toSpace (h : IsAmbient 𝔸 ρ) : IsAmbient (space r) (ρ.comp 𝔸.toSpace.ring) :=
  ⟨fun _ => ((Hom.good_res_iff 𝔸.toSpace).2 (h.good _)).of_iso ((HomologicalComplex.single _ _ 0).mapIso (resIso ρ _ _ 𝔸.toSpace.mem))⟩

theorem Keeps.toSpace {N} (h : Keeps 𝒜 ρ N) (𝔸 : Axes 𝒜 r) : Keeps (spaceDeg r) (ρ.comp 𝔸.toSpace.ring) (N ∘ 𝔸.toSpace.deg) :=
  fun a b _ m => h (map_sub 𝔸.toSpace.deg b a ▸ 𝔸.toSpace.mem _ _ m)

theorem Rounds.restrict {b N η} {E : 𝔸.Mod R} {f} (h : Rounds (ρ := ρ) b N η E f) (deg : G' →+ G) (φ : B' →+* B) (mem) (e : deg 𝔸'.h = 𝔸.h)
    (sat : ∀ K : GradedComplex 𝒜 R, (∀ a, 𝔸.Saturated K a) →
      ∀ a, 𝔸'.Saturated (((GrMod.restrictF (𝒜' := 𝒜') _ deg φ mem).mapHomologicalComplex _).obj K) a) :
    ∃ (F : 𝔸'.Mod R) (g : _), Rounds (ρ := ρ.comp φ) b (N ∘ deg) η F g ∧ (∀ a, F.obj.hl a = E.obj.hl (deg a)) ∧
      ∀ (y : Form 𝒜') (z : Subring.center B), φ y.x = z → ∀ a, hrank (F.obj.times y.cen y.g) a = hrank (E.obj.times z (deg y.g)) (deg a) := by
  obtain ⟨K, v, s, k⟩ := h.1.exists_gives f
  let T := GrMod.restrictF (𝒜 := 𝒜) (𝒜' := 𝒜') (ModuleCat.{0} R) deg φ mem
  let ι := (resIso ρ deg φ mem).hom
  have i : IsAmbient 𝔸' (ρ.comp φ) :=
    ⟨fun a => (sat _ h.1.good a).of_iso ((HomologicalComplex.singleMapHomologicalComplex T _ 0).app _ ≪≫ (HomologicalComplex.single _ _ 0).mapIso (resIso ρ deg φ mem))⟩
  obtain ⟨g, o⟩ := (shows_of (sat K s)).exists_gives i (v := T.map v ≫ ι) (GrMod.hom_ext fun a => congr($(k.zero).app (deg a)))
  have hl a := funext fun j => (o.hl a j).trans (k.hl (deg a) j).symm
  have d (n : ℕ) : n • 𝔸.h = deg (n • 𝔸'.h) := by rw [map_nsmul, e]
  refine ⟨⟨_, Grand.GradedComplexes.isFin_of_homologyLength_lt_top fun _ _ => hl _ ▸ esum_cohomologyLength_lt_top E.2 _⟩, g, ⟨i, fun a => hl a ▸ h.high _, fun n l => hl _ ▸ d n ▸ h.neg l, fun n l => hl _ ▸ d n ▸ h.pos l,
    fun n l => ?_, fun n l => ?_, fun n l => ?_⟩, hl, fun y z w a => funext fun j => ?_⟩
  · have := h.inj l
    rw [d, k.hl, k.hrank] at this; rwa [o.hl, o.hrank]
  · have := h.le l
    rw [k.le, d] at this; rwa [o.le]
  · have := h.ge l
    rw [k.ge, d] at this; rwa [o.ge]
  rw [o.times, k.times, ← map_add, ← w, ← (K.X j).restrict_act deg φ mem (a := a) (b := a + y.g) (by simpa using y.mem)]; rfl

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
