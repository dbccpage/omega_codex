import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.Defs

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall.Angles.Free

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large MvPolynomial
open HomologicalComplex hiding hom_ext

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : V → G}
  [GradedRing (Deg ω)] [Height ω] {r : ℕ} {𝔸 : Axes (Deg ω) r} {R : Type} [Ring R] [BigLength R] {a b d : G}

section

variable {W P N : ModuleCat.{0} R} {K L : GradedComplex (Deg ω) R}

variable (ω a W) in
abbrev freeComplex : GradedComplex (Deg ω) R := (single _ (.up ℤ) 0).obj ((Fr ω a).obj W)

def cocycle (z : freeComplex ω a W ⟶ K) : W ⟶ ((Axes.part _ R a).obj K).X 0 := gen ω a W ≫ ((singleObjXSelf (.up ℤ) 0 _).inv ≫ z.f 0).app a

theorem cocycle_d (z : freeComplex ω a W ⟶ K) : cocycle z ≫ ((Axes.part _ R a).obj K).d 0 1 = 0 := by
  show gen ω a W ≫ ((singleObjXSelf (.up ℤ) 0 _).inv ≫ z.f 0 ≫ K.d 0 1).app a = 0
  rw [z.comm, single_obj_d, zero_comp, comp_zero]; exact comp_zero

def cls (z : freeComplex ω a W ⟶ K) : W ⟶ (PartCohomology _ R a 0).obj K := liftCycles _ (cocycle z) 1 (by simp) (cocycle_d z) ≫ homologyπ _ 0

theorem cls_comp (z : freeComplex ω a W ⟶ K) (s : K ⟶ L) : cls (z ≫ s) = cls z ≫ (PartCohomology _ R a 0).map s := by
  show _ = (_ ≫ _) ≫ homologyMap ((Axes.part _ R a).map s) 0
  rw [Category.assoc, homologyπ_naturality, liftCycles_comp_cyclesMap_assoc]; rfl

theorem cls_map (e : P ⟶ W) (z : freeComplex ω a W ⟶ K) : cls ((single _ _ 0).map ((Fr ω a).map e) ≫ z) = e ≫ cls z := by
  have : cocycle ((single _ _ 0).map ((Fr ω a).map e) ≫ z) = e ≫ cocycle z := by
    rw [cocycle, comp_f, single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]; exact Signs.ι_map_assoc ..
  simp only [cls, this, comp_liftCycles_assoc]

theorem exists_cls [Projective P] (c : P ⟶ (PartCohomology _ R a 0).obj K) : ∃ z, cls z = c := by
  obtain ⟨v, rfl⟩ := Projective.factors c (((Axes.part _ R a).obj K).homologyπ 0)
  refine ⟨mkHomFromSingle (lift (M := K.X 0) (v ≫ iCycles ..)) fun k _ => ?_, congrArg (· ≫ _) ((cancel_mono (iCycles ..)).1 ?_)⟩
  · rw [lift_comp]
    exact (congrArg lift ((v ≫= ((Axes.part _ R a).obj K).iCycles_d 0 k).trans comp_zero)).trans lift_zero
  · rw [liftCycles_i, cocycle, mkHomFromSingle_f, Iso.inv_hom_id_assoc]; exact gen_lift (M := K.X 0) _

variable (𝔸) in
theorem eq_of_cls [Projective P] {z z' : freeComplex ω a P ⟶ K} (h : cls z = cls z') : (𝔸.Q R).map z = (𝔸.Q R).map z' := by
  obtain ⟨A, p, _, y, e⟩ := (liftCycles_comp_homologyπ_eq_iff_up_to_refinements _ (-1) 0 1 (by simp) (by simp) _ _ _ _).1 h
  obtain ⟨s, w⟩ := Projective.factors (𝟙 P) p
  replace e : cocycle z = cocycle z' + (s ≫ y) ≫ ((Axes.part _ R a).obj K).d (-1) 0 := by
    simpa only [Preadditive.comp_add, reassoc_of% w, Category.assoc] using s ≫= e
  have k : (singleObjXSelf (.up ℤ) 0 _).inv ≫ z.f 0 = (singleObjXSelf (.up ℤ) 0 _).inv ≫ z'.f 0 + lift (M := K.X (-1)) (s ≫ y) ≫ K.d (-1) 0 :=
    free_ext (e.trans ((congrArg _ (gen_lift_assoc (M := K.X (-1)) (s ≫ y) _).symm).trans (Preadditive.comp_add ..).symm))
  refine (𝔸.LargeLocalisation R).congr_map (HomotopyCategory.eq_of_homotopy _ _ ⟨fun i j => if h : i = 0 ∧ j = -1 then
    (singleObjXIsoOfEq _ 0 _ i h.1).hom ≫ lift (M := K.X (-1)) (s ≫ y) ≫ (K.XIsoOfEq h.2).inv else 0, fun i j n => dite_eq_right (by simp at n; omega), fun i => ?_⟩)
  obtain rfl | n := eq_or_ne i 0
  · rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl), prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl),
      (Iso.inv_comp_eq _).1 k, single_obj_d, zero_comp, zero_add, Preadditive.comp_add, Iso.hom_inv_id_assoc, add_comm]
    rfl
  · exact (isZero_single_obj_X _ _ _ _ n).eq_of_src ..

variable (𝔸 a) in
theorem isIso_free {e : P ⟶ W} (h : (BigLength.null R).isoModSerre e) : IsIso ((𝔸.of R).map ((Fr ω a).map e)) := by
  have ex : ∀ S : ShortComplex (ModuleCat.{0} R), S.ShortExact → (S.map (Fr ω a)).ShortExact := fun _ h => shortExact_free h a
  obtain ⟨_, _⟩ : PreservesFiniteLimits (Fr (C := ModuleCat.{0} R) ω a) ∧ PreservesFiniteColimits (Fr (C := ModuleCat.{0} R) ω a) :=
    (Functor.exact_tfae (Fr (C := ModuleCat.{0} R) ω a) _ (.head _) _ (.tail _ (.tail _ (.tail _ (.head _))))).1 ex
  have n {N : ModuleCat.{0} R} (h : elen N = 0) : 𝔸.negligible R ((Fr ω a).obj N) := negligible_of_null fun _ => by rw [elength_free_eq_card_mul, h, mul_zero]
  exact (isIso_of_iff _).2 ⟨(𝔸.negligible R).prop_of_iso (PreservesKernel.iso (Fr ω a) e) (n h.1),
    (𝔸.negligible R).prop_of_iso (PreservesCokernel.iso (Fr ω a) e) (n h.2)⟩

variable [Split R]

theorem exists_projective (W : Val R) (c : W.obj ⟶ N) (h : erank c = 0) :
    ∃ (P : Val R) (e : P.obj ⟶ W.obj), Projective P.obj ∧ (BigLength.null R).isoModSerre e ∧ e ≫ c = 0 ∧ elen P.obj = elen W.obj := by
  have k := elen_kernel_add_imageLength c
  rw [h, add_zero] at k
  obtain ⟨P, e, p, u, v⟩ := Split.out (kernel c) (k ▸ W.2.ne)
  have l : elen P = elen W.obj := by rw [← k, ← elen_kernel_add_imageLength e, ← imageLength_add_cokernel e, u, v, add_comm]
  refine ⟨⟨P, l.trans_lt W.2⟩, e ≫ kernel.ι c, p, MorphismProperty.comp_mem _ _ _ ⟨u, v⟩ ⟨ObjectProperty.monoModSerre_of_mono .., ?_⟩, by simp, l⟩
  exact (erank_eq_objectLength _ _ (Abelian.coimage.fac c)).symm.trans h

theorem exists_strict {W : Val R} (f : (𝔸.Q R).obj (freeComplex ω a W.obj) ⟶ (𝔸.Q R).obj K) (h : 𝔸.Saturated K a) (fin : hl ((𝔸.Q R).obj K) a 0 ≠ ⊤) :
    ∃ (P : Val R) (e : P.obj ⟶ W.obj) (z : _), (BigLength.null R).isoModSerre e ∧ (𝔸.of R).map ((Fr ω a).map e) ≫ f = (𝔸.Q R).map z ∧
      elen P.obj = elen W.obj := by
  obtain ⟨L, u, s, _, w, sat⟩ := exists_left_fraction f
  let S := (PartCohomology (Deg ω) R a 0).map s
  have n : elen (cokernel S) = 0 := by
    have := imageLength_add_cokernel S
    rw [← hrank_Q s h (sat a), ← cohomologyLength_of_saturated₂ (sat a), ← cohomologyLength_congr₂ (asIso ((𝔸.Q R).map s)), ← Category.id_comp ((𝔸.Q R).map s), hrank_comp_iso] at this
    exact (ENNReal.add_right_inj fin).1 (this.trans (add_zero _).symm)
  obtain ⟨P, e, _, i, z, l⟩ := exists_projective W (cls u ≫ cokernel.π S) (nonpos_iff_eq_zero.1 ((imageLength_le_tgt _).trans n.le))
  obtain ⟨y, hy⟩ := exists_cls (K := K) ((ShortComplex.exact_cokernel S).liftFromProjective (e ≫ cls u) z)
  refine ⟨P, e, y, i, (cancel_mono ((𝔸.Q R).map s)).1 ?_, l⟩
  rw [Category.assoc, w, ← Functor.map_comp]
  refine ((𝔸.Q R).map_comp ..).symm.trans (eq_of_cls 𝔸 ?_)
  rw [cls_map, cls_comp, hy]
  exact ((ShortComplex.exact_cokernel S).liftFromProjective_comp ..).symm

variable [Cells 𝔸]

theorem erank_cls_le (z : freeComplex ω a W ⟶ K) (h : 𝔸.Saturated K a) : erank (cls z) ≤ hrank ((𝔸.Q R).map z) a 0 := by
  rw [hrank_Q z (Cells.good _ (le_add_ρ 𝔸 le_rfl)) h]
  simpa only [← cls_comp, Category.id_comp] using imageLength_comp_le_right (cls (𝟙 _)) ((PartCohomology _ R a 0).map z)

end

variable [Split R] [Cells 𝔸] {W T : Val R} {Y : 𝔸.Mod R}

theorem eq_zero_of_hrank (f : (O 𝔸 R a).obj W ⟶ Y) (h : hrank f.hom a 0 = 0) : f = 0 := by
  obtain ⟨L, u, s, _, w, sat⟩ := exists_left_fraction (K := freeComplex ω a W.obj) (f.hom ≫ Y.obj.complexIso.hom)
  have := erank_cls_le u (sat a)
  rw [← w, hrank_comp_iso, hrank_comp_iso] at this
  obtain ⟨P, e, _, i, z, -⟩ := exists_projective W (cls u) (nonpos_iff_eq_zero.1 (this.trans h.le))
  have := isIso_free 𝔸 a i
  have k := eq_of_cls 𝔸 ((cls_map e u).trans (z.trans (zero_comp.symm.trans (cls_map 0 u).symm)))
  rw [Functor.map_zero, Functor.map_zero, zero_comp, Functor.map_zero, Functor.map_comp, ← w] at k
  exact ObjectProperty.hom_ext _ (zero_of_comp_mono _ (zero_of_comp_mono _ (zero_of_epi_comp ((𝔸.of R).map ((Fr ω a).map e)) k)))

theorem exists_cover (a) (Y : 𝔸.Mod R) : ∃ (W : Val R) (f : (O 𝔸 R a).obj W ⟶ Y), elen W.obj = Y.obj.hl a 0 ∧ hrank f.hom a 0 = Y.obj.hl a 0 := by
  obtain ⟨K, sat, ⟨i⟩⟩ := Y.obj.exists_saturated
  have l := (cohomologyLength_congr₂ i a 0).trans (cohomologyLength_of_saturated₂ (sat a) 0)
  obtain ⟨P, e, _, n, -, k⟩ := exists_projective ⟨_, l.ge.trans_lt (cohomologyLength_ne_top₂ Y.2 a 0).lt_top⟩ (0 : _ ⟶ .of R R) imageLength_zero
  obtain ⟨z, rfl⟩ := exists_cls (K := K) e
  refine ⟨P, ObjectProperty.homMk ((𝔸.Q R).map z ≫ i.inv), k.trans l.symm, (hrank_le_tgt ..).antisymm ?_⟩
  refine le_trans ?_ ((erank_cls_le z (sat a)).trans (hrank_comp_iso ..).ge)
  rw [l, ← imageLength_add_cokernel (cls z), show elen (cokernel (cls z)) = 0 from n.2, add_zero]

theorem exists_lin {ι : Type} [Fintype ι] (x : ι → MvPolynomial V ℤ) [Spans 𝔸 x] (f : (O 𝔸 R (d + 𝔸.h)).obj W ⟶ (O 𝔸 R d).obj T) :
    ∃ (P : Val R) (e : P ⟶ W) (v : ι → (P ⟶ T)), IsIso ((O 𝔸 R (d + 𝔸.h)).map e) ∧ (O 𝔸 R _).map e ≫ f = lin 𝔸 d x ⟨P, T, v⟩ ∧ len P = len W := by
  classical
  obtain ⟨P, e, z, i, w, l⟩ := exists_strict (K := freeComplex ω d T.obj) f.hom (Cells.good _ (le_add_ρ 𝔸 (le_add_of_nonneg_right Cells.h_nonneg)))
    (cohomologyLength_ne_top₂ (isFin_free T) _ _)
  obtain ⟨z, rfl⟩ := (single _ (.up ℤ) 0).map_surjective z
  have ex (m : Mon ω d (d + 𝔸.h)) : ∃ i, gen ω d T.obj ≫ ((Fr ω d).obj T.obj).act d (d + 𝔸.h) (x i) = Signs.ι _ _ _ m.1 := by
    obtain ⟨n, u, v⟩ := Signs.has_poly.1 m.2
    exact (Spans.out (𝔸 := 𝔸) (x := x) n (by rwa [weight_exponent, ← add_left_inj d, add_comm 𝔸.h])).imp fun i k => by rw [k, gen_act, u]
  choose k hk using ex
  let c (m) : P ⟶ T := ObjectProperty.homMk ((gen ω _ P.obj ≫ z.app (d + 𝔸.h)) ≫ coef T.obj m)
  refine ⟨P, ObjectProperty.homMk e, fun i => ∑ m, if k m = i then c m else 0, (isIso_iff_of_reflects_iso _ (isFin _).ι).1 (isIso_free 𝔸 _ i), ?_,
    congrArg ENNReal.toReal l⟩
  trans ∑ m, (O 𝔸 R _).map (c m) ≫ (timesO 𝔸 R (x (k m)) d _).app T
  · have : z = ∑ m, (Fr ω _).map (c m).hom ≫ (timesFr ω (x (k m)) d _).app T.obj := by
      refine .trans ?_ (Finset.sum_congr rfl fun m _ => (map_lift (M := (Fr ω d).obj T.obj) (c m).hom _).symm)
      simp only [hk]
      rw [← lift_sum]
      refine free_ext (.trans ?_ (gen_lift _).symm)
      exact (Category.comp_id _).symm.trans ((_ ≫= (coef_total T.obj).symm).trans (Preadditive.comp_sum ..))
    refine (isFin _).ι.map_injective (w.trans (((𝔸.of R).congr_map this).trans ?_))
    simp only [Functor.map_sum, Functor.map_comp]; rfl
  · simp only [lin, Functor.map_sum, Preadditive.sum_comp]
    rw [Finset.sum_comm]
    simp [apply_ite (O 𝔸 R _).map, ite_comp]

end FormsAsCovers.Hall.Angles.Free
