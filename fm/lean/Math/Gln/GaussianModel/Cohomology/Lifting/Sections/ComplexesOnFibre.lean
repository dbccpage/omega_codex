import Gln.GaussianModel.Cohomology.Complexes.Support.DerivedRestriction
import Gln.GaussianModel.Cohomology.Complexes.Support.Finite
import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.Chart
import Gln.GaussianModel.Ramanujan.Pairing.TorsionModules

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianCohomology.Lift.Sections

open CategoryTheory Limits Function RamanujanBound RamanujanBound.Variety RamanujanBound.Pairing Cut Cx
open ObjectProperty (homMk)

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R]

section

variable {s : X.Form} {E G : Cx X R}

theorem ann_le_twist (E : Cx X R) (g : X.G) : ann (𝟙 E) ≤ ann (𝟙 ((twist X R g).obj E)) := ann_le fun s h => ⟨0, _, zero_add _, by
  have := h.eq (a := g) rfl
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at this ⊢
  exact zero_of_comp_mono _ ((mul_twist _ rfl (add_zero g) rfl E).trans (by rw [this, comp_zero]))⟩

@[reassoc] theorem mulFormInto_natural (f : G ⟶ E) : mulFormInto s G ≫ f = (twist X R (-s.deg)).map f ≫ mulFormInto s E := (mulFormInto_comp f).trans (Category.assoc ..)

theorem kills_of_mulFormInto {f : G ⟶ _} (h : f ≫ mulFormInto s E = 0) : Kills s f := ⟨0, _, zero_add _, by
  rw [← cancel_mono ((twistAdd X R (-s.deg) s.deg 0 (neg_add_cancel _)).hom.app E), Category.assoc, mul_twist _ (neg_add_cancel _) (add_zero _),
    ← twist_map_mul (neg_add_cancel _) _ _ (add_zero _), ← Functor.map_comp_assoc, zero_of_comp_mono _ ((Category.assoc ..).trans h)]
  simp⟩

theorem mem_ann_cone {p : E ⟶ G} (t : IsTri (mulFormInto s E) p) : s.val ∈ (ann (𝟙 G)).radical := by
  have ⟨δ, h⟩ := t
  let e := (shiftFunctorCompIsoId (Cx X R) (1 : ℤ) (-1) rfl).hom
  have : s.val ∈ ann (δ⟦(-1 : ℤ)⟧' ≫ e.app _) := mem_ann.2 <| kills_of_mulFormInto <| (Category.assoc ..).trans <| (_ ≫= (e.naturality (mulFormInto s E)).symm).trans <| by
    rw [Functor.comp_map, ← Functor.map_comp_assoc, show δ ≫ (mulFormInto s E)⟦(1 : ℤ)⟧' = 0 from Pretriangulated.comp_distTriang_mor_zero₃₁ _ h]; simp
  rw [ann_comp_iso, ann_shift] at this
  have le := ann_ghost (f := p) (g := δ) (isTri_of_mem (Pretriangulated.rot_of_distTriang _ h)) (𝟙 G) (𝟙 G)
  simp only [Category.id_comp, Category.comp_id] at le
  exact ⟨2, sq s.val ▸ le (Ideal.mul_mem_mul this (mem_ann.2 (kills_iff_mulFormInto.2 t.zero)))⟩

theorem eq_zero_of_one_mem {f : G ⟶ E} (h : 1 ∈ ann f) : f = 0 := (twist X R 0).map_eq_zero_iff.1 <| by
  have : (mul R ⟨0, 1, X.one_mem⟩ 0 0 (add_zero 0)).app E = 𝟙 _ :=
    ((Q X R).congr_map (HomologicalComplex.hom_ext (((mulFormNatTrans R ⟨0, 1, X.one_mem⟩ 0 0 (add_zero 0)).mapHomologicalComplex _).app E.cx) (𝟙 _)
      fun n => Variety.Rep.hom_ext fun (m : E.cx.X n) => one_smul X.A m)).trans ((Q X R).map_id _)
  exact (Category.comp_id _).symm.trans (this ▸ ((mem_ann (s := ⟨0, 1, X.one_mem⟩)).1 h).eq (add_zero 0))

theorem radical_ext {F : Cx X R} {a : X.A} (t : IsExt E F G) (p : a ∈ (ann (𝟙 E)).radical) (q : a ∈ (ann (𝟙 G)).radical) : a ∈ (ann (𝟙 F)).radical :=
  Ideal.radical_mono (ann_ext t) (by rw [Ideal.radical_mul]; exact ⟨q, p⟩)

theorem pow_succ_mem_ann {n : ℕ} {f : G ⟶ E} : s.val ^ (n + 1) ∈ ann f ↔ s.val ^ n ∈ ann (mulFormInto s G ≫ f) :=
  let u : X.Form := ⟨_, _, SetLike.pow_mem_graded n s.mem⟩
  pow_succ' s.val n ▸ (mem_ann (s := s * u)).trans (kills_mul.trans mem_ann.symm)

end

variable (S : X.System (Fin 2))

variable (R) in
def near : ObjectProperty (FiniteComplexes X R) := fun E => S.val 1 ∈ (ann (𝟙 E.obj)).radical

instance : (near R S).IsClosedUnderIsomorphisms := ⟨fun e h => Ideal.radical_mono (ann_congr ((isFin _).ι.mapIso e)).le h⟩

open ZeroObject in
instance : (near R S).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, 1, by rw [(FinPart.isZero_iff.1 (isZero_zero (FiniteComplexes X R))).eq_of_src (𝟙 _) 0, ann_zero]; trivial⟩
  isStableUnderShiftBy n := ⟨fun E h => Ideal.radical_mono ((ann_congr (FinPart.shiftIso E n)).trans (ann_id_shift ..)).ge h⟩
  toIsTriangulatedClosed₂ := .mk' fun _ t a b => radical_ext (FinPart.isExt_iff.1 (isTri_of_mem t).isExt) a b

variable (R) in
abbrev Near := (near R S).FullSubcategory

abbrev coord (i : Fin 2) (E : Cx X R) : (twist X R (-S.deg)).obj E ⟶ E := mulFormInto (S.form i) E

@[reassoc] theorem coord_natural (i) {G E : Cx X R} (f : G ⟶ E) : coord S i G ≫ f = (twist X R (-S.deg)).map f ≫ coord S i E := mulFormInto_natural f

instance (E : Near R S) : IsIso (coord S 0 E.obj.obj) := by
  obtain ⟨G, _, t⟩ := IsTri.cone (coord S 0 E.obj.obj)
  refine t.isIso_left.2 (isZero_of_supp (zeros_eq_empty_iff.2 (S.irr_le.trans (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2
    (Set.range_subset_iff.2 (Fin.forall_fin_two.2 ⟨mem_ann_cone (s := S.form 0) t, ?_⟩)))))))
  exact radical_ext t.isExt.rot E.2 (by rw [ann_id_shift]; exact Ideal.radical_mono (ann_le_twist ..) E.2)

variable (R) in
def param : CatCenter (Near R S) where
  app (E : Near R S) := homMk (homMk (inv (coord S 0 E.obj.obj) ≫ coord S 1 _))
  naturality E F f := by ext; simp [← cancel_epi (coord S 0 E.obj.obj), coord_natural_assoc S 0 f.hom.hom, coord_natural S 1 f.hom.hom]

theorem coord_param (E : Near R S) : coord S 0 _ ≫ ((param R S).app E).hom.hom = coord S 1 E.obj.obj := IsIso.hom_inv_id_assoc ..

theorem nilp (E : Near R S) : Nilp (fun _ : Unit => param R S) E := fun _ => E.2.imp fun n h => by
  suffices ∀ {G} (f : G ⟶ E.obj.obj), S.val 1 ^ n ∈ ann f → f ≫ ((param R S ^ n).app E).hom.hom = 0 by ext; simpa using this _ h
  clear h
  induction n with
  | zero => exact fun f h => by rw [eq_zero_of_one_mem (f := f) (pow_zero (S.val 1) ▸ h), zero_comp]
  | succ n ih =>
    intro G f h
    have := ih _ ((pow_succ_mem_ann (s := S.form 1)).1 h)
    refine (twist X R (-S.deg)).map_eq_zero_iff.1 (zero_of_comp_mono (coord S 0 E.obj.obj) (.trans ?_ this))
    rw [pow_succ, CatCenter.mul_app, ← coord_natural]
    change _ ≫ f ≫ ((param R S ^ n).app E).hom.hom ≫ ((param R S).app E).hom.hom = (coord S 1 G ≫ f) ≫ _
    rw [← Category.assoc f, coord_natural_assoc, Category.assoc, coord_natural S 1]
    exact _ ≫= coord_param S E

theorem near_lo {σ : Stability (FiniteComplexes X R)} (gentle : Gentle σ.toSlicing (-S.deg)) (θ E) (h : near R S E) : near R S (σ.lo θ E) :=
  (nilp S ⟨E, h⟩ ()).imp fun n z => by
  let u (z : CatCenter (Near R S)) := (σ.loMap θ (show E ⟶ E from (z.app ⟨E, h⟩).hom)).hom
  have key : coord S 1 (σ.lo θ E).obj = coord S 0 _ ≫ u (param R S) := by
    refine (FinPart.isTri_iff.1 (σ.isTri θ E)).cancel_left
      ((σ.above_hi θ E).upper.shift (-1) (by push_cast; linarith [Real.two_le_pi]) _ (gentle.below (σ.below_lo θ E))) ?_
    rw [Category.assoc, show u _ ≫ (σ.loι θ E).hom = (σ.loι θ E).hom ≫ _ from congr($(σ.loMap_ι θ _).hom), coord_natural, coord_natural_assoc]
    exact _ ≫= (coord_param S ⟨E, h⟩).symm
  suffices ∀ {G} (f : G ⟶ _), f ≫ u (param R S ^ n) = 0 → S.val 1 ^ n ∈ ann f from this _ (by simp [u, z])
  clear z
  induction n with
  | zero => exact fun f h => by simp [show f = 0 by simpa [u] using h]
  | succ n ih =>
    refine fun f h => (pow_succ_mem_ann (s := S.form 1)).2 (ih _ ((Category.assoc ..).trans ((coord_natural S 1 _).trans ?_)))
    rw [key, ← coord_natural_assoc]
    simpa [u, pow_succ', CatCenter.mul_app] using coord S 0 _ ≫= h

variable {P : Variety k} [P.Projective] (i : Map P X) [i.Linear]

theorem kills_push [i.Affine] {s : X.Form} (h : i.ring s.val = 0) (E : Cx P R) : Kills s (𝟙 ((push R i).obj E)) :=
  kills_Q (K := ((repPushforwardFunctor R i).mapHomologicalComplex _).obj E.cx) fun n => (i.push (E.cx.X n).toMod).induction
    (fun g m l => (i.toPush_fromPush ((i.push _).smul_mem s.mem l)).symm.trans (.trans (congrArg _ (Subtype.ext (by simp [h]))) (map_zero _))) (by simp +contextual)

variable [Immersion i] (e : idealOf i = .span {S.val 1}) {S i}

variable (R) in
abbrev toNear : FiniteComplexes P R ⥤ Near R S := (near R S).lift (FinPart.map (push R i)) fun E =>
  Ideal.le_radical ((mem_ann (s := S.form 1)).2 (kills_push i ((mem_idealOf i _).1 (e ▸ Ideal.mem_span_singleton_self _)) E.obj))

variable (flat : X.InjOn .univ (LinearMap.lsmul X.A X.A (S.val 1)))

include e flat in
theorem exists_pull (E : FiniteComplexes X R) : ∃ (L : FiniteComplexes P R) (η : E.obj ⟶ (push R i).obj L.obj), IsPull i η ∧ IsTri (coord S 1 E.obj) η := by
  obtain ⟨N, h⟩ := exists_degrees E.2
  replace h (j : ℤ) (l : j > N) := (h j (l.trans_le (le_abs_self j))).1
  obtain ⟨T⟩ := nonempty_tensor h
  obtain ⟨-, L, -, η, pull, t, -⟩ := (exists_restrict i N 0).choose_spec T E.2 h
  let u : X.O.twist (-S.deg) ⟶ X.O.twist 0 := ⟨LinearMap.lsmul X.A X.A (S.val 1), fun m => X.mul_mem (S.mem 1) m (by abel)⟩
  let w := Mod.lift (u ≫ X.O.twistZero.hom) (idealOf i) fun a => e ▸ Ideal.mem_span_singleton.2 ⟨a, rfl⟩
  have : IsIso (T.T.map w) := (T.isTri_onto w fun a => (Ideal.mem_span_singleton.1 (e.le a.2)).imp fun _ h => Subtype.ext h.symm).isIso_right.2 <| T.null <|
    null_submodule.2 fun a z => null_submodule.1 ((Mod.injOn_univ (f := u)).1 flat) (congrArg Subtype.val z)
  replace t : IsTri (coord S 1 E.obj) η := by
    convert t.iso_comp ((T.twist _).inv ≫ T.T.map w)
    rw [Category.assoc, Iso.eq_inv_comp, ← Functor.map_comp_assoc, show w ≫ X.O.incl _ = u ≫ X.O.twistZero.hom from rfl, Functor.map_comp_assoc, T.twist_zero,
      reassoc_of% T.mul (S.form 1) (neg_add_cancel _) u fun _ => rfl]
    rfl
  have fin := t.isExt.fin₃ (KeepsFin.fin E.2) E.2
  obtain ⟨M, h⟩ := exists_degrees fin
  refine ⟨⟨L, isFin_of_cohomologyLength P.polarises_pol 0 M (.of_forall fun n j => ?_)⟩, η, pull, t⟩
  obtain ⟨a, w⟩ := Immersion.deg (f := i) (0 + n • P.pol)
  rw [← w, ← cohomologyLength_push]
  exact ⟨cohomologyLength_ne_top fin a j, fun l => (h j l).2 a⟩

include flat in
theorem exists_isFibre : ∃ L, IsFibre (fun _ : Unit => param R S) (toNear R e) L := by
  choose L η pull t using fun E : Near R S => exists_pull e flat E.obj
  let q (E : Near R S) (G : FiniteComplexes P R) : (L E ⟶ G) ≃ (E ⟶ (toNear R e).obj G) :=
    (isFin _).fullyFaithfulι.homEquiv.trans ((Equiv.ofBijective _ (pull E G.obj)).trans ⟨fun f => homMk (homMk f), (·.hom.hom), fun _ => rfl, fun _ => rfl⟩)
  have natural E G G' (g : G ⟶ G') h : q E G' (h ≫ g) = q E G h ≫ (toNear R e).map g := by
    ext; exact (η E ≫= (push R i).map_comp h.hom g.hom).trans (Category.assoc ..).symm
  let j := Adjunction.adjunctionOfEquivLeft q natural
  let _ := j.leftAdjointCommShift ℤ
  have := j.commShift_of_rightAdjoint ℤ
  have := j.isTriangulated_leftAdjoint
  have unit (E : Near R S) : Koszul (fun _ : Unit => param R S) (homMk (homMk (η E)) : E ⟶ (toNear R e).obj (L E)) :=
    Category.id_comp (homMk (homMk (η E)) : E ⟶ (toNear R e).obj (L E)) ▸
      .cone () (.iso (𝟙 E) inferInstance) ((isTri_map_iff (near R S).ι).1 (FinPart.isTri_iff.2 ((t E).iso_comp (inv (coord S 0 E.obj.obj)))))
  refine ⟨L, fun E _ => ?_, fun {E} z => ?_, fun x => x.map (Adjunction.leftAdjointOfEquiv q natural), fun E => ⟨_, unit E⟩,
    fun E => ⟨_, (q _ E).symm (𝟙 _), unit _, (q _ E).apply_symm_apply _⟩⟩
  · have := kills_iff_mulFormInto.1 (kills_push i (s := S.form 1) ((mem_idealOf i _).1 (e ▸ Ideal.mem_span_singleton_self _)) E.obj)
    ext; exact (_ ≫= (Category.comp_id _).symm.trans this).trans comp_zero
  · exact FinPart.isZero_iff.2 (Cx.isZero_iff.2 ((Immersion.deg (f := i)).forall.2 fun a j =>
      (cohomologyLength_push i E.obj a j).symm.trans (Cx.isZero_iff.1 (((near R S).ι ⋙ (isFin _).ι).map_isZero z) a j)))

end GaussianCohomology.Lift.Sections
