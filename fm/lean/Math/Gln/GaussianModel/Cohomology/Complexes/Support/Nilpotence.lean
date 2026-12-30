import Gln.GaussianModel.Cohomology.Complexes.Support.Defs

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function RamanujanBound RamanujanBound.Variety Cx
open HomologicalComplex (singleMapHomologicalComplex natTransMapHomologicalComplex_app_single_obj)
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R]
  {A B C E F G : Cx X R} {L M N : X.Rep R} {K : CochainComplex (X.Rep R) ℤ} {s : X.Form} {a : X.G} {j : ℤ} {J : Ideal X.A}

variable (R) in
def coMul (s : X.Form) : twistF R (-s.deg) ⟶ 𝟭 _ := mulFormNatTrans R s _ 0 (neg_add_cancel _) ≫ ⟨fun M => M.twistZero.hom, fun _ _ _ => rfl⟩

theorem kills_from_of (u : (of X R).obj M ⟶ F) : Kills s u ↔ (of X R).map ((coMul R s).app M) ≫ u = 0 := by
  have : mulFormInto s ((of X R).obj M) = (Q X R).map (((coMul R s).mapHomologicalComplex _).app ((HomologicalComplex.single _ _ 0).obj M)) :=
    ((Q X R).map_comp ..).symm
  rw [kills_iff_mulFormInto, this, natTransMapHomologicalComplex_app_single_obj, HomologicalComplex.singleMapHomologicalComplex_id_inv_app,
    Functor.map_comp, Category.assoc, Preadditive.IsIso.comp_left_eq_zero]; rfl

theorem kills_of : Kills s (𝟙 ((of X R).obj M)) ↔ (of X R).map (M.mul s) = 0 := by
  rw [kills_iff (zero_add _), CategoryTheory.Functor.map_id, Category.id_comp]
  change (Q X R).map (((mulFormNatTrans R s 0 _ _).mapHomologicalComplex _).app ((HomologicalComplex.single _ _ 0).obj M)) = 0 ↔ _
  rw [natTransMapHomologicalComplex_app_single_obj, Functor.map_comp, Functor.map_comp, Preadditive.IsIso.comp_left_eq_zero,
    Preadditive.IsIso.comp_right_eq_zero, ← Preadditive.IsIso.comp_left_eq_zero ((of X R).map M.twistZero.hom) ((of X R).map (M.mul s)), ← Functor.map_comp]; rfl

theorem of_map_eq_zero (u : M ⟶ N) : (of X R).map u = 0 ↔ negligible X R (Abelian.image u) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let q := Serre.q (negligible X R)
    let S := HomologicalComplex.single (X.Rep R) (.up ℤ) 0
    let e := HomologicalComplex.homologyFunctorSingleIso (X.Rep R) (.up ℤ) 0
    have := (Serre.isIso_q _ _).2 (isoModSerre_toCohomology (S.obj N) 0)
    have z : u ≫ e.inv.app N ≫ (toH X R 0).app (S.obj N) = 0 := ((e.inv ≫ Functor.whiskerLeft S (toH X R 0)).naturality u).trans
      ((_ ≫= ((H X R 0).congr_map h).trans (Functor.map_zero ..)).trans comp_zero)
    exact (ObjectProperty.SerreClassLocalization.map_eq_zero_iff q _ u).1 <|
      zero_of_comp_mono (q.map (e.inv.app N) ≫ q.map ((toH X R 0).app (S.obj N))) (by simpa only [q.map_comp, q.map_zero] using q.congr_map z)
  · rw [← Abelian.image.fac u, Functor.map_comp, (Derived.isZero_of_iff.2 h).eq_zero_of_src ((of X R).map _), comp_zero]

theorem kills_of_torsion (h : ∀ m : M, s.val • m ∈ X.torsion M) : Kills s (𝟙 ((of X R).obj M)) := by
  have z : IsZero ((of X R).obj (Variety.Rep.image (M.mul s))) := Derived.isZero_of_iff.2 <| negligible_of_torsion <| by
    rintro ⟨_, m, rfl⟩; exact (map_mem_torsion_iff (Submodule.injective_subtype _)).1 (h m)
  rw [kills_of, show M.mul s = Variety.Rep.toImage (M.mul s) ≫ Variety.Rep.fromImage _ from rfl, Functor.map_comp,
    z.eq_zero_of_src ((of X R).map _), comp_zero]

def sec (u : (of X R).obj L ⟶ E) : L ⟶ (Γ X R).obj E := (toΓ X R).app L ≫ (Γ X R).map u

theorem sec_comp (v : M ⟶ L) (u : (of X R).obj L ⟶ E) : sec ((of X R).map v ≫ u) = v ≫ sec u := by
  rw [sec, Functor.map_comp]; exact ((toΓ X R).naturality_assoc v _).symm

theorem sec_zero : sec (0 : (of X R).obj L ⟶ E) = 0 := by rw [sec, Functor.map_zero, comp_zero]

theorem Kills.sec {u : (of X R).obj L ⟶ E} (h : Kills s u) (l : L) : s.val • sec u l = 0 := by
  have := sec_comp ((coMul R s).app L) u
  rw [(kills_from_of u).1 h, sec_zero] at this
  exact ((Cut.sec u).hom.map_smul s.val l).symm.trans (congrArg (fun v : L.twist _ ⟶ _ => v l) this).symm

theorem kills_of_sec [CategoryTheory.Projective (L.twist (-s.deg))] {u : (of X R).obj L ⟶ E} (h : ∀ l : L, s.val • sec u l = 0) : Kills s u :=
  (kills_from_of u).2 <| (toΓ_bijective (L.twist (-s.deg)) E).1 <| (sec_comp ((coMul R s).app L) u).trans 
    (.trans (b := 0) (Variety.Rep.hom_ext fun (l : L) => ((sec u).hom.map_smul s.val l).trans (h l)) sec_zero.symm)

omit [X.Projective] [Norm R] [Neumann R] in
theorem exists_fromFree {m : M} (h : m ∈ M.deg a) : ∃ (v : X.freeOn R R (-a) ⟶ M) (l : _), v l = m :=
  ⟨M.fromFree (.toSpanSingleton R _ ⟨m, h⟩), (1 : X.A) ⊗ₜ 1, (M.fromFree_tmul ..).trans (by simp)⟩

theorem smul_H {f : E ⟶ F} {x : X.A} (h : x ∈ ann f) (m : (H X R j).obj E) : x • (H X R j).map f m = 0 := by
  refine le_of_forms (J := Ideal.torsionOf X.A _ ((H X R j).map f m)) (fun s h => ?_) h
  change s.val • (H X R j).map f m = 0
  induction m using ((H X R j).obj E).toMod.induction with
  | add _ _ p q => rw [map_add, smul_add, p, q, add_zero]
  | mem a m d =>
    obtain ⟨v, l, rfl⟩ := exists_fromFree d
    obtain ⟨u, rfl⟩ := (toΓ_bijective _ (E⟦j⟧)).2 v
    have := (((mem_ann.1 h).shift j).left u).sec l
    rwa [sec, Functor.map_comp] at this

theorem ann_le_annihilator (E : Cx X R) (j : ℤ) : ann (𝟙 E) ≤ Module.annihilator X.A ((H X R j).obj E) :=
  fun _ h => Module.mem_annihilator.2 fun m => by simpa using smul_H h m

theorem H_eq_zero (h : ∀ i, j - (X.width + 1) ≤ i → i ≤ j → E.ExactAt i) (m : (H X R j).obj E) : m = 0 :=
  ((H X R j).obj E).toMod.induction (fun a m d => congrArg Variety.Rep.Part.val ((cohomologyDim_eq_zero_iff.1 ((polar X).cohomologyLength_eq_zero_of_exactAt h a)).elim ⟨m, d⟩ 0))
    (by simp +contextual) m

theorem le_annAt (E : Cx X R) (j : ℤ) : Module.annihilator X.A ((H X R j).obj E) ≤ annAt E j :=
  le_of_forms fun _ h => mem_ann.2 (kills_of_torsion fun m => Module.mem_annihilator.1 h m ▸ zero_mem _)

theorem ann_le_annAt (E : Cx X R) (j : ℤ) : ann (𝟙 E) ≤ annAt E j := (ann_le_annihilator E j).trans (le_annAt E j)

theorem ann_of_congr (u : M ⟶ N) (h : (negligible X R).isoModSerre u) : ann (𝟙 ((of X R).obj M)) = ann (𝟙 ((of X R).obj N)) :=
  ann_congr (@asIso _ _ _ _ _ ((Derived.isIso_of_iff u).2 h))

theorem annAt_Q (K : CochainComplex (X.Rep R) ℤ) (j : ℤ) : annAt ((Q X R).obj K) j = ann (𝟙 ((of X R).obj (K.homology j))) :=
  (ann_of_congr _ (isoModSerre_toCohomology K j)).symm

theorem mem_annAt_Q (h : ∀ m : K.homology j, s.val • m ∈ X.torsion (K.homology j)) : s.val ∈ annAt ((Q X R).obj K) j :=
  annAt_Q K j ▸ mem_ann.2 (kills_of_torsion h)

theorem annAt_congr (e : E ≅ F) (j : ℤ) : annAt E j = annAt F j := ann_congr ((H X R j ⋙ of X R).mapIso e)

theorem annAt_shift (E : Cx X R) (n j : ℤ) : annAt (E⟦n⟧) j = annAt E (j + n) := ann_congr ((of X R).mapIso ((HShift X R n j _ (add_comm ..)).app E))

theorem annAt₁₂ (t : IsExt A B C) (h : C.ExactAt (j - 1)) (h' : C.ExactAt j) : annAt A j = annAt B j := by
  obtain ⟨f, g, t⟩ := t
  obtain ⟨δ, -, e⟩ := exists_δ t (sub_add_cancel j 1)
  let q := Serre.q (negligible X R)
  have ex {L M N : X.Rep R} {u : L ⟶ M} {v : M ⟶ N} (e : Exact u.hom v.hom) := ((exact_rep ⟨u, v, comp_eq_zero e⟩).2 e).map q
  have : Mono (q.map ((H X R j).map f)) := (ex e).mono_g (((Serre.isZero_q _).2 (exactAt_iff.1 h)).eq_of_src ..)
  have : Epi (q.map ((H X R j).map f)) := (ex (H_exact t j)).epi_f (((Serre.isZero_q _).2 (exactAt_iff.1 h')).eq_of_tgt ..)
  exact ann_of_congr _ ((Serre.isIso_q ..).1 (isIso_of_mono_of_epi (q.map ((H X R j).map f))))

theorem annAt₂₃ (t : IsExt A B C) (h : A.ExactAt j) (h' : A.ExactAt (j + 1)) : annAt B j = annAt C j := annAt₁₂ t.rot (by simpa) (by simpa)

theorem annAt_single (h : ∀ i ≠ j, E.ExactAt i) : annAt E j = ann (𝟙 E) := by
  obtain ⟨e⟩ := nonempty_iso_H (E := E⟦j⟧) fun i n => Derived.exactAt_shift.2 (h _ (by omega))
  rw [← ann_id_shift E j, ann_congr e, ← annAt, annAt_shift, zero_add]

theorem pow_le_ann {a b : ℤ} (n : ℕ) (e : a + n = b) (h : ∀ j > a, j ≤ b → J ≤ annAt E j) (u : F ⟶ E) (v : E ⟶ G) (lo : ∀ j > b, F.ExactAt j)
    (hi : ∀ j ≤ a, G.ExactAt j) : J ^ n ≤ ann (u ≫ v) := by
  induction n generalizing F b with
  | zero => simp [Derived.perp a (fun j _ => lo j (by omega)) hi (u ≫ v)]
  | succ n ih =>
    obtain ⟨A, A', ⟨f, _, t⟩, p, p'⟩ := E.exists_trunc b
    obtain ⟨u, rfl⟩ := t.lift u (Derived.perp b lo p' _)
    obtain ⟨B', B, ⟨i, q, t'⟩, r', r⟩ := A.exists_trunc (b - 1)
    rw [pow_succ', Category.assoc]
    refine (Ideal.mul_mono (le_trans ?_ (ann_tgt_le _)) ?_).trans (ann_ghost t' u (f ≫ v))
    · rw [← annAt_single (j := b) fun j n => n.lt_or_gt.elim (fun _ => r j (by omega)) fun l => .ext t'.isExt.rot (p j l) (Derived.exactAt_shift.2 (r' _ (by omega))),
        ← annAt₂₃ t'.isExt (r' _ (by omega)) (r' _ (by omega)), annAt₁₂ t.isExt (p' _ (by omega)) (p' _ le_rfl)]
      exact h b (by omega) le_rfl
    · simpa using ih (b := b - 1) (by omega) (fun j l _ => h j l (by omega)) (i ≫ f) r'

theorem pow_le_annihilator (h : ∀ i, j - (X.width + 1) ≤ i → i ≤ j → J ≤ annAt E i) : J ^ (X.width + 2) ≤ Module.annihilator X.A ((H X R j).obj E) := by
  refine fun x z => Module.mem_annihilator.2 <| ((H X R j).obj E).toMod.induction (fun a m d => ?_) (by simp +contextual)
  obtain ⟨A, G, ⟨f, g, t⟩, lo, hi⟩ := E.exists_trunc (j - (X.width + 2))
  obtain ⟨v, l, e⟩ := exists_fromFree d
  obtain ⟨u, rfl⟩ := (unit_bijective _ E j).2 v
  have := smul_H (pow_le_ann (b := j) _ (by simp) (fun i _ => h i (by omega)) u g
    (fun i _ => Derived.exactAt_shift.2 (Derived.exactAt_of _ (by omega))) hi z) ((unit X R j).app _ l)
  obtain ⟨n, w⟩ := (H_exact t j (x • m)).1 (by rw [map_smul, ← e]; rwa [Functor.map_comp] at this)
  rw [← w, H_eq_zero (fun i _ _ => lo i (by omega)) n, map_zero]

theorem supp_H_subset (h : ∀ i, j - (X.width + 1) ≤ i → i ≤ j → J ≤ annAt E i) : X.supp ((H X R j).obj E) ⊆ X.zeros J := by
  rw [← zeros_pow (n := X.width + 2) (by omega)]; exact supp_subset_zeros (pow_le_annihilator h)

variable (f : Map Y X) [f.Linear] [Immersion f]

omit [X.Projective] [Y.Projective] in
theorem negligible.of_push {M : Y.Rep R} (h : negligible X R (M.push f)) : negligible Y R M := (Immersion.deg (f := f)).forall.2 fun a =>
  h.part (M.pushPart f a).symm.toLinearMap fun n t => by
    rw [← (M.pushPart f a).apply_symm_apply n]; exact f.mem_torsion (f.fromPush M.toMod) t

theorem of_map_eq_zero_of_ker {u : L ⟶ M} {v : L ⟶ N} (c : ∀ l, u l = 0 → v l = 0) (h : (of X R).map u = 0) : (of X R).map v = 0 := by
  have z := Derived.isZero_of_iff.2 ((negligible X R).prop_of_iso (Abelian.coimageIsoImage _).symm ((of_map_eq_zero _).1 h))
  rw [← cokernel.π_desc (kernel.ι u) v (Variety.Rep.hom_ext fun m => c _ congr($(kernel.condition u) m)), Functor.map_comp,
    z.eq_zero_of_src ((of X R).map _), comp_zero]

theorem mem_annAt_push (P : Cx Y R) : s.val ∈ annAt ((push R f).obj P) j ↔ f.ring s.val ∈ annAt P j := by
  obtain ⟨K, rfl⟩ := P.exists_Q
  rw [show annAt ((push R f).obj ((Q Y R).obj K)) j = ann (𝟙 ((of X R).obj ((K.homology j).push f))) from
    (annAt_Q _ j).trans (ann_congr ((of X R).mapIso ((Serre.homologyIso (repPushforwardFunctor R f) j).app K))), annAt_Q]
  generalize K.homology j = M
  have := (repPushforwardFunctor R f).preservesFiniteLimits_of_preservesHomology
  have := (repPushforwardFunctor R f).preservesFiniteColimits_of_preservesHomology
  have e : (f.push M.toMod).mul s ≫ (f.pushTwist M.toMod s.deg).hom = f.pushMap (M.toMod.mul (f.form s)) := f.push_ext fun m =>
    ((f.fromPush_pushTwist ..).trans ((f.fromPush M.toMod).map_smulₛₗ s.val m)).trans (f.fromPush_pushMap (M.toMod.mul (f.form s)) m).symm
  have c (m : f.push M.toMod) : f.pushMap (M.toMod.mul (f.form s)) m = 0 ↔ s.val • m = 0 := e ▸ map_eq_zero_iff _ ((Mod.mono_iff (f.pushTwist M.toMod s.deg).hom).1 inferInstance)
  rw [mem_ann, kills_of]
  refine .trans (b := (of X R).map ((repPushforwardFunctor R f).map (M.mul (f.form s))) = 0) ⟨of_map_eq_zero_of_ker fun m => (c m).2, of_map_eq_zero_of_ker fun m => (c m).1⟩
    (.trans ?_ ((mem_ann (s := f.form s)).trans kills_of).symm)
  rw [of_map_eq_zero, of_map_eq_zero, ← (negligible X R).prop_iff_of_iso (Abelian.PreservesImage.iso (repPushforwardFunctor R f) (M.mul (f.form s)))]
  exact ⟨.of_push f, .push f⟩

theorem le_annAt_push [X.Homog J] {P : Cx Y R} : J ≤ annAt ((push R f).obj P) j ↔ J.map f.ring ≤ annAt P j := by
  rw [Ideal.map_le_iff_le_comap]
  exact ⟨fun h => le_of_forms fun _ m => (mem_annAt_push f P).1 (h m), fun h => le_of_forms fun _ m => (mem_annAt_push f P).2 (h m)⟩

end GaussianCohomology.Cut
