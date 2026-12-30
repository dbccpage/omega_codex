import Gln.GaussianModel.Cohomology.Complexes.Defs

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function RamanujanBound RamanujanBound.Variety Cx
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R]
  {A B C E F G : Cx X R} {s t : X.Form} {a b c a' b' g : X.G} {f : E ⟶ F}

private theorem strict {K L L' M : CochainComplex (X.Rep R) ℤ} (u : K ⟶ L) (v : L ⟶ M) (u' : K ⟶ L') (v' : L' ⟶ M)
    (e : ∀ n m, v.f n (u.f n m) = v'.f n (u'.f n m)) : (Q X R).map u ≫ (Q X R).map v = (Q X R).map u' ≫ (Q X R).map v' := by
  simp only [← Functor.map_comp]; exact congrArg _ (HomologicalComplex.hom_ext _ _ fun n => Variety.Rep.hom_ext (e n))

@[reassoc] theorem mul_comp_mul (e : a + s.deg = b) (e' : b + t.deg = c) (e'' : a + (s * t).deg = c) (E : Cx X R) :
    (mul R s a b e).app E ≫ (mul R t b c e').app E = (mul R (s * t) a c e'').app E :=
  ((Q X R).map_comp ..).symm.trans <| (Q X R).congr_map <| HomologicalComplex.hom_ext _ _ fun n => Variety.Rep.hom_ext fun (m : E.cx.X n) =>
    (smul_comm t.val s.val m).trans (smul_smul ..)

@[reassoc] theorem twist_map_mul (e : a + s.deg = b) (e' : a' + s.deg = b') (h : a + g = a') (h' : b + g = b') (E : Cx X R) :
    (twist X R g).map ((mul R s a b e).app E) ≫ (twistAdd X R b g b' h').hom.app E = (twistAdd X R a g a' h).hom.app E ≫ (mul R s a' b' e').app E := by
  refine (Derived.derive_map _ _ (twistF R g) (((mulFormNatTrans R s a b e).mapHomologicalComplex _).app E.cx) =≫ _).trans ?_
  exact strict _ _ _ _ fun _ _ => rfl

@[reassoc] theorem mul_twist (e : a + s.deg = b) (e' : a' + s.deg = b') (h : g + a = a') (h' : g + b = b') (E : Cx X R) :
    (mul R s a b e).app ((twist X R g).obj E) ≫ (twistAdd X R g b b' h').hom.app E = (twistAdd X R g a a' h).hom.app E ≫ (mul R s a' b' e').app E :=
  strict _ _ _ _ fun _ _ => rfl

def Kills (s : X.Form) (f : E ⟶ F) : Prop := ∃ a b e, (twist X R a).map f ≫ (mul R s a b e).app F = 0

theorem Kills.eq (h : Kills s f) (e : a + s.deg = b) : (twist X R a).map f ≫ (mul R s a b e).app F = 0 := by
  obtain ⟨c, d, e', z⟩ := h
  have p : c + (a - c) = a := by abel
  have := (twist X R (a - c)).congr_map z =≫ (twistAdd X R d (a - c) b (by grind)).hom.app F
  rw [Functor.map_comp, Category.assoc, twist_map_mul e' e p, Functor.map_zero, zero_comp] at this
  exact zero_of_epi_comp ((twistAdd X R c _ a p).hom.app E) (((twistAdd X R c _ a p).hom.naturality_assoc f _).symm.trans this)

theorem kills_iff (e : a + s.deg = b) : Kills s f ↔ (twist X R a).map f ≫ (mul R s a b e).app F = 0 := ⟨(·.eq e), fun h => ⟨_, _, e, h⟩⟩

theorem kills_iff_times : Kills s f ↔ f ≫ (times R s).app F = 0 := by
  rw [kills_iff (zero_add _), ← Preadditive.IsIso.comp_left_eq_zero ((twistZero X R).inv.app E), ← (twistZero X R).inv.naturality_assoc]; rfl

def mulFormInto (s : X.Form) (E : Cx X R) : (twist X R (-s.deg)).obj E ⟶ E := (mul R s _ 0 (neg_add_cancel _)).app E ≫ (twistZero X R).hom.app E

theorem mulFormInto_comp (f : E ⟶ F) :
    mulFormInto s E ≫ f = ((twist X R (-s.deg)).map f ≫ (mul R s _ 0 (neg_add_cancel _)).app F) ≫ (twistZero X R).hom.app F :=
  ((mul R s _ 0 (neg_add_cancel _) ≫ (twistZero X R).hom).naturality f).symm.trans (Category.assoc ..).symm

theorem kills_iff_mulFormInto : Kills s f ↔ mulFormInto s E ≫ f = 0 := by rw [mulFormInto_comp, Preadditive.IsIso.comp_right_eq_zero, ← kills_iff]

theorem Kills.left (h : Kills s f) (u : G ⟶ E) : Kills s (u ≫ f) := by rw [kills_iff_times] at h ⊢; rw [Category.assoc, h, comp_zero]

theorem Kills.right (h : Kills s f) (u : F ⟶ G) : Kills s (f ≫ u) := by rw [kills_iff_mulFormInto] at h ⊢; rw [reassoc_of% h, zero_comp]

@[simp] theorem kills_iso_comp (u : G ⟶ E) [IsIso u] : Kills s (u ≫ f) ↔ Kills s f := ⟨fun h => by simpa using h.left (inv u), (·.left u)⟩

@[simp] theorem kills_comp_iso (u : F ⟶ G) [IsIso u] : Kills s (f ≫ u) ↔ Kills s f := ⟨fun h => by simpa using h.right (inv u), (·.right u)⟩

theorem kills_mul : Kills (s * t) f ↔ Kills t (mulFormInto s E ≫ f) := by
  have e : -s.deg + (s * t).deg = t.deg := by simp
  rw [mulFormInto_comp, kills_comp_iso, kills_iff e, kills_iff (zero_add _), Iff.comm,
    ← Preadditive.IsIso.comp_right_eq_zero _ ((twistAdd X R 0 t.deg _ (zero_add _)).hom.app F), Functor.map_comp, Category.assoc, Category.assoc,
    mul_twist _ (zero_add _) (zero_add 0), twist_map_mul_assoc _ (neg_add_cancel _) (add_zero _), mul_comp_mul _ _ e,
    ← Functor.comp_map, NatTrans.naturality_assoc, Preadditive.IsIso.comp_left_eq_zero]

theorem Kills.of_zero (s : X.Form) (h : f = 0) : Kills s f := by rw [kills_iff_mulFormInto, h, comp_zero]

theorem Kills.mul (h : Kills s f) (t : X.Form) : Kills (s * t) f := kills_mul.2 (.of_zero _ (kills_iff_mulFormInto.1 h))

theorem Kills.shift (h : Kills s f) (n : ℤ) : Kills s (f⟦n⟧') := by
  obtain ⟨K, rfl⟩ := E.exists_Q
  obtain ⟨L, rfl⟩ := F.exists_Q
  obtain ⟨Y, u, v, _, e⟩ := Derived.exists_left_fraction f
  let τ := (mulFormNatTrans R s 0 _ rfl).mapHomologicalComplex (.up ℤ)
  let T := (twistF R (0 : X.G)).mapHomologicalComplex (.up ℤ)
  have c {K L} (u : K ⟶ L) : Kills s ((Q X R).map u) ↔ (Q X R).map (T.map u ≫ τ.app L) = 0 := by
    rw [kills_iff (a := 0) rfl, show (twist X R 0).map ((Q X R).map u) = _ from Derived.derive_map .., Functor.map_comp]; rfl
  have z := (c u).1 (e ▸ h.right _)
  rw [← kills_comp_iso (((Q X R).map v)⟦n⟧'), ← Functor.map_comp, e, ← kills_iso_comp (((Q X R).commShiftIso n).hom.app K),
    ← Functor.commShiftIso_hom_naturality, kills_comp_iso, c, NatTrans.app_shift, Functor.commShiftIso_hom_naturality_assoc, ← Functor.map_comp_assoc]
  have : (Q X R).map ((T.map u ≫ τ.app Y)⟦n⟧') = 0 :=
    zero_of_comp_mono (((Q X R).commShiftIso n).hom.app _) (by rw [Functor.commShiftIso_hom_naturality, z, Functor.map_zero, comp_zero])
  rw [(Q X R).map_comp, (Q X R).map_comp, this, zero_comp, comp_zero]

theorem kills_Q {K : CochainComplex (X.Rep R) ℤ} (h : ∀ n (m : K.X n), s.val • m = 0) : Kills s (𝟙 ((Q X R).obj K)) :=
  have : (mul R s 0 _ rfl).app ((Q X R).obj K) = 0 :=
    ((Q X R).congr_map (g := 0) (HomologicalComplex.hom_ext _ _ fun n => Variety.Rep.hom_ext (h n))).trans (Functor.map_zero ..)
  ⟨0, _, rfl, by rw [this, comp_zero]⟩

private theorem kills_zero (h : s.val = 0) : Kills s f := by
  obtain ⟨K, rfl⟩ := F.exists_Q
  simpa using (kills_Q (s := s) (K := K) (by simp [h])).left f

private theorem kills_add {x y : X.A} (p : Kills ⟨g, _, X.O.proj_mem g x⟩ f) (q : Kills ⟨g, _, X.O.proj_mem g y⟩ f) :
    Kills ⟨g, _, X.O.proj_mem g (x + y)⟩ f := by
  have : (mul R ⟨g, _, X.O.proj_mem g (x + y)⟩ 0 _ rfl).app F =
      (mul R ⟨g, _, X.O.proj_mem g x⟩ 0 (0 + g) rfl).app F + (mul R ⟨g, _, X.O.proj_mem g y⟩ 0 (0 + g) rfl).app F :=
    .trans ((Q X R).congr_map (HomologicalComplex.hom_ext _ _ fun n => Variety.Rep.hom_ext fun (m : F.cx.X n) =>
      congr($(map_add (X.O.proj g) x y) • m).trans (add_smul ..))) (Functor.map_add _)
  exact ⟨0, _, rfl, by rw [this, Preadditive.comp_add, p.eq, q.eq, add_zero]⟩

def ann (f : E ⟶ F) : Ideal X.A where
  carrier := {x | ∀ g, Kills ⟨g, _, X.O.proj_mem g x⟩ f}
  zero_mem' _ := kills_zero (map_zero _)
  add_mem' p q g := kills_add (p g) (q g)
  smul_mem' c x p g := by
    induction c using X.O.induction with
    | add a b p q => rw [add_smul]; exact kills_add p q
    | mem h c m => convert (p (g - h)).mul ⟨h, c, m⟩ using 1; exact Form.ext (by simp) ((X.O.proj_smul m ..).trans (mul_comm ..))

theorem mem_ann : s.val ∈ ann f ↔ Kills s f := by
  have e : ⟨s.deg, _, X.O.proj_mem _ s.val⟩ = s := Form.ext rfl (X.O.proj_of_mem s.mem)
  refine ⟨fun h => e ▸ h _, fun h g => ?_⟩
  obtain rfl | n := eq_or_ne s.deg g
  exacts [e.symm ▸ h, kills_zero (X.O.proj_of_ne s.mem n)]

instance : X.Homog (ann f) := .of_mod <| X.O.homog_of_proj fun g x h => (mem_ann (s := ⟨g, _, X.O.proj_mem g x⟩)).2 (h g)

theorem ann_le {u : A ⟶ B} (h : ∀ s, Kills s f → Kills s u) : ann f ≤ ann u := fun _ p g => h _ (p g)

theorem ann_le_left (u : G ⟶ E) (f : E ⟶ F) : ann f ≤ ann (u ≫ f) := ann_le fun _ h => h.left u

theorem ann_le_right (f : E ⟶ F) (u : F ⟶ G) : ann f ≤ ann (f ≫ u) := ann_le fun _ h => h.right u

theorem ann_src_le (f : E ⟶ F) : ann (𝟙 E) ≤ ann f := by simpa using ann_le_right (𝟙 E) f

theorem ann_tgt_le (f : E ⟶ F) : ann (𝟙 F) ≤ ann f := by simpa using ann_le_left f (𝟙 F)

@[simp] theorem ann_zero : ann (0 : E ⟶ F) = ⊤ := eq_top_iff.2 fun _ _ _ => .of_zero _ rfl

@[simp] theorem ann_iso_comp (u : G ⟶ E) [IsIso u] (f : E ⟶ F) : ann (u ≫ f) = ann f := le_antisymm (ann_le (by simp)) (ann_le_left ..)

@[simp] theorem ann_comp_iso (f : E ⟶ F) (u : F ⟶ G) [IsIso u] : ann (f ≫ u) = ann f := le_antisymm (ann_le (by simp)) (ann_le_right ..)

theorem ann_congr (e : E ≅ F) : ann (𝟙 E) = ann (𝟙 F) := by rw [← ann_comp_iso (𝟙 E) e.hom, ← ann_iso_comp e.hom (𝟙 F), Category.id_comp, Category.comp_id]

@[simp] theorem ann_shift (f : E ⟶ F) (n : ℤ) : ann (f⟦n⟧') = ann f :=
  le_antisymm (ann_le fun _ h => by simpa only [shift_shift_neg', kills_iso_comp, kills_comp_iso] using h.shift (-n)) (ann_le fun _ h => h.shift n)

@[simp] theorem ann_id_shift (E : Cx X R) (n : ℤ) : ann (𝟙 (E⟦n⟧)) = ann (𝟙 E) := by rw [← ann_shift (𝟙 E) n, CategoryTheory.Functor.map_id]

theorem ann_ghost {f : A ⟶ B} {g : B ⟶ C} (T : IsTri f g) (u : E ⟶ B) (v : B ⟶ F) : ann (u ≫ g) * ann (f ≫ v) ≤ ann (u ≫ v) :=
  Ideal.mul_le.2 fun x hx => le_of_forms (J := Submodule.comap (LinearMap.mulLeft X.A x) (ann (u ≫ v))) fun t ht =>
    le_of_forms (J := Submodule.comap (LinearMap.mulRight X.A t.val) (ann (u ≫ v))) (fun s hs => mem_ann (s := s * t).2 <| by
      obtain ⟨w, e⟩ := T.lift (mulFormInto s E ≫ u) (by simpa using kills_iff_mulFormInto.1 (mem_ann.1 hs))
      rw [kills_mul, ← reassoc_of% e]; exact (mem_ann.1 ht).left w) hx

theorem ann_ext : IsExt A B C → ann (𝟙 C) * ann (𝟙 A) ≤ ann (𝟙 B) := fun ⟨_, _, T⟩ =>
  (Ideal.mul_mono (ann_tgt_le _) (ann_src_le _)).trans ((ann_ghost T (𝟙 B) (𝟙 B)).trans (by rw [Category.id_comp]))

def Derived.supp (E : Cx X R) : Set X.Point := X.zeros (ann (𝟙 E))

end GaussianCohomology.Cut
