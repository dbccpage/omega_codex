import Gln.GaussianModel.Cohomology.Classes.BaseChange.Basic
import Gln.GaussianModel.Cohomology.Classes.Sheaf.ExactSequences
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Pullback

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function GaussianCohomology TensorProduct

variable {k K : Type} [Field k] [Field K] {X : Variety k} {Y : Variety K} {Λ Λ' N U : Type} [Ring Λ] [Algebra k Λ] [Ring Λ'] [Algebra K Λ']
  [Ring N] [Algebra k N] [Ring U] [Algebra k U] {E F G : X.Rep Λ} {g h : X.G}

theorem Map.Ground.polarises {f : Map Y X} {σ : k →+* K} (c : f.Ground σ) (hh : X.Polarises h) : Y.Polarises (f.deg h) :=
  ⟨hh.ample.comap f c.bijective.2, fun {n b} l m => c.deg_induction (P := (· ∈ Y.irr.radical)) (b := b) (d := n • h) (by rwa [map_nsmul])
    (fun _ m => Ideal.radical_le_radical_iff.2 c.irr_le (Ideal.map_radical_le _ (Ideal.mem_map_of_mem _ (hh.irrelevant l m))))
    (fun a _ => Submodule.smul_of_tower_mem _ a) fun _ _ => add_mem⟩

namespace Rep

theorem IsMap.congr {φ : Λ →ₐ[k] N} {E' F' : X.Rep N} {u : E.toMod ⟶ E'.toMod} {v : F.toMod ⟶ F'.toMod} (c : IsMap φ E E' u) (p : E ⟶ F) (p' : E' ⟶ F')
    (b : Bijective p.hom) (b' : Bijective p'.hom) (e : ∀ m, v (p m) = p' (u m)) : IsMap φ F F' v :=
  ⟨c.induces.congr p.hom.toAddMonoidHom p'.hom.toAddMonoidHom b b' p.comm p'.comm e⟩

namespace CechChange
variable (E) (V : X.Mod) (i : ℕ)

scoped instance : V.tensorLeft.Linear k := ⟨fun u c => Mod.hom_injective (ext' fun x m => tmul_smul c x (u m))⟩

abbrev left : X.Rep Λ := ⟨V.tensor E.toMod, E.actOn V.tensorLeft, (E.apply V.tensorLeft).act_mem⟩

def swap : E.tensor V ⟶ left E V :=
  ⟨(Mod.tensorComm ..).hom, fun _ x => x.inductionOn (fun _ _ => rfl) fun _ _ a b => by simp only [map_add, a, b]⟩

abbrev d : left E (X.cech.K i) ⟶ left E (X.cech.K (i + 1)) := ⟨Mod.tensorMap (X.cech.d i) (𝟙 _), fun r => X.d_lTensor i (E.act r)⟩

abbrev cls : ker (d E i) ⟶ E.H i := ⟨⟨X.cls i E, fun h => ⟨_, h, rfl⟩⟩, fun _ _ => rfl⟩

def boundary : left E (X.cech.K i) ⟶ ker (d E (i + 1)) := lift (d E i) fun m => Cech.d_coboundary (i := i + 1) ⟨m, rfl⟩

theorem bijective : Bijective (cls E 0).hom :=
  ⟨(injective_iff_map_eq_zero _).2 fun _ e => Subtype.ext ((cls_eq_zero (i := 0)).1 e), cls_surjective⟩

theorem exact : Exact (boundary E i).hom (cls E (i + 1)).hom := fun _ =>
  (cls_eq_zero (i := i + 1)).trans ⟨fun ⟨m, e⟩ => ⟨m, Subtype.ext e⟩, fun ⟨m, e⟩ => ⟨m, congrArg Subtype.val e⟩⟩

end CechChange

open CechChange in
protected theorem IsMap.H {φ : Λ →ₐ[k] N} {E' : X.Rep N} {u : E.toMod ⟶ E'.toMod} [RegularRing Λ] (c : IsMap φ E E' u) (i : ℕ) :
    IsMap φ (E.H i) (E'.H i) (Mod.mapH u i) := by
  have l (V) : IsMap φ (left E V) (left E' V) (Mod.tensorMap (𝟙 V) u) :=
    (c.tensor V).congr (CechChange.swap E V) (CechChange.swap E' V) (TensorProduct.comm ..).bijective (TensorProduct.comm ..).bijective
      fun x => x.inductionOn (fun _ _ => rfl) fun _ _ a b => by simp only [map_add, a, b]
  have z (i) : IsMap φ (Rep.ker (d E i)) (Rep.ker (d E' i)) (Mod.subMap (Mod.tensorMap (𝟙 _) u) _ _ fun m e =>
      (X.d_lTensor i u.hom m).trans ((congrArg _ e).trans (map_zero _))) :=
    .ker (fromKer _) (d E i) (fromKer _) (d E' i) (l _) (l _) (fun _ => rfl) (X.d_lTensor i u.hom) Subtype.val_injective
      (LinearMap.exact_subtype_ker_map _) Subtype.val_injective (LinearMap.exact_subtype_ker_map _)
  cases i with
  | zero => exact (z 0).congr (CechChange.cls E 0) (CechChange.cls E' 0) (CechChange.bijective E) (CechChange.bijective E') fun _ => rfl
  | succ i =>
    exact .coker (boundary E i) (CechChange.cls E _) (boundary E' i) (CechChange.cls E' _) (l _) (z _) (fun m => Subtype.ext (X.d_lTensor i u.hom m))
      (fun _ => rfl) (CechChange.exact E i) cls_surjective (CechChange.exact E' i) cls_surjective

section
variable {f : Map Y X} {φ : Λ →+* Λ'} {E' F' G' : Y.Rep Λ'} {u : E → E'} {v : F → F'} {w : G → G'}

theorem IsChange.of_bijective (c : f.Changes φ) (s : Surjective φ) (t : E →ₛₗ[f.ring] E') (b : Bijective t) (mem : ∀ g, ∀ m ∈ E.deg g, t m ∈ E'.deg (f.deg g))
    (act : ∀ r m, t (E.act r m) = E'.act (φ r) (t m)) : IsChange f φ E E' t :=
  ⟨c, t.map_smulₛₗ, mem _ _, t.map_add, act, .of_bijective s b⟩

theorem exists_restrict (c : f.Changes φ) (b : Surjective φ) (E' : Y.Rep Λ') : ∃ (E : X.Rep Λ) (u : E → E'), IsChange f φ E E' u ∧ Bijective u := by
  have ⟨σ, h, e⟩ := c
  have i : Bijective (f.fromPush E'.toMod) := ⟨f.fromPush_injective _ c.bijective.1, f.fromPush_surjective _ c.bijective.2⟩
  have sc (a : k) (m) : f.fromPush E'.toMod (a • m) = σ a • f.fromPush E'.toMod m := by rw [← algebraMap_smul X.A, map_smulₛₗ, h.commutes, algebraMap_smul]
  let a := actOf (M := f.push E'.toMod) (fun r => (f.pushMap (E'.op (φ r))).hom) (fun _ _ _ => i.1 (by simp)) (fun _ _ _ => i.1 (by simp))
    fun _ _ => i.1 (by simp [e, sc])
  let E : X.Rep Λ := ⟨_, a, fun r => (f.pushMap (E'.op (φ r))).map_mem⟩
  exact ⟨E, _, .of_bijective (E := E) c b (f.fromPush _) i (fun _ _ => f.fromPush_mem) fun r => f.fromPush_pushMap (E'.op (φ r)), i⟩

namespace IsChange

theorem exists_factor (c : IsChange f φ E E' u) (b : Bijective u) (M : X.Mod) (t : M →ₛₗ[f.ring] E') (mem : ∀ g, ∀ m ∈ M.deg g, t m ∈ E'.deg (f.deg g)) :
    ∃ p : M ⟶ E.toMod, ∀ m, u (p m) = t m := by
  choose p hp using fun m => b.2 (t m)
  exact ⟨⟨⟨⟨p, fun _ _ => b.1 (by simp [hp, c.add])⟩, fun _ _ => b.1 (by simp [hp, c.smul])⟩, fun {g m} h =>
    E.mem_iff_proj.2 (b.1 (show u (E.proj g (p m)) = u (p m) by rw [← c.proj, hp, E'.proj_of_mem (mem g m h)]))⟩, hp⟩

theorem act_H (c : IsChange f φ E E' u) (i : ℕ) (r : Λ) (x : X.H i E) : f.mapH i c.lin ((E.H i).act r x) = (E'.H i).act (φ r) (f.mapH i c.lin x) :=
  f.mapH_natural c.lin c.lin (E.act r) (E'.act (φ r)) (c.act r) x

theorem bijective_H (c : IsChange f φ E E' u) (b : Bijective u) (i : ℕ) : Bijective (f.mapH i c.lin) := f.mapH_bijective c.changes.irr_le c.lin b i

theorem like_H (c : IsChange f φ E E' u) {v} (d : IsChange f φ (E.H 0) F' v) : E'.Like F' := by
  obtain ⟨q, hq⟩ := c.exists_hom d E.toH
  obtain ⟨r, hr⟩ := d.exists_lift (E'.H 0) (f.mapH 0 c.lin) (c.act_H 0) fun _ _ => f.mapH_mem _ fun _ _ => c.mem
  have e : q ≫ r = E'.toH := c.hom_ext fun m => (congrArg r.hom (hq m)).trans ((hr _).trans (f.mapH_toH c.lin m))
  refine like_of_null q (null_submodule.2 fun m z => toH_eq_zero.1 (congr(($e).mod.hom m).symm.trans ((congrArg r.hom z).trans (map_zero _)))) ?_
  suffices ∀ z, q.hom.range.mkQ z ∈ Y.torsion _ from q.hom.range.mkQ_surjective.forall.2 this
  refine d.induction (fun x => ?_) (fun r _ => map_mem_torsion ((coker q).act r)) fun _ _ a b => by rw [map_add]; exact add_mem a b
  refine mem_torsion_iff_radical.2 (f.irr_le.trans (Ideal.radical_le_radical_iff.2 (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)))
  obtain ⟨n, m, e⟩ := exists_toH_eq_pow_smul (Ideal.le_radical ha) x
  exact ⟨n, (Submodule.Quotient.mk_eq_zero q.hom.range).2 ⟨u m, (hq m).trans ((congrArg v e).trans ((d.smul _ x).trans (congrArg (· • v x) (map_pow ..))))⟩⟩

theorem like (c : IsChange f φ E E' u) (d : IsChange f φ F F' v) (e : E.Like F) : E'.Like F' := by
  obtain ⟨e⟩ := e
  obtain ⟨A, s, a⟩ := exists_change c.changes (E.H 0)
  obtain ⟨B, t, b⟩ := exists_change c.changes (F.H 0)
  obtain ⟨p, hp⟩ := a.exists_hom b e.hom
  obtain ⟨q, hq⟩ := b.exists_hom a e.inv
  refine (c.like_H a).trans (.trans (like_of_iso ⟨p, q, a.hom_ext fun m => ?_, b.hom_ext fun m => ?_⟩) (d.like_H b).symm)
  · exact (congrArg q.hom (hp m)).trans ((hq _).trans congr(s ($(e.hom_inv_id).mod.hom m)))
  · exact (congrArg p.hom (hq m)).trans ((hp _).trans congr(t ($(e.inv_hom_id).mod.hom m)))

theorem like_self (c : IsChange f φ E E' u) {v} (d : IsChange f φ E F' v) : E'.Like F' := c.like d (.refl E)

theorem isFree (c : IsChange f φ E E' u) (s : E.IsFree) : E'.IsFree := by
  obtain ⟨V, _, _, _, _, _, _, g, l⟩ := s
  obtain ⟨σ, h, e⟩ := c.changes
  obtain ⟨_, d, -⟩ := exists_change_times h e X.O Y.O f.ring.toSemilinearMap (fun _ _ => f.map_mem) h.induces (isInduced_of φ V).induces
  exact ⟨Induced φ V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, c.like (d.twist g) l⟩

variable [RegularRing Λ]

protected theorem H (c : IsChange f φ E E' u) (i : ℕ) : IsChange f φ (E.H i) (E'.H i) (f.mapH i c.lin) := by
  obtain ⟨σ, h, e⟩ := c.changes
  let _ := Algebra.compHom Λ' σ
  obtain ⟨T, t, d, b⟩ := exists_restrict (h.changes (.id Λ') fun _ => rfl) surjective_id E'
  obtain ⟨p, hp⟩ := d.exists_factor b E.toMod c.lin fun _ _ => c.mem
  let s : T ≃ₗ[Λ'] E' := .ofBijective ⟨⟨t, d.add⟩, d.act⟩ b
  have m : IsMap ⟨φ, e⟩ E T p := ⟨induces_of_equiv E T c.induces (.refl _) s.symm.toAddEquiv (fun _ _ => rfl) s.symm.map_smul fun m => s.eq_symm_apply.2 (hp m)⟩
  have d' : IsChange f (.id Λ') (T.H i) (E'.H i) (f.mapH i d.lin) :=
    .of_bijective (E := T.H i) (E' := E'.H i) d.changes surjective_id _ (d.bijective_H b i) (fun _ _ => f.mapH_mem _ fun _ _ => d.mem) (d.act_H i)
  rw [← show (fun x => f.mapH i d.lin (X.mapH i p.hom x)) = f.mapH i c.lin from funext fun x => by simpa using f.mapH_natural c.lin d.lin p.hom .id hp x]
  exact (m.H i).change.comp d'

theorem fine (c : IsChange f φ E E' u) (r : E.Fine g) : E'.Fine (f.deg g) := by
  have ⟨z, _, _⟩ := r
  refine ⟨fun i => ?_, ((c.H 0).induced g).finite, ((c.H 0).induced g).projective⟩
  have := (Part.subsingleton_iff (E := E.H (i + 1))).2 (z i)
  exact (Part.subsingleton_iff (E := E'.H (i + 1))).1 <| subsingleton_of_forall_eq 0 <| ((c.H (i + 1)).induced g).induces.induction
    (fun x => by rw [Subsingleton.elim x 0, map_zero]) (fun _ _ e => by rw [e, smul_zero]) fun _ _ a b => by rw [a, b, add_zero]

theorem regularFrom (c : IsChange f φ E E' u) (r : E.RegularFrom h g) : E'.RegularFrom (f.deg h) (f.deg g) := fun n => by simpa using c.fine (r n)

theorem isSheaf (c : IsChange f φ E E' u) (s : E.IsSheaf) : E'.IsSheaf :=
  let ⟨_, _, a, r⟩ := s; ⟨_, _, a.comap f c.changes.bijective.2, c.regularFrom r⟩

theorem short (a : IsChange f φ E E' u) (b : IsChange f φ F F' v) (c : IsChange f φ G G' w) (s : E.Short F G) : E'.Short F' G' := by
  obtain ⟨A, B, C, p, q, s, l₁, l₂, l₃⟩ := s
  choose T t d using fun E : X.Rep Λ => exists_change a.changes E
  obtain ⟨p', hp⟩ := (d A).exists_hom (d B) p
  obtain ⟨q', hq⟩ := (d B).exists_hom (d C) q
  have i (E) := (d E).induces.induced
  exact ⟨_, _, _, p', q', ⟨(i A).injective (f := p.lin) (f' := p'.lin) (i B) hp s.inj,
    (i A).exact (f := p.lin) (f' := p'.lin) (g := q.lin) (g' := q'.lin) (i B) (i C) hp hq s.exact,
    (i B).surjective (f := q.lin) (f' := q'.lin) (i C) hq s.surj⟩, a.like (d A) l₁, b.like (d B) l₂, c.like (d C) l₃⟩

theorem syzygy {n : ℕ} (c : IsChange f φ E E' u) (s : E.Syzygy n) : E'.Syzygy n := by
  induction n generalizing E E' with
  | zero => exact c.isSheaf s
  | succ n ih =>
    obtain ⟨L, Q, s, l, q⟩ := s
    obtain ⟨_, _, a⟩ := exists_change c.changes L
    obtain ⟨_, _, b⟩ := exists_change c.changes Q
    exact ⟨_, _, c.short a b s, a.isFree l, ih b q⟩

theorem fine_of (c : IsChange f φ E E' u) (s : Bijective φ) (b : Bijective u) (r : E'.Fine (f.deg g)) : E.Fine g := by
  have ⟨z, _, _⟩ := r
  have bij (i) : Bijective ((c.H i).part g) := ⟨fun _ _ e => Part.ext ((c.bijective_H b i).1 congr(($e).val)), fun y =>
    let ⟨x, e⟩ := (c.bijective_H b i).2 y.val
    ⟨(E.H i).toPart g x, Part.ext (((c.H i).proj g x).symm.trans ((congrArg _ e).trans ((E'.H i).proj_of_mem y.2)))⟩⟩
  choose j hj using (bij 0).2
  have i : IsInduced (φ := ((RingEquiv.ofBijective φ s).symm : Λ' →+* Λ))
      ⟨⟨j, fun _ _ => (bij 0).1 (by simp only [hj, map_add])⟩, fun r x => (bij 0).1 <|
        (hj _).trans (.symm (((c.H 0).part g).map_smulₛₗ _ _ |>.trans (congrArg₂ _ ((RingEquiv.ofBijective φ s).apply_symm_apply r) (hj x))))⟩ :=
    .of_bijective (RingEquiv.surjective _) ⟨LeftInverse.injective hj, fun x => ⟨_, (bij 0).1 (hj _)⟩⟩
  refine ⟨fun i => ?_, i.finite, i.projective⟩
  have := (Part.subsingleton_iff (E := E'.H (i + 1))).2 (z i)
  exact (Part.subsingleton_iff (E := E.H (i + 1))).1 (bij _).1.subsingleton

omit [RegularRing Λ] in
theorem exists_hom_of (c : IsChange f φ E E' u) (d : IsChange f φ F F' v) (b : Bijective v) (q : E' ⟶ F') : ∃ p : E ⟶ F, ∀ m, v (p m) = q (u m) := by
  obtain ⟨p, hp⟩ := d.exists_factor b E.toMod (q.hom.comp c.lin) fun _ _ h => q.mod.map_mem (c.mem h)
  exact ⟨⟨p, fun _ _ => b.1 (by simp [hp, d.act, c.act])⟩, hp⟩

theorem like_of (c : IsChange f φ E E' u) (d : IsChange f φ F F' v) (a : Bijective u) (b : Bijective v) (e : E'.Like F') : E.Like F := by
  obtain ⟨e⟩ := e
  obtain ⟨p, hp⟩ := (c.H 0).exists_hom_of (d.H 0) (d.bijective_H b 0) e.hom
  refine ⟨isoOfBijective p (((d.bijective_H b 0).of_comp_iff' _).1 ?_)⟩
  rw [show _ ∘ p.hom = e.hom.hom ∘ f.mapH 0 c.lin from funext hp]
  exact (bijective_iso e).comp (c.bijective_H a 0)

theorem short_of {T : Y.Rep Λ' → X.Rep Λ} {t : ∀ E', T E' → E'} (c : ∀ E', IsChange f φ (T E') E' (t E')) (b : ∀ E', Bijective (t E'))
    (s : E'.Short F' G') : (T E').Short (T F') (T G') := by
  obtain ⟨A, B, C, p', q', s, l₁, l₂, l₃⟩ := s
  obtain ⟨p, hp⟩ := (c A).exists_hom_of (c B) (b B) p'
  obtain ⟨q, hq⟩ := (c B).exists_hom_of (c C) (b C) q'
  have l {A B : Y.Rep Λ'} : A.Like B → _ := (c A).like_of (c B) (b A) (b B)
  refine ⟨_, _, _, p, q, ⟨fun x y e => (b A).1 (s.inj (by rw [← hp, ← hp, e])), ?_, fun z => ?_⟩, l l₁, l l₂, l l₃⟩
  · exact (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective p.hom.toAddMonoidHom q.hom.toAddMonoidHom p'.hom.toAddMonoidHom
      q'.hom.toAddMonoidHom (c A).lin.toAddMonoidHom (c B).lin.toAddMonoidHom (c C).lin.toAddMonoidHom (AddMonoidHom.ext fun m => (hp m).symm)
      (AddMonoidHom.ext fun m => (hq m).symm) (b A).2 (b B) (b C).1).2 s.exact
  · exact (s.surj.comp (b B).2 (t C z)).imp fun y e => (b C).1 ((hq y).trans e)

end IsChange
end

theorem IsMap.like {φ : Λ →ₐ[k] N} {E' : X.Rep N} {u : E.toMod ⟶ E'.toMod} (c : IsMap φ E E' u) : (E.map φ).Like E' := like_of_iso c.iso.some

variable (φ : Λ →ₐ[k] N)

theorem like_map_id (E : X.Rep Λ) : (E.map (.id k Λ)).Like E := (IsMap.id E).like
theorem like_map_map (E : X.Rep Λ) (ψ : N →ₐ[k] U) : ((E.map φ).map ψ).Like (E.map (ψ.comp φ)) := ((E.isMap φ).comp (isMap _ ψ)).like.symm
theorem Like.map (e : E.Like F) (φ : Λ →ₐ[k] N) : (E.map φ).Like (F.map φ) := (E.isMap φ).change.like (F.isMap φ).change e

theorem like_map_of_ray {E' : X.Rep N} (u : E.toMod ⟶ E'.toMod) (act : ∀ r m, u (E.act r m) = E'.act (φ r) (u m)) (hh : X.Ample h)
    (H : ∀ n : ℕ, IsInduced (semiPart φ E E' u act (g + n • h))) : (E.map φ).Like E' :=
  let ⟨q, e⟩ := (E.isMap φ).exists_lift E' u act
  like_of_ray (g := g) q hh fun n => ((E.isMap φ).induced _).induces.bijective (H n).induces _ fun m => Part.ext (e m.val)

theorem like_map_times (M : X.Mod) {V V' : Type} [AddCommGroup V] [Module k V] [Module Λ V] [IsScalarTower k Λ V] [AddCommGroup V'] [Module k V']
    [Module N V'] [IsScalarTower k N V'] {j : V →ₛₗ[(φ : Λ →+* N)] V'} (hj : IsInduced j) : ((M.times Λ V).map φ).Like (M.times N V') :=
  (IsMap.times M ⟨j.toAddHom, fun c v => show j (c • v) = c • j v by rw [← algebraMap_smul Λ, j.map_smulₛₗ]; simp⟩ hj.induces).like

theorem IsFree.map (s : E.IsFree) (φ : Λ →ₐ[k] N) : (E.map φ).IsFree := (E.isMap φ).change.isFree s

variable [RegularRing Λ]

theorem Fine.map (r : E.Fine g) (φ : Λ →ₐ[k] N) : (E.map φ).Fine g := (E.isMap φ).change.fine r
theorem RegularFrom.map (r : E.RegularFrom h g) (φ : Λ →ₐ[k] N) : (E.map φ).RegularFrom h g := fun n => (r n).map φ
theorem IsSheaf.map (s : E.IsSheaf) (φ : Λ →ₐ[k] N) : (E.map φ).IsSheaf := (E.isMap φ).change.isSheaf s
theorem Syzygy.map {n : ℕ} (s : E.Syzygy n) (φ : Λ →ₐ[k] N) : (E.map φ).Syzygy n := (E.isMap φ).change.syzygy s

theorem Short.map (s : E.Short F G) (φ : Λ →ₐ[k] N) : (E.map φ).Short (F.map φ) (G.map φ) :=
  (E.isMap φ).change.short (F.isMap φ).change (G.isMap φ).change s

end Rep
end RamanujanBound.Variety
