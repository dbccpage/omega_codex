import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FamilyDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [Fact p.Prime] {V W M : Type} [AddCommGroup M] {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)] [∀ j, Module (ZMod p) (A j)]
open ArtinSoluble.Z.K hiding ExactAt cob

namespace MeanPair
variable [Mean p M] [Module (ZMod p) M] {S Z : AddSubgroup M} (h : MeanPair p (S : Set M) Z) {a b : M}

def Q (_ : MeanPair p (S : Set M) Z) : Type := _ ⧸ (AddSubgroup.toZModSubmodule p Z).comap (AddSubgroup.toZModSubmodule p S).subtype

instance : AddCommGroup h.Q := Submodule.Quotient.addCommGroup _
instance : Module (ZMod p) h.Q := Submodule.Quotient.module _

theorem exists_germ : ∃ (g : M →ₗ[ZMod p] h.Q) (r : h.Q →ₗ[ZMod p] M), (∀ x, r x ∈ S) ∧ (∀ x, g (r x) = x) ∧ ∀ a ∈ S, g a = 0 ↔ a ∈ Z := by
  let q : AddSubgroup.toZModSubmodule p S →ₗ[ZMod p] h.Q := Submodule.mkQ _
  obtain ⟨g, hg⟩ := q.exists_extend
  obtain ⟨r, hr⟩ := q.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  refine ⟨g, Submodule.subtype _ ∘ₗ r, fun x => (r x).2, fun x => (LinearMap.congr_fun hg _).trans (LinearMap.congr_fun hr x), fun a m => ?_⟩
  rw [show g a = q ⟨a, m⟩ from LinearMap.congr_fun hg ⟨a, m⟩]
  exact Submodule.Quotient.mk_eq_zero _

def germ : M →ₗ[ZMod p] h.Q := h.exists_germ.choose

def rep : h.Q →ₗ[ZMod p] M := h.exists_germ.choose_spec.choose

theorem rep_mem (x) : h.rep x ∈ S := h.exists_germ.choose_spec.choose_spec.1 x
@[simp] theorem germ_rep (x) : h.germ (h.rep x) = x := h.exists_germ.choose_spec.choose_spec.2.1 x
theorem germ_eq_zero (m : a ∈ S) : h.germ a = 0 ↔ a ∈ Z := h.exists_germ.choose_spec.choose_spec.2.2 a m
theorem germ_eq (m : a ∈ S) (n : b ∈ S) : h.germ a = h.germ b ↔ a - b ∈ Z := by rw [← h.germ_eq_zero (sub_mem m n), map_sub, sub_eq_zero]
theorem surj (x) : ∃ a ∈ S, h.germ a = x := ⟨_, h.rep_mem x, h.germ_rep x⟩
theorem surj_fun (x : Fin p → h.Q) : ∃ v : Fin p → M, (∀ k, v k ∈ S) ∧ (fun k => h.germ (v k)) = x := ⟨_, fun k => h.rep_mem (x k), by simp⟩

theorem exists_desc {N : Type} [AddCommGroup N] (f : M → N) (add : ∀ a ∈ S, ∀ b ∈ S, f (a + b) = f a + f b) (z : ∀ a ∈ S, a ∈ Z → f a = 0) :
    ∃ g : h.Q →+ N, ∀ a ∈ S, g (h.germ a) = f a := by
  refine ⟨.mk' (fun x => f (h.rep x)) fun x y => by rw [map_add, add _ (h.rep_mem _) _ (h.rep_mem _)], fun a m => ?_⟩
  have k := sub_mem (h.rep_mem (h.germ a)) m
  simpa [z _ k ((h.germ_eq (h.rep_mem _) m).1 (h.germ_rep _))] using add _ k a m

theorem exists_mean : ∃ _ : Mean p h.Q, ∀ v : Fin p → M, (∀ k, v k ∈ S) → h.germ (mean v) = mean fun k => h.germ (v k) := by
  obtain ⟨B, _, _, f, m, z⟩ := h.2
  obtain ⟨g, hg⟩ := h.exists_desc f (by simp) fun a m => (z a m).2
  have inj : Injective g := (injective_iff_map_eq_zero g).2 fun x => by
    obtain ⟨a, m, rfl⟩ := h.surj x
    rw [hg a m, z a m, h.germ_eq_zero m]; exact id
  have k (v : Fin p → M) (hv : ∀ k, v k ∈ S) : g (h.germ (mean v)) = mean fun k => g (h.germ (v k)) := by
    simp only [hg _ (h.1.1 v hv), m v, hg _ (hv _)]
  have k' (v : Fin p → h.Q) : g (h.germ (mean fun k => h.rep (v k))) = mean fun k => g (v k) := by simpa using k _ fun k => h.rep_mem (v k)
  exact ⟨.ofInj _ g inj k', fun v hv => inj ((k v hv).trans (k' _).symm)⟩

instance : Mean p h.Q := h.exists_mean.choose

theorem germ_mean {v : Fin p → M} (m : ∀ k, v k ∈ S) : h.germ (mean v) = mean fun k => h.germ (v k) := h.exists_mean.choose_spec v m

end MeanPair

structure Act.El (T : Act J V) where
  j : J
  l : List V
  ne : l ≠ []

instance (T : Act J V) : SmallCategory T.El where
  Hom x y := {φ : x.j ⟶ y.j // y.l ⊆ x.l.map (T.act φ)}
  id x := ⟨𝟙 _, by simp⟩
  comp φ ψ := ⟨φ.1 ≫ ψ.1, by rw [T.list_comp]; exact List.Subset.trans ψ.2 (List.map_subset _ φ.2)⟩

abbrev Act.pr (T : Act J V) : T.El ⥤ J where
  obj := Act.El.j
  map φ := φ.1

namespace Fam
variable (F : Fam p V A)

theorem quasiIso_of_cone {C : J → Type} [∀ j, AddCommGroup (C j)] [∀ j, Module (ZMod p) (C j)] {X : Dg C} {c : ∀ j, A j → C j}
    (h : F.IsCocycle X 0 fun j _ => c j) (j) (v : V) (sub : ∀ s, s ≠ [] → F.sub j s ≤ F.sub j (v :: s))
    (null : ∀ s, s ≠ [] → F.null j s ≤ F.null j (v :: s)) (r : C j →+ A j) (mem : ∀ y, r y ∈ F.sub j [v]) (right : ∀ y, c j (r y) = y)
    (left : ∀ a ∈ F.sub j [v], a - r (c j a) ∈ F.null j [v]) : IsQuasiIsomorphism (N := (X.cx p).M j) (F.ev 0 (fun j _ => c j) j) := by
  classical
  have co : F.IsCo j fun s a => if s = [] then 0 else F.of j (v :: s) a :=
    ⟨by simp, fun s n a ha b hb => by simpa [n] using of_add (sub s n ha) (sub s n hb), fun s n a _ z => by simpa [n] using of_null (null s n z)⟩
  obtain ⟨H, hH⟩ : ∃ H, H = (F.sys j).desc fun s a => if s = [] then 0 else F.of j (v :: s) a := ⟨_, rfl⟩
  have k : ∀ x, x - (d (H x) + H (d x)) = F.of j [v] (r (F.ev 0 (fun j _ => c j) j x)) := by
    refine ext _ _ (fun _ _ => by simp; abel) (fun _ _ => by simp only [map_add, of_add (mem _) (mem _)]) fun s n a m => ?_
    rw [hH, co.desc_of m, co.sys.desc_d (F.valid j) m, if_neg n, d_of (sub s n m), cob_cons, h.ev_of m]
    obtain _ | ⟨w, _ | ⟨w', s⟩⟩ := s
    · exact (n rfl).elim
    · have m' := F.sub_anti j (t := [v]) (by simp) (by simp) (sub _ n m)
      simpa [cob_cons] using of_eq m' (mem _) (left a m')
    · rw [cob_congr (c := fun t => if t = [] then 0 else F.of j (v :: t) a) fun t _ l => if_neg (by rintro rfl; simp at l)]
      simp
  refine ⟨fun x y a b => ⟨H x, ?_⟩, fun y _ => ⟨F.of j [v] (r y), 0, by simp [d_of (mem y), cob_cons], ?_⟩⟩
  · have := k x
    rw [show F.ev 0 (fun j _ => c j) j x = 0 from b.symm] at this
    exact Eq.symm (by simpa [a, sub_eq_zero] using this)
  · exact (h.ev_of (mem y)).trans ((right y).trans (add_zero _).symm)

theorem bar_isCocycle (T : Act J V) (X : MeanDiagram p A) : (bar T X).IsCocycle X.toDg 0 fun _ _ a => a :=
  ⟨⟨by simp, by simp, by simp⟩, fun j s l a _ => by obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 l; simp [cob_cons]⟩

theorem bar_quasiIso [n : Nonempty V] (T : Act J V) (X : MeanDiagram p A) (j) : IsQuasiIsomorphism (N := X.cx.M j) ((bar T X).ev 0 (fun _ _ a => a) j) :=
  quasiIso_of_cone _ (bar_isCocycle T X) j n.some (by simp) (by simp) (.id _) (by simp) (by simp) (by simp)

theorem «at» (x : F.El) : MeanPair p (F.sub x.j x.l : Set (A x.j)) (F.null x.j x.l) := F.pair x.j x.l x.ne

theorem map_mem_sub_of_hom {x y : F.El} (φ : x ⟶ y) {a} (m : a ∈ F.sub x.j x.l) : F.map φ.1 a ∈ F.sub y.j y.l := F.sub_anti _ y.ne φ.2 (F.sub_act _ _ x.ne a m)

theorem exists_stalks : ∃ X : MeanDiagram p fun x => (F.at x).Q,
    ∀ {x y : F.El} (φ : x ⟶ y), ∀ a ∈ F.sub x.j x.l, X.map φ ((F.at x).germ a) = (F.at y).germ (F.map φ.1 a) := by
  choose g h using fun (x y : F.El) (φ : x ⟶ y) => (F.at x).exists_desc (fun a => (F.at y).germ (F.map φ.1 a)) (by simp) fun a m z =>
    ((F.at y).germ_eq_zero (F.map_mem_sub_of_hom φ m)).2 (F.null_anti _ y.ne φ.2 (F.null_act _ _ x.ne a m z))
  refine ⟨⟨⟨g _ _, fun x a => ?_, fun {x y z} φ ψ a => ?_⟩, fun {x y} φ v => ?_⟩, h _ _⟩
  · obtain ⟨a, m, rfl⟩ := (F.at x).surj a
    exact (h _ _ _ a m).trans (congrArg _ (F.map_id _ a))
  · obtain ⟨a, m, rfl⟩ := (F.at x).surj a
    rw [h _ _ _ a m, h _ _ _ a m, h _ _ _ _ (F.map_mem_sub_of_hom φ m), ← F.map_comp]; rfl
  · obtain ⟨v, m, rfl⟩ := (F.at x).surj_fun v
    simp only [← (F.at x).germ_mean m, h _ _ _ _ ((F.at x).1.1 v m), h _ _ _ _ (m _), F.isMean φ.1 v]
    exact (F.at y).germ_mean fun k => F.map_mem_sub_of_hom φ (m k)

def stalks : MeanDiagram p fun x => (F.at x).Q := F.exists_stalks.choose

theorem stalks_map {x y : F.El} (φ : x ⟶ y) {a} (m : a ∈ F.sub x.j x.l) : F.stalks.map φ ((F.at x).germ a) = (F.at y).germ (F.map φ.1 a) :=
  F.exists_stalks.choose_spec φ a m

@[simps toAct toMeanDiagram sub null] def star : Fam p V fun x : F.El => A x.j where
  toAct := F.toAct.comap F.pr
  toMeanDiagram := F.toMeanDiagram.comap F.pr
  sub x s := F.sub x.j (x.l ++ s)
  null x s := F.null x.j (x.l ++ s)
  sub_anti x t s n le := F.sub_anti _ (by simp [n]) (by simp [le])
  null_anti x t s n le := F.null_anti _ (by simp [n]) (by simp [le])
  sub_act φ s n a m := F.sub_anti _ (by simp [n]) (by simp [φ.2, Act.comap]) (F.sub_act φ.1 _ (by simp [n]) a m)
  null_act φ s n a m z := F.null_anti _ (by simp [n]) (by simp [φ.2, Act.comap]) (F.null_act φ.1 _ (by simp [n]) a m z)
  pair x s n := F.pair _ _ (by simp [n])

theorem star_left {x : F.El} {s a} (m : a ∈ F.star.sub x s) : a ∈ F.sub x.j x.l := F.sub_anti _ x.ne (by simp) m

theorem star_right {x : F.El} {s a} (n : s ≠ []) (m : a ∈ F.star.sub x s) : a ∈ F.sub x.j s := F.sub_anti _ n (by simp) m

theorem star_isCocycle : F.star.IsCocycle F.stalks.toDg 0 fun x _ => (F.at x).germ :=
  ⟨⟨by simp, fun x s _ a m z => ((F.at x).germ_eq_zero (F.star_left m)).2 (F.null_anti _ x.ne (by simp) z),
    fun φ s _ a m => (F.stalks_map φ (F.star_left m)).symm⟩, fun j s l a _ => by obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 l; simp [cob_cons]⟩

def aug (x : F.El) : F.star.FamilyChains x →ₗ[ZMod p] (F.at x).Q := F.star.ev 0 (fun x _ => (F.at x).germ) x

theorem aug_of {x s a} (m : a ∈ F.star.sub x s) : F.aug x (F.star.of x s a) = if s.length = 1 then (F.at x).germ a else 0 := F.star_isCocycle.ev_of m

theorem aug_isMap : IsMap (𝟭 _) F.star.cx F.stalks.cx 0 fun x => F.aug x := F.star_isCocycle.isMap

theorem augmentation_quasiIso₂ (x) : IsQuasiIsomorphism (N := F.stalks.cx.M x) (F.aug x) := by
  obtain ⟨v, m⟩ := List.exists_mem_of_ne_nil _ x.ne
  exact quasiIso_of_cone _ F.star_isCocycle x v (fun s _ => F.sub_anti _ (by simp) (by simp [m])) (fun s _ => F.null_anti _ (by simp) (by simp [m]))
    (F.at x).rep.toAddMonoidHom (fun y => F.sub_anti _ (by simp) (by simp [m]) ((F.at x).rep_mem y)) (F.at x).germ_rep fun a ha =>
    F.null_anti _ (by simp) (by simp [m]) (((F.at x).germ_eq (F.star_left ha) ((F.at x).rep_mem _)).1 ((F.at x).germ_rep _).symm)

theorem star_mapCo : F.star.MapCo F.pr F.cx 0 fun x => F.of x.j :=
  ⟨⟨fun x => ⟨by simp, fun s n a ha b hb => of_add (F.star_right n ha) (F.star_right n hb), fun s n a _ z => of_null (F.null_anti _ n (by simp) z)⟩,
    fun _ _ _ _ _ => Sys.of_mem (by simp), fun φ s n a m => (push_of _ (F.star_right n m)).symm⟩, fun x s n a m => d_of (F.star_right n m)⟩

def inc (x : F.El) : F.star.FamilyChains x →ₗ[ZMod p] F.FamilyChains x.j := (F.star.sys x).desc (F.of x.j)

theorem inc_of {x s a} (m : a ∈ F.star.sub x s) : F.inc x (F.star.of x s a) = F.of x.j s a := (F.star_mapCo.co x).desc_of m

theorem inc_isMap : IsMap F.pr F.star.cx F.cx 0 fun x => F.inc x := F.star_mapCo.isMap

end Fam
end ArtinAllFields.SphereSpectrum
