import Mathlib
namespace ArtinAllFields.CyclicPatchedModules.LevelRaising
variable {R M M' κ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

section
variable (l : List κ) (t : κ → Module.End R M) (d z : Module.End R M) (U V : Submodule R M)

structure Adm (g : Module.End R M) : Prop where
  top : ∀ v ∈ V, g v ∈ V
  bot : ∀ v ∈ U, g v ∈ U
  comm : ∀ a ∈ l, ∀ v ∈ V, g (t a v) - t a (g v) ∈ U

inductive Small : Module.End R M → Prop
  | gen {f : Module.End R M} (a) (g) : a ∈ l → Adm l t U V g → (∀ v ∈ V, g (d v) - d (g v) ∈ U) → (∀ v ∈ V, f v - t a (g v) ∈ U) → Small f
  | htp {f : Module.End R M} (h) : Adm l t U V h → (∀ v ∈ V, f v - d (h v) - h (d v) ∈ U) → Small f
  | add {f g} : Small f → Small g → Small (f + g)

def Acyc : Prop := (∀ a, ∀ v ∈ U, t a v ∈ U) ∧ (∀ a, ∀ v ∈ V, t a v ∈ V) ∧ ∀ v ∈ V, d v ∈ U → ∃ w ∈ V, v - d w ∈ U

def Step : Prop := U ≤ V ∧ (∀ v ∈ U, z v ∈ U) ∧ (Acyc t d U V ∨ ∃ n : ℕ, Small l t d U V (z ^ n))

end

variable {l : List κ} {t : κ → Module.End R M} {d z g : Module.End R M} {U V : Submodule R M}

theorem Small.nil (h : Small [] t d U V g) (v) (hv : v ∈ V) (dv : d v ∈ U) : ∃ w, g v - d w ∈ U := by
  induction h with
  | gen a _ h => cases h
  | htp h a k => exact ⟨h v, by simpa using add_mem (k v hv) (a.bot _ dv)⟩
  | add _ _ a b =>
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    exact ⟨a + b, by simpa [add_sub_add_comm] using add_mem ha hb⟩

theorem ghost (c : Commute d z) (dd : ∀ v, d (d v) = 0) (h : Relation.ReflTransGen (Step [] t d z) U ⊤) :
    ∃ n : ℕ, ∀ v, d v ∈ U → ∃ w, (z ^ n) v - d w ∈ U := by
  replace c (n : ℕ) (v) : d ((z ^ n) v) = (z ^ n) (d v) := LinearMap.congr_fun (c.pow_right n).eq v
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => simp
  | @head U V s _ ih =>
    obtain ⟨n, ih⟩ := ih
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ v ∈ V, d v ∈ U → ∃ w, (z ^ m) v - d w ∈ U :=
      s.2.2.elim (fun h => ⟨0, fun v a b => (h.2.2 v a b).imp fun _ h => h.2⟩) (.imp fun _ h => h.nil)
    refine ⟨m + n, fun v hv => ?_⟩
    obtain ⟨w, hw⟩ := ih v (s.1 hv)
    obtain ⟨u, hu⟩ := hm _ hw (by simpa [dd, c] using Module.End.pow_apply_mem_of_forall_mem n s.2.1 _ hv)
    exact ⟨(z ^ m) w + u, by simpa [pow_add, c, sub_sub] using hu⟩

variable (E : (M × M) ≃ₗ[R] M')

def two (U V : Submodule R M) : Submodule R M' := (U.prod V).comap E.symm.toLinearMap

@[simp] theorem mem_two {v} : v ∈ two E U V ↔ (E.symm v).1 ∈ U ∧ (E.symm v).2 ∈ V := .rfl

theorem forall_two {P : M' → Prop} (h : ∀ u v, u ∈ U → v ∈ V → P (E (u, v))) : ∀ v ∈ two E U V, P v :=
  fun v k => by simpa using h _ _ k.1 k.2

variable {E} {t' : κ → Module.End R M'} {d' z' : Module.End R M'} {a : κ}

theorem pow_two (hz : ∀ u v, z' (E (u, v)) = E (z u, z v)) (n : ℕ) (u v) : (z' ^ n) (E (u, v)) = E ((z ^ n) u, (z ^ n) v) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ', ih, hz]

theorem Step.cone (hd : ∀ u v, d' (E (u, v)) = E (-d u, t a u + d v)) (ht : ∀ b u v, t' b (E (u, v)) = E (t b u, t b v))
    (hz : ∀ u v, z' (E (u, v)) = E (z u, z v)) (dt : ∀ v, d (t a v) = t a (d v)) (h : Step (a :: l) t d z U V) :
    Step l t' d' z' (two E U U) (two E V V) := by
  have mem {W : Submodule R M} {u v w} (hu : u ∈ W) (hv : v ∈ W) (e : (E.symm w).1 = u) (e' : (E.symm w).2 = v) : w ∈ two E W W := by
    simp [*]
  refine ⟨fun v k => ⟨h.1 k.1, h.1 k.2⟩, forall_two E fun u v a b => by simp [hz, h.2.1 u a, h.2.1 v b], h.2.2.imp ?_ (.imp fun n k => ?_)⟩
  · rintro ⟨tU, tV, k⟩
    refine ⟨fun c => forall_two E fun u v a b => by simp [ht, tU c u a, tU c v b],
      fun c => forall_two E fun u v a b => by simp [ht, tV c u a, tV c v b], forall_two E fun u v hu hv m => ?_⟩
    replace m : d u ∈ U ∧ t a u + d v ∈ U := by simpa [hd] using m
    obtain ⟨w, hw, e⟩ := k u hu m.1
    obtain ⟨w', hw', e'⟩ := k _ (add_mem hv (tV a w hw)) (by convert sub_mem m.2 (tU a _ e) using 1; simp [dt])
    exact ⟨E (-w, w'), by simp [hw, hw'], mem e e' (by simp [hd]) (by simp [hd]; abel)⟩
  have adm {g} (h : Adm (a :: l) t U V g) (α β γ : R) :
      ∃ G, Adm l t' (two E U U) (two E V V) G ∧ ∀ u v, G (E (u, v)) = E (α • g u + β • g v, γ • g v) := by
    obtain ⟨G, e⟩ : ∃ G : Module.End R M', ∀ u v, G (E (u, v)) = E (α • g u + β • g v, γ • g v) :=
      ⟨E.conj (((α • g).coprod (β • g)).prod (LinearMap.coprod 0 (γ • g))), by simp⟩
    have m {W : Submodule R M} {u v} (hu : u ∈ W) (hv : v ∈ W) {w} :=
      mem (w := w) (add_mem (W.smul_mem α hu) (W.smul_mem β hv)) (W.smul_mem γ hv)
    refine ⟨G, ⟨forall_two E fun u v a b => m (h.top u a) (h.top v b) ?_ ?_, forall_two E fun u v a b => m (h.bot u a) (h.bot v b) ?_ ?_,
      fun c hc => forall_two E fun u v a b => m (h.comm c (.tail _ hc) u a) (h.comm c (.tail _ hc) v b) ?_ ?_⟩, e⟩ <;>
      simp [e, ht] <;> module
  rw [show z' ^ n = E.conj ((z ^ n).prodMap (z ^ n)) from LinearMap.ext (E.surjective.forall.2 fun ⟨u, v⟩ => by simp [pow_two hz])]
  generalize z ^ n = f at k
  induction k with
  | gen b g hb ag c k =>
    rcases List.mem_cons.1 hb with rfl | hl
    · obtain ⟨G, aG, e⟩ := adm ag 0 1 0
      refine .htp G aG (forall_two E fun u v hu hv => mem (sub_mem (k u hu) (add_mem (c v hv) (ag.comm b hb u hu))) (k v hv) ?_ ?_) <;>
        simp [e, hd] <;> abel
    · obtain ⟨G, aG, e⟩ := adm ag 1 0 1
      refine .gen b G hl aG (forall_two E fun u v hu hv => mem (neg_mem (c u hu)) (add_mem (c v hv) (ag.comm a (.head _) u hu)) ?_ ?_)
        (forall_two E fun u v hu hv => mem (k u hu) (k v hv) ?_ ?_) <;> simp [e, hd, ht] <;> abel
  | htp g ag k =>
    obtain ⟨G, aG, e⟩ := adm ag (-1) 0 1
    refine .htp G aG (forall_two E fun u v hu hv => mem (k u hu) (sub_mem (k v hv) (ag.comm a (.head _) u hu)) ?_ ?_) <;>
      simp [e, hd] <;> abel
  | add _ _ a b => rw [LinearMap.prodMap_add, map_add]; exact a.add b

end ArtinAllFields.CyclicPatchedModules.LevelRaising
