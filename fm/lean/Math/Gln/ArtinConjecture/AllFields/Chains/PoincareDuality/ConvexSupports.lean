import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination.Chains
noncomputable section
open Filter Topology Set
namespace ArtinAllFields.Ch.PD.Loc
open ArtinSoluble.Z.K ArtinSoluble.L.Op.FiniteDomination
variable {I J : Type} {A B : AddSubgroup (List I → ℤ)} {N N' : List I → Prop}

@[simp] theorem dd (α : List I → ℤ) : cobHom (cobHom α) = 0 := funext fun _ => cob_cob

structure IsAcyclicSubcomplex (A : AddSubgroup (List I → ℤ)) : Prop where
  stable : ∀ α ∈ A, cobHom α ∈ A
  exact : ∀ α ∈ A, cobHom α = 0 → ∃ β ∈ A, cobHom β = α

structure Gen (A : AddSubgroup (List I → ℤ)) (θ : List I → ℤ) : Prop where
  mem : θ ∈ A
  closed : cobHom θ = 0
  span : ∀ α ∈ A, cobHom α = 0 → ∃ m : ℤ, ∃ β ∈ A, cobHom β = α - m • θ
  free : ∀ m : ℤ, ∀ β ∈ A, cobHom β = m • θ → m = 0

theorem Gen.inf {a b} (h : Gen (A ⊔ B) (a + b)) (hA : IsAcyclicSubcomplex A) (hB : IsAcyclicSubcomplex B) (ha : a ∈ A) (hb : b ∈ B) : Gen (A ⊓ B) (cobHom a) := by
  have e : cobHom a = -cobHom b := eq_neg_of_add_eq_zero_left (by rw [← map_add, h.closed])
  refine ⟨⟨hA.stable a ha, e ▸ B.neg_mem (hB.stable b hb)⟩, dd a, fun α m c => ?_, fun n β m c => ?_⟩
  · obtain ⟨x, hx, ex⟩ := hA.exact α m.1 c
    obtain ⟨y, hy, ey⟩ := hB.exact α m.2 c
    obtain ⟨n, β, m, k⟩ := h.span (x - y) (sub_mem (AddSubgroup.mem_sup_left hx) (AddSubgroup.mem_sup_right hy)) (by rw [map_sub, ex, ey, sub_self])
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.1 m
    have : x - n • a - cobHom u = y + n • b + cobHom v := by rw [map_add] at k; linear_combination (norm := module) -k
    exact ⟨n, x - n • a - cobHom u, ⟨A.sub_mem (sub_mem hx (zsmul_mem ha n)) (hA.stable u hu),
      this ▸ B.add_mem (add_mem hy (zsmul_mem hb n)) (hB.stable v hv)⟩, by rw [map_sub, map_sub, dd, map_zsmul, ex, sub_zero]⟩
  · obtain ⟨x, hx, ex⟩ := hA.exact (n • a - β) (sub_mem (zsmul_mem ha n) m.1) (by rw [map_sub, map_zsmul, c, sub_self])
    obtain ⟨y, hy, ey⟩ := hB.exact (n • b + β) (add_mem (zsmul_mem hb n) m.2) (by rw [map_add, map_zsmul, c, e]; module)
    exact h.free n (x + y) (AddSubgroup.add_mem_sup hx hy) (by rw [map_add, ex, ey]; module)

theorem Gen.map {θ} (h : Gen A θ) (f : (List I → ℤ) →+ List J → ℤ) (c : ∀ α, cobHom (f α) = f (cobHom α)) (st : ∀ α ∈ A, cobHom α ∈ A)
    (k : IsAcyclicSubcomplex (A ⊓ f.ker)) : Gen (A.map f) (f θ) := by
  refine ⟨⟨θ, h.mem, rfl⟩, by rw [c, h.closed, map_zero], ?_, ?_⟩
  · rintro _ ⟨α, m, rfl⟩ e
    obtain ⟨x, hx, ex⟩ := k.exact (cobHom α) ⟨st α m, (c α).symm.trans e⟩ (dd α)
    obtain ⟨n, β, m, e⟩ := h.span (α - x) (A.sub_mem m hx.1) (by rw [map_sub, ex, sub_self])
    exact ⟨n, f β, ⟨β, m, rfl⟩, by rw [c, e, map_sub, map_sub, map_zsmul, show f x = 0 from hx.2, sub_zero]⟩
  · rintro n _ ⟨α, m, rfl⟩ e
    obtain ⟨x, hx, ex⟩ := k.exact (cobHom α - n • θ) ⟨A.sub_mem (st α m) (zsmul_mem h.mem n),
      show f _ = 0 by rw [map_sub, map_zsmul, ← c, e, sub_self]⟩ (by rw [map_sub, map_zsmul, dd, h.closed]; simp)
    exact h.free n (α - x) (A.sub_mem m hx.1) (by rw [map_sub, ex, sub_sub_cancel])

def van (N : List I → Prop) : AddSubgroup (List I → ℤ) where
  carrier := {α | ∀ s, N s → α s = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  neg_mem' := by simp

theorem mem_van {α} : α ∈ van N ↔ ∀ s, N s → α s = 0 := Iff.rfl

theorem van_inf : van N ⊓ van N' = van fun s => N s ∨ N' s := by ext; simp [mem_van, or_imp, forall_and]

theorem van_sup : van N ⊔ van N' = van fun s => N s ∧ N' s := by
  classical
  refine le_antisymm (sup_le (fun _ h s m => h s m.1) fun _ h s m => h s m.2) fun α h => AddSubgroup.mem_sup.2
    ⟨fun s => if N s then 0 else α s, fun s m => if_pos m, fun s => if N s then α s else 0, fun s m => ite_eq_right_iff.2 fun k => h s ⟨k, m⟩, ?_⟩
  ext s
  by_cases N s <;> simp [*]

theorem van_stable (face : ∀ s t, t ⊆ s → N s → N t) (α) (h : α ∈ van N) : cobHom α ∈ van N := fun s m =>
  (cob_congr fun t u _ => h t (face s t u m)).trans cob_zero

theorem isAcyclicSubcomplex_vanishing_of_exact (nil : N []) (face : ∀ s t, t ⊆ s → N s → N t) (h : ∀ n, ∀ z ∈ sp N n, bd z = 0 → ∃ w ∈ sp N (n + 1), bd w = z) : IsAcyclicSubcomplex (van N) := by
  classical
  obtain ⟨x⟩ : Nonempty I := by
    obtain ⟨w, m, e⟩ := h 0 (dl []) (delta_mem_span nil rfl) boundary_delta
    obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.2 (show w ≠ 0 by rintro rfl; simpa [dl] using e.symm)
    exact ⟨t.head (List.ne_nil_of_length_eq_add_one (m ht).2)⟩
  choose! fill f1 f2 using h
  let R := rc (dl []) fun s z => if N s then dl s else fill (s.length - 1) z
  have fix (s) (m : N s) : R s = dl s := by
    by_cases e : s = []
    exacts [e ▸ rfl, (rc_eq e).trans (if_pos m)]
  have key (s) : R s ∈ sp N s.length ∧ bd (R s) = cob R s := by
    induction s using faces with
    | nil => exact ⟨delta_mem_span nil rfl, boundary_delta⟩
    | cons s n ih =>
      by_cases k : N s
      · rw [fix s k, cob_congr fun t u _ => fix t (face s t u k)]
        exact ⟨delta_mem_span k rfl, boundary_delta⟩
      have m : cob R s ∈ sp N (s.length - 1) := cob_mem fun t _ l => l ▸ (ih t l).1
      have c : bd (cob R s) = 0 := by rw [map_cob bd, cob_congr fun t _ l => (ih t l).2]; simp
      rw [show R s = _ from (rc_eq n).trans (if_neg k)]
      exact ⟨chainSpan_mono (f1 _ _ m c) (fun _ => id) (Nat.sub_add_cancel (List.length_pos_iff.2 n)), f2 _ _ m c⟩
  refine ⟨van_stable face, fun α m c => ?_⟩
  obtain ⟨β, rfl⟩ : ∃ β, α = cob β := ⟨fun s => α (x :: s), funext fun s => sub_eq_zero.1 (congrFun c (x :: s))⟩
  refine ⟨fun s => β s - ex β (R s), fun s k => by simp [fix s k], funext fun s => ?_⟩
  rw [cobHom_apply, cob_sub, ← map_cob (ex β), ← (key s).2, ex_bd, sub_eq_self]
  exact ex_mem (S := ⊥) (key s).1 fun t k _ => m t k

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C C' : Set V} {e : V}

def Miss (C : Set V) (s : List V) : Prop := ∀ x ∈ convexHull ℝ {x | x ∈ s}, x ∉ C

theorem miss_face (s t : List V) (u : t ⊆ s) (h : Miss C s) : Miss C t := fun x m => h x (convexHull_mono (fun _ m => u m) m)

theorem van_mono (h : C ⊆ C') : van (Miss C) ≤ van (Miss C') := fun _ a s m => a s fun x k c => m x k (h c)

def ray (C : Set V) (e : V) : Set V := {x | ∃ t ≥ (0 : ℝ), x - t • e ∈ C}

theorem subset_ray : C ⊆ ray C e := fun x h => ⟨0, le_rfl, by simpa⟩

theorem convex_ray (h : Convex ℝ C) : Convex ℝ (ray C e) := fun x ⟨s, _, hx⟩ y ⟨t, _, hy⟩ a b ha hb k =>
  ⟨a * s + b * t, by positivity, by convert h hx hy ha hb k using 1; module⟩

theorem isAcyclicSubcomplex_vanishing_miss_ray (ℓ : V →ₗ[ℝ] ℝ) (he : ℓ e = 1) (c : ℝ) (hc : ∀ x ∈ C, c ≤ ℓ x) : IsAcyclicSubcomplex (van (Miss (ray C e))) := by
  refine isAcyclicSubcomplex_vanishing_of_exact (by simp [Miss]) miss_face fun n z m cl => ?_
  obtain ⟨T, T0, hT⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_all_finset z.support).2 fun t _ =>
    (eventually_all_finite t.finite_toSet).2 fun x _ => eventually_gt_atTop (ℓ x - c))).exists
  let F (s : List V) := dl (s.map (· - T • e))
  have hF (s) : bd (F s) = cob F s := by simp only [F, boundary_delta, cob_map]
  refine ⟨ex (ht F) z + cone ((c - 1) • e) (ex F z), add_mem (ex_mem m fun s k l => ?_) ?_, ?_⟩
  · refine chainSpan_mono (ht_mem (K := ray (convexHull ℝ {x | x ∈ s}) (-e)) (fun r h => delta_mem_span (List.forall_mem_map.2 fun y m => ?_) (by simp))
      fun y m => subset_ray (subset_convexHull ℝ _ m)) (fun r h x m ⟨t, _, ht⟩ => ?_) (by rw [l])
    · obtain ⟨t, _, ht⟩ := h y m
      exact ⟨t + T, by positivity, by convert ht using 1; module⟩
    · obtain ⟨u, _, hu⟩ := convexHull_min (s := {x | x ∈ r}) h (convex_ray (convex_convexHull ℝ _)) m
      exact k _ hu ⟨t + u, by positivity, by convert ht using 1; module⟩
  · rw [map_ex]
    refine ex_mem (P := (· ∈ z.support)) (n := n) (fun t k => ⟨k, (m k).2⟩) fun s k l => ?_
    rw [cone_delta]
    refine delta_mem_span (fun x m ⟨t, _, ht⟩ => ?_) (by simpa)
    have a : ℓ x < c := by
      refine convexHull_min (t := {x | ℓ x < c}) ?_ (convex_halfSpace_lt ℓ.isLinear c) m
      simpa [Set.subset_def, he, sub_lt_comm (b := T)] using hT s k
    have b := hc _ ht
    simp only [map_sub, map_smul, he, smul_eq_mul] at b
    linarith
  · rw [map_add, bd_cone (by rw [bd_ex hF, cl, map_zero]), map_ex]
    simp only [bd_ht (F := F) rfl hF, ex_sub, ex_id, ← ex_bd, cl]
    simp

theorem ray_inf (h : Convex ℝ C) (e : V) : van (Miss (ray C e)) ⊓ van (Miss (ray C (-e))) = van (Miss C) := by
  refine le_antisymm ?_ (le_inf (van_mono subset_ray) (van_mono subset_ray))
  rw [van_inf]
  refine fun α a s m => a s ?_
  by_contra k
  simp only [Miss, not_or, not_forall, not_not] at k
  obtain ⟨⟨x, hx, t, t0, ht⟩, y, hy, u, u0, hu⟩ := k
  obtain rfl | t0 := t0.eq_or_lt
  · exact m x hx (by simpa using ht)
  refine m _ (convex_iff_div.1 (convex_convexHull ℝ _) hx hy u0 t0.le (by positivity)) ?_
  convert convex_iff_div.1 h ht hu u0 t0.le (by positivity) using 1
  module

open Pointwise

theorem ray_sup (C : Set V) (W : Submodule ℝ V) (e : V) :
    van (Miss (ray (C + (W : Set V)) e)) ⊔ van (Miss (ray (C + (W : Set V)) (-e))) = van (Miss (C + ((W ⊔ .span ℝ {e} : Submodule ℝ V) : Set V))) := by
  have : C + ((W ⊔ .span ℝ {e} : Submodule ℝ V) : Set V) = ray (C + (W : Set V)) e ∪ ray (C + (W : Set V)) (-e) := by
    have k (v) (hv : v ∈ Submodule.span ℝ {e}) : ray (C + (W : Set V)) v ⊆ C + ((W ⊔ .span ℝ {e} : Submodule ℝ V) : Set V) := fun x ⟨t, _, c, hc, w, hw, k⟩ =>
      ⟨c, hc, w + t • v, Submodule.add_mem_sup hw (Submodule.smul_mem _ _ hv), (add_assoc _ _ _).symm.trans (eq_sub_iff_add_eq.1 k)⟩
    refine Subset.antisymm ?_ (union_subset (k _ (by simp)) (k _ (neg_mem (by simp))))
    rintro _ ⟨c, hc, v, hv, rfl⟩
    obtain ⟨w, hw, v, m, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 m
    exact (le_total 0 t).imp (fun l => ⟨t, l, c, hc, w, hw, by dsimp only; module⟩) fun l => ⟨-t, by simpa, c, hc, w, hw, by dsimp only; module⟩
  rw [van_sup, this]
  congr 1
  ext s
  simp [Miss, forall_and]

theorem exists_gen [FiniteDimensional ℝ V] (p : V) (k : ℕ) (W : Submodule ℝ V) (h : Module.finrank ℝ W + k = Module.finrank ℝ V) :
    ∃ θ ∈ van fun s : List V => s.length ≠ k + 1, ∀ C, IsCompact C → Convex ℝ C → p ∈ C → Gen (van (Miss (C + (W : Set V)))) θ := by
  induction k generalizing W with
  | zero =>
    obtain rfl := Submodule.eq_top_of_finrank_eq h
    let u : List V → ℤ := fun s => match s with | [] => 1 | _ :: _ => 0
    refine ⟨cobHom u, by rintro (_ | ⟨_, _ | _⟩) <;> simp [cob_cons, u], fun C _ _ m => ?_⟩
    have k (α) : α ∈ van (Miss (C + ((⊤ : Submodule ℝ V) : Set V))) ↔ α [] = 0 := by
      refine ⟨fun h => h _ (by simp [Miss]), fun h s k => ?_⟩
      rcases s with _ | ⟨x, s⟩
      exacts [h, (k x (subset_convexHull ℝ _ (by simp)) ⟨p, m, x - p, trivial, by simp⟩).elim]
    refine ⟨(k _).2 rfl, dd u, fun α _ c => ?_, fun n β m e => by simpa [cob_cons, (k β).1 m, u] using congrFun e.symm [p]⟩
    obtain ⟨β, rfl⟩ : ∃ β, α = cobHom β := ⟨fun s => α (p :: s), funext fun s => sub_eq_zero.1 (congrFun c (p :: s))⟩
    exact ⟨β [], β - β [] • u, (k _).2 (by simp [u]), by rw [map_sub, map_zsmul]⟩
  | succ k ih =>
    obtain ⟨e, he⟩ : ∃ e, e ∉ W := by
      by_contra! a
      rw [Submodule.eq_top_iff'.2 a, finrank_top] at h
      omega
    obtain ⟨θ, len, g⟩ := ih (W ⊔ .span ℝ {e}) (by rw [Submodule.finrank_sup_span_singleton he]; omega)
    obtain ⟨a, ha, b, hb, la, rfl⟩ : ∃ a ∈ van (Miss (ray ({p} + (W : Set V)) e)), ∃ b ∈ van (Miss (ray ({p} + (W : Set V)) (-e))),
        (∀ s : List V, s.length ≠ k + 1 → a s = 0) ∧ a + b = θ := by
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 ((ray_sup _ _ _).ge (g {p} isCompact_singleton (convex_singleton p) rfl).mem)
      refine ⟨fun s => if s.length = k + 1 then a s else 0, fun s m => by simp [ha s m],
        fun s => if s.length = k + 1 then b s else 0, fun s m => by simp [hb s m], fun s l => if_neg l, funext fun s => ?_⟩
      by_cases l : s.length = k + 1
      · simp [l]
      · rw [len s l]; simp [l]
    refine ⟨cobHom a, fun s l => (cob_congr fun t _ e => la t (by omega)).trans cob_zero, fun C cp cv m => ?_⟩
    have acy (e) (he : e ∉ W) : IsAcyclicSubcomplex (van (Miss (ray (C + (W : Set V)) e))) := by
      obtain ⟨ℓ, z, o⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[ℝ] ℝ) he 1
      obtain ⟨c, hc⟩ := (cp.image ℓ.continuous_of_finiteDimensional).bddBelow
      refine isAcyclicSubcomplex_vanishing_miss_ray ℓ o c ?_
      rintro _ ⟨x, hx, w, hw, rfl⟩
      simpa [show ℓ w = 0 from LinearMap.congr_fun z ⟨w, hw⟩] using hc ⟨x, hx, rfl⟩
    have le (e) : ray ({p} + (W : Set V)) e ⊆ ray (C + (W : Set V)) e := fun x ⟨t, l, k⟩ => ⟨t, l, add_subset_add_right (singleton_subset_iff.2 m) k⟩
    rw [← ray_inf (cv.add W.convex) e]
    exact Gen.inf (ray_sup C W e ▸ g C cp cv m) (acy e he) (acy (-e) (by simpa)) (van_mono (le _) ha) (van_mono (le _) hb)

theorem isAcyclicSubcomplex_vanishing_miss_or_subset {X : Set V} (op : IsOpen X) (cv : Convex ℝ X) (cl : IsClosed C) (le : C ⊆ X) :
    IsAcyclicSubcomplex (van fun s => Miss C s ∨ ∀ x ∈ s, x ∈ X) := by
  refine isAcyclicSubcomplex_vanishing_of_exact (by simp) (fun s t u => Or.imp (miss_face s t u) fun h x m => h x (u m)) ?_
  have : (fun s => Miss C s ∨ ∀ x ∈ s, x ∈ X) = ArtinSoluble.L.Op.FiniteDomination.Small univ fun K => K ⊆ Cᶜ ∨ K ⊆ X := by
    ext s
    exact ⟨fun h => ⟨convexHull ℝ {x | x ∈ s}, subset_univ _, convex_convexHull ℝ _, h.imp id fun h => convexHull_min h cv, fun _ m => subset_convexHull ℝ _ m⟩,
      fun ⟨K, _, a, b, c⟩ => b.imp (fun h x m => h (convexHull_min (s := {x | x ∈ s}) c a m)) fun h x m => h (c x m)⟩
  rw [this]
  refine fun n z => acyclic convex_univ univ_nonempty fun x _ => ?_
  by_cases m : x ∈ C
  exacts [⟨X, op.mem_nhds (le m), fun _ h _ => .inr h⟩, ⟨Cᶜ, cl.compl_mem_nhds m, fun _ h _ => .inl h⟩]

theorem exists_convex [FiniteDimensional ℝ V] {X : Set V} (op : IsOpen X) (cv : Convex ℝ X) (cp : IsCompact C) (le : C ⊆ X) :
    ∃ K, IsCompact K ∧ Convex ℝ K ∧ C ⊆ K ∧ K ⊆ X := by
  obtain ⟨F, fin, a, b⟩ : ∃ F : Set V, F.Finite ∧ F ⊆ X ∧ C ⊆ convexHull ℝ F := by
    refine cp.induction_on ⟨∅, by simp⟩ (fun s t u ⟨F, a, b, c⟩ => ⟨F, a, b, u.trans c⟩) (fun s t ⟨F, a, b, c⟩ ⟨G, a', b', c'⟩ =>
      ⟨F ∪ G, a.union a', union_subset b b', union_subset (c.trans (convexHull_mono subset_union_left))
        (c'.trans (convexHull_mono subset_union_right))⟩) fun x m => ?_
    obtain ⟨b, hb, k⟩ := exists_mem_interior_convexHull_affineBasis (op.mem_nhds (le m))
    exact ⟨_, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 hb), _, finite_range b, (subset_convexHull ℝ _).trans k, subset_rfl⟩
  exact ⟨_, fin.isCompact_convexHull ℝ, convex_convexHull ℝ _, b, convexHull_min a cv⟩

end ArtinAllFields.Ch.PD.Loc
