import Gln.ArtinConjecture.AllFields.Chains.Orbits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination.Chains
noncomputable section
open scoped Classical
open Module
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open ArtinSoluble.Z.K (cob cob_cons map_cob cob_mem cob_congr cob_cob cob_sub cob_add cob_neg cob_map cob_nil prism map_prism cob_prism prism_mem)
open ArtinSoluble.L.Op.FiniteDomination (dl ex extend_delta ex_sub map_ex)
variable {I M W ι : Type} [AddCommGroup M] [AddCommGroup W] [Module ℝ W] {n : ℕ}

def Kills (K : Set (List I)) (c : List I → M) : Prop := ∀ s ∈ K, c s = 0

def miss (B : Set W) : Set (List W) := {s | ∀ y ∈ convexHull ℝ {v | v ∈ s}, y ∉ B}

theorem mem_miss_zero {s : List W} : s ∈ miss {0} ↔ 0 ∉ convexHull ℝ {v | v ∈ s} :=
  ⟨fun h m => h 0 m rfl, by rintro h _ m rfl; exact h m⟩

theorem mem_miss {B C : Set W} {s : List W} (cv : Convex ℝ C) (h : ∀ v ∈ s, v ∈ C) (k : ∀ y ∈ C, y ∉ B) : s ∈ miss B :=
  fun y m => k y (convexHull_min h cv m)

@[simp] theorem nil_mem_miss {B : Set W} : [] ∈ miss B := by simp [miss]

theorem miss_anti {B : Set W} {s t : List W} (h : t ⊆ s) (m : s ∈ miss B) : t ∈ miss B :=
  fun y hy => m y (convexHull_mono (fun _ k => h k) hy)

theorem map_mem_miss {W' : Type} [AddCommGroup W'] [Module ℝ W'] (f : W →ₗ[ℝ] W') {B : Set W'} {s : List W} :
    s.map f ∈ miss B ↔ s ∈ miss (f ⁻¹' B) := by
  have : {v | v ∈ s.map f} = f '' {v | v ∈ s} := by ext; simp
  simp only [miss, Set.mem_setOf_eq, this, ← f.image_convexHull, Set.forall_mem_image]; rfl

theorem Kills.cob {B : Set W} {c : List W → M} (h : Kills (miss B) c) : Kills (miss B) (cob c) := fun _ m =>
  cob_mem (S := (⊥ : AddSubgroup M)) fun t l _ => h t (miss_anti l m)

theorem Kills.mono {B C : Set W} {c : List W → M} (h : Kills (miss B) c) (l : B ⊆ C) : Kills (miss C) c :=
  fun s m => h s fun y hy k => m y hy (l k)

structure Gen (K : Set (List I)) (n : ℕ) (Q : List I →₀ ℤ) : Prop where
  cyc : ∀ {M : Type} [AddCommGroup M] {c : List I → M}, Kills K c → ex (cob c) Q = 0
  exact : ∀ {M : Type} [AddCommGroup M] {c : List I → M}, Kills K c → cob c = 0 → ex c Q = 0 → ∃ b, Kills K b ∧ cob b = c
  dual : ∃ θ : List I → ℤ, Kills K θ ∧ cob θ = 0 ∧ (∀ s, s.length ≠ n + 1 → θ s = 0) ∧ ex θ Q = 1

theorem cob_cone {c : List I → M} (h : cob c = 0) (x : I) : cob (fun t => c (x :: t)) = c :=
  funext fun s => (sub_eq_zero.1 (congrFun h (x :: s))).symm

theorem gen_zero (x : W) : Gen (miss .univ) 0 (dl [x]) := by
  have e : ∀ s ∈ miss (.univ : Set W), s = [] := fun s m =>
    List.eq_nil_iff_forall_not_mem.2 fun a h => m a (subset_convexHull _ _ h) trivial
  refine ⟨fun h => by simpa [cob_cons] using h [] (by simp), fun _ h z => ⟨_, fun s m => by simpa [e s m] using z, cob_cone h x⟩,
    fun s => if s.length = 1 then 1 else 0, fun s m => by simp [e s m], funext fun s => ?_, fun s h => if_neg h, by simp⟩
  rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩ <;> simp [cob_cons]

def half (B : Submodule ℝ W) (f : W →ₗ[ℝ] ℝ) : Set W := {y | y ∈ B ∧ 0 ≤ f y}

theorem cons_miss {B : Submodule ℝ W} {f : W →ₗ[ℝ] ℝ} {e : W} (he : e ∈ B) (hf : f e < 0) {s} (m : s ∈ miss (half B f)) :
    e :: s ∈ miss (half B f) := by
  rcases eq_or_ne s [] with rfl | ne
  · simp [miss, half, hf]
  rintro y hy ⟨h1, h2⟩
  rw [show {v | v ∈ e :: s} = insert e {v | v ∈ s} by ext; simp, convexHull_insert (s := {v | v ∈ s}) (List.exists_mem_of_ne_nil _ ne), mem_convexJoin] at hy
  obtain ⟨e, rfl, z, hz, a, b, ha, hb, ab, rfl⟩ := hy
  simp only [map_add, map_smul, smul_eq_mul] at h2
  have : 0 < b := hb.lt_of_ne (by rintro rfl; nlinarith)
  exact m z hz ⟨(B.smul_mem_iff this.ne').1 ((B.add_mem_iff_right (B.smul_mem _ he)).1 h1), by nlinarith⟩

theorem Gen.step {B : Submodule ℝ W} {f : W →ₗ[ℝ] ℝ} {e : W} (he : e ∈ B) (hf : f e = 1) {Q Q'} (h : Gen (miss (B : Set W)) n Q)
    (lo : ∀ {M : Type} [AddCommGroup M] {c : List W → M}, Kills (miss (half B f)) c → ex c Q = 0)
    (hi : ∀ {M : Type} [AddCommGroup M] {c : List W → M}, Kills (miss (half B (-f))) c → ex (cob c) Q' = ex c Q) :
    Gen (miss (B ⊓ LinearMap.ker f : Submodule ℝ W)) (n + 1) Q' := by
  have l1 : ((B ⊓ LinearMap.ker f : Submodule ℝ W) : Set W) ⊆ half B f := fun y m => ⟨m.1, (LinearMap.mem_ker.1 m.2).ge⟩
  have l2 : ((B ⊓ LinearMap.ker f : Submodule ℝ W) : Set W) ⊆ half B (-f) := fun y m => ⟨m.1, by simp [LinearMap.mem_ker.1 m.2]⟩
  have un : ∀ s ∈ miss ((B ⊓ LinearMap.ker f : Submodule ℝ W) : Set W), s ∈ miss (half B f) ∨ s ∈ miss (half B (-f)) := fun s m => by
    by_contra k
    simp only [miss, Set.mem_setOf_eq] at k; push Not at k
    obtain ⟨⟨x, x1, x2, x3⟩, y, y1, y2, y3⟩ := k
    obtain ⟨z, ⟨z1, z2⟩, z3⟩ := (((convex_convexHull ℝ {v | v ∈ s}).inter B.convex).linear_image f).ordConnected.out
      ⟨y, ⟨y1, y2⟩, rfl⟩ ⟨x, ⟨x1, x2⟩, rfl⟩ ⟨by simpa using y3, x3⟩
    exact m z z1 ⟨z2, z3⟩
  have split : ∀ {M : Type} [AddCommGroup M] {a : List W → M}, Kills (miss (B : Set W)) a →
      Kills (miss (half B (-f))) ((miss (half B f)).indicator a) ∧ Kills (miss (half B f)) fun s => (miss (half B f)).indicator a s - a s :=
    fun k => ⟨fun s m => Set.indicator_apply_eq_zero.2 fun m' => k s fun y hy b =>
      (le_total 0 (f y)).elim (fun l => m' y hy ⟨b, l⟩) fun l => m y hy ⟨b, by simpa⟩, fun s m => by simp [m]⟩
  refine ⟨fun k => (hi (k.mono l2)).trans (lo (k.mono l1)), fun {M _ c} k cl z => ?_, ?_⟩
  · have k1 : Kills (miss (half B f)) fun t => c (-e :: t) := fun s m => k.mono l1 _ (cons_miss (neg_mem he) (by simp [hf]) m)
    have k2 : Kills (miss (half B (-f))) fun t => c (e :: t) := fun s m => k.mono l2 _ (cons_miss he (by simp [hf]) m)
    obtain ⟨a, a1, a2⟩ := h.exact (c := fun t => c (e :: t) - c (-e :: t))
      (fun s m => sub_eq_zero.2 ((k2.mono (fun _ m => m.1) s m).trans (k1.mono (fun _ m => m.1) s m).symm))
      (funext fun s => by simp [cob_sub, cob_cone cl]) (by rw [ex_sub, lo k1, ← hi k2, cob_cone cl, z, sub_zero])
    refine ⟨fun t => c (e :: t) - cob ((miss (half B f)).indicator a) t, fun s m => ?_, funext fun s => by simp [cob_sub, cob_cone cl]⟩
    rcases un s m with m | m
    · have := (split a1).2.cob s m
      rw [cob_sub, sub_eq_zero, a2] at this
      simpa [this] using k1 s m
    · simpa [(split a1).1.cob s m] using k2 s m
  · obtain ⟨θ, t1, t2, t3, t4⟩ := h.dual
    refine ⟨cob ((miss (half B f)).indicator θ), fun s m => (un s m).elim (fun m => ?_) ((split t1).1.cob s), funext fun _ => cob_cob,
      fun s l => cob_mem (S := (⊥ : AddSubgroup ℤ)) fun t _ k => by simp [t3 t (by omega)], ?_⟩
    · simpa [cob_sub, t2] using (split t1).2.cob s m
    · rw [hi (split t1).1, ← t4, ← sub_eq_zero, ← ex_sub, lo (split t1).2]

variable (b : Basis ι ℝ W)

def flat : List ι → Submodule ℝ W
  | [] => ⊤
  | i :: l => flat l ⊓ LinearMap.ker (b.coord i)

theorem mem_flat {l : List ι} {x} : x ∈ flat b l ↔ ∀ i ∈ l, b.repr x i = 0 := by induction l <;> simp [flat, and_comm, *]

theorem basis_mem_flat {l : List ι} {i} (h : i ∉ l) : b i ∈ flat b l := (mem_flat b).2 fun j m => by simp [Finsupp.single_apply]; grind

theorem flat_eq {l : List ι} (h : ∀ i, i ∈ l) : (flat b l : Set W) = {0} := by ext x; simp [mem_flat, h, b.ext_elem_iff (x := x)]

theorem miss_half {B : Submodule ℝ W} {f : W →ₗ[ℝ] ℝ} {s : List W} (h : ∀ v ∈ s, f v < 0) : s ∈ miss (half B f) :=
  mem_miss (convex_halfSpace_lt f.isLinear 0) h fun _ l m => m.2.not_gt l

theorem gen_simplex {x : W} (hx : ∀ i, b.repr x i < 0) : ∀ {l : List ι}, l.Nodup → Gen (miss (flat b l : Set W)) l.length (dl (l.map b ++ [x]))
  | [], _ => gen_zero x
  | i :: l, h => by
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 h
    have ih := gen_simplex hx nd
    refine ih.step (basis_mem_flat b ni) (by simp) (fun k => ?_) fun {M _ c} k => ?_
    · rw [extend_delta]
      let g : W →ₗ[ℝ] ℝ := ∑ j ∈ l.toFinset, b.coord j
      have g1 : g x ≤ 0 := by simpa [g] using Finset.sum_nonpos fun j _ => (hx j).le
      refine k _ (mem_miss (convex_halfSpace_lt (((g x - 1) / b.repr x i) • b.coord i - g).isLinear 0) (fun v m => ?_) fun y hy m => ?_)
      · simp only [List.mem_append, List.mem_map, List.mem_singleton] at m
        obtain ⟨j, m, rfl⟩ | rfl := m
        · simp [g, Finsupp.single_apply, m, ne_of_mem_of_not_mem m ni]
        · simp [(hx i).ne]
      · have : g y = 0 := by simpa [g] using Finset.sum_eq_zero fun j hj => (mem_flat b).1 m.1 j (List.mem_toFinset.1 hj)
        exact (mul_nonneg (div_nonneg_of_nonpos (by linarith : g x - 1 ≤ 0) (hx i).le) m.2).not_gt (by simpa [this] using hy)
    · simpa [cob_cons] using ih.cyc (c := fun t => c (b i :: t)) fun s m =>
        k _ (cons_miss (basis_mem_flat b ni) (by simp) fun y hy k => m y hy k.1)

section
variable {A : Type} [AddCommGroup A] (e : ι → A) (x : A)

def cube : List ι → List A →₀ ℤ
  | [] => dl [x]
  | i :: l => ex (prism (· + e i) id dl) (cube l)

theorem ex_cube (c : List A → M) (i l) : ex c (cube e x (i :: l)) = ex (prism (· + e i) id c) (cube e x l) := by
  simp [cube, map_ex, map_prism]

theorem ex_cob_cube (c : List A → M) (i l) : ex (cob c) (cube e x (i :: l)) =
    ex c (cube e x l) - ex (fun s => c (s.map (· + e i))) (cube e x l) - ex (cob (prism (· + e i) id c)) (cube e x l) := by
  rw [ex_cube, ← ex_sub, ← ex_sub]; simp [cob_prism]

theorem prism_shift (a a' : A) (c : List A → M) (s : List A) :
    prism (· + a) id c (s.map (· + a')) = prism (· + a) id (fun t => c (t.map (· + a'))) s := by
  induction s generalizing c <;> simp [prism, Function.comp_def, add_right_comm _ a a', *]

theorem cube_periodic (l) {c : List A → M} (nil : c [] = 0) (h : ∀ i s, c (List.map (· + e i) s) = c s) : ex (cob c) (cube e x l) = 0 := by
  induction l generalizing c with
  | nil => simpa [cube, cob_cons]
  | cons i l ih => rw [ex_cob_cube, ih rfl fun j s => by simp [prism_shift, h]]; simp [h]
end

variable {x : W} (hx : ∀ i, b.repr x i = -1 / 2)
include hx

theorem cube_supp {l : List ι} (nd : l.Nodup) {c : List W → M}
    (h : ∀ s, (∀ v ∈ s, ∀ i, b.repr v i = -1 / 2 ∨ i ∈ l ∧ b.repr v i = 1 / 2) → c s = 0) : ex c (cube b x l) = 0 := by
  induction l generalizing c with
  | nil => simpa [cube] using h _ (by simpa)
  | cons i l ih =>
    rw [List.nodup_cons] at nd
    rw [ex_cube]
    refine ih nd.2 fun s hs => prism_mem (S := (⊥ : AddSubgroup M)) fun t ht _ => h t fun v m j => ?_
    obtain ⟨w, mw, e | e⟩ := ht v m <;> have := hs w mw j <;> rw [e]
    · simp only [map_add, Finsupp.add_apply, b.repr_self, Finsupp.single_apply]; grind
    · grind

theorem cube_bd {l : List ι} (nd : l.Nodup) {c : List W → M} (nil : c [] = 0)
    (h : ∀ s, ∀ i ∈ l, ∀ t ≠ 0, (∀ v ∈ s, b.repr v i = t) → c s = 0) : ex (cob c) (cube b x l) = 0 := by
  induction l generalizing c with
  | nil => simpa [cube, cob_cons]
  | cons i l ih =>
    rw [List.nodup_cons] at nd
    rw [ex_cob_cube, ih nd.2 rfl, cube_supp b hx nd.2, cube_supp b hx nd.2]
    · simp
    · exact fun s hs => h _ i (by simp) (1 / 2) (by simp) (List.forall_mem_map.2 fun v m => by have := hs v m i; simp; grind)
    · exact fun s hs => h _ i (by simp) (-1 / 2) (by simp) fun v m => by have := hs v m i; grind
    · refine fun s j m t ne hs => prism_mem (S := (⊥ : AddSubgroup M)) fun r hr _ => h r j (by simp [m]) t ne fun v k => ?_
      obtain ⟨w, kw, e | e⟩ := hr v k <;> simp [e, hs w kw, ne_of_mem_of_not_mem m nd.1]

theorem gen_cube : ∀ {l : List ι}, l.Nodup → Gen (miss (flat b l : Set W)) l.length (cube b x l)
  | [], _ => gen_zero x
  | i :: l, h => by
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 h
    refine (gen_cube nd).step (basis_mem_flat b ni) (by simp) (fun k => ?_) fun {M _ c} k => ?_
    · exact cube_supp b hx nd fun s hs => k _ (miss_half fun v m => by have := hs v m i; simp; grind)
    rw [ex_cob_cube, cube_bd b hx nd rfl, sub_zero, sub_eq_self]
    · exact cube_supp b hx nd fun s hs => k _ (miss_half (List.forall_mem_map.2 fun v m => by have := hs v m i; simp; grind))
    · refine fun s j m t ne hs => prism_mem (S := (⊥ : AddSubgroup M)) fun r hr _ => k r
        (mem_miss (convex_hyperplane (b.coord j).isLinear t) (fun v k => ?_) fun y hy k => ne (hy.symm.trans ((mem_flat b).1 k.1 j m)))
      obtain ⟨w, kw, e | e⟩ := hr v k <;> simp [e, hs w kw, ne_of_mem_of_not_mem m ni]

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
