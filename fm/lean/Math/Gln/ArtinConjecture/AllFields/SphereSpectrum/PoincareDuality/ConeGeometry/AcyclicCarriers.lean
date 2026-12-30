import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Pairing
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.FiniteRankHomotopy
noncomputable section
open Filter Topology Set
open ArtinSoluble.Z.K (cob_cons map_cob cob_mem cob_congr cob_cob cob_sub cob_add cob_map cob_nil cob_zero)
open ArtinSoluble.L.Op.FiniteDomination hiding Ch dl ex bd mp sp
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃.ConeGeometry
open Ch Ch.PD
variable {Γ I J V : Type} [Group Γ] [MulAction Γ I] [MulAction Γ J]

def Acyc (N : List J → Prop) : Prop := ∀ n, ∀ z ∈ sp N n, bd z = 0 → ∃ w ∈ sp N (n + 1), bd w = z

theorem exists_boundary_of_contiguous {N : List J → Prop} {n z} (f : J → J) (hz : z ∈ sp N n) (cl : bd z = 0)
    (h : ∀ t r, N t → (∀ y ∈ r, y ∈ t ∨ ∃ x ∈ t, f x = y) → N r) : ∃ w ∈ sp N (n + 1), bd w = z - mp f z := by
  let F (s : List J) := dl (s.map f)
  refine ⟨ex (ht F) z, ex_mem hz fun t a l r m => ?_, ?_⟩
  · obtain ⟨b, c⟩ := ht_ne (F := F) (fun s t k => by rw [← kroneckerDelta_ne_zero_iff.1 k, List.length_map]) (Finsupp.mem_support_iff.1 m)
    refine ⟨h t r a fun y m => (b y m).imp_right fun ⟨u, i, _, v, j, m⟩ => ?_, l ▸ c⟩
    exact List.mem_map.1 (List.map_subset f i (kroneckerDelta_ne_zero_iff.1 j ▸ m))
  · rw [map_ex]
    simp only [bd_ht (F := F) rfl (fun s => by simp only [F, boundary_delta, cob_map]), ex_sub, ex_id, ← ex_bd, cl, map_zero, sub_zero]
    rfl

variable (Γ) in
structure IsCar (C : List I → List J → Prop) : Prop where
  mono : ∀ s s' r, s ⊆ s' → C s r → C s' r
  act : ∀ (γ : Γ) s r, C s r → C (s.map (γ • ·)) (r.map (γ • ·))
  acy : ∀ s, s ≠ [] → Acyc (C s)

variable [IsCancelSMul Γ I] {C : List I → List J → Prop}

variable (Γ I) in
theorem gauge : ∃ g : I → Γ, ∀ (γ : Γ) x, g (γ • x) = γ * g x :=
  (Top.exists_gauge Γ I).imp fun _ h γ x => h x (fun _ => IsCancelSMul.eq_one_of_smul) γ

theorem IsCar.fill (h : IsCar Γ C) : ∃ φ : ℕ → List I → (List J →₀ ℤ) → List J →₀ ℤ,
    (∀ n (γ : Γ) s z, φ n (List.map (γ • ·) s) (mp (γ • ·) z) = mp (γ • ·) (φ n s z)) ∧
    ∀ n s, s ≠ [] → ∀ z ∈ sp (C s) n, bd z = 0 → φ n s z ∈ sp (C s) (n + 1) ∧ bd (φ n s z) = z := by
  have acy : ∀ s, s ≠ [] → ∀ n, ∀ z ∈ sp (C s) n, bd z = 0 → ∃ w ∈ sp (C s) (n + 1), bd w = z := h.acy
  choose! fill f1 f2 using acy
  obtain ⟨g, hg⟩ := gauge Γ I
  have mv (γ : Γ) {s n z} (hz : z ∈ sp (C s) n) : mp (γ • ·) z ∈ sp (C (s.map (γ • ·))) n := ex_mem hz fun t a l => delta_mem_span (h.act γ _ _ a) (by simpa)
  refine ⟨fun n s z => s.head?.elim 0 fun x => mp (g x • ·) (fill (s.map ((g x)⁻¹ • ·)) n (mp ((g x)⁻¹ • ·) z)),
    fun n γ s z => by cases s <;> simp [hg, mp_mp, mul_smul, Function.comp_def], fun n s ne z m cl => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, s.head? = some x := ⟨_, List.head?_eq_some_head ne⟩
  have c (γ : Γ) : bd (mp (γ • ·) z) = 0 := by rw [bd_mp, cl, map_zero]
  simp only [hx, Option.elim_some]
  exact ⟨by simpa [Function.comp_def] using mv (g x) (f1 _ (by simpa) _ _ (mv (g x)⁻¹ m) (c _)),
    by rw [bd_mp, f2 _ (by simpa) _ _ (mv _ m) (c _)]; simp [mp_mp, mp_id]⟩

theorem IsCar.exists_op (h : IsCar Γ C) (nil : C [] []) : ∃ S, IsOp Γ S ∧ ∀ s t, S s t ≠ 0 → C s t := by
  obtain ⟨φ, e, k⟩ := h.fill
  let S := rc (dl []) fun s => φ (s.length - 1) s
  have key (s : List I) : S s ∈ sp (C s) s.length ∧ bd (S s) = cob S s := by
    induction s using faces with
    | nil => exact ⟨delta_mem_span nil rfl, boundary_delta⟩
    | cons s n ih =>
      have := k (s.length - 1) s n (cob S s) (cob_mem fun t u l => chainSpan_mono (ih t l).1 (h.mono _ _ · u) (by omega))
        (by rw [map_cob bd, cob_congr fun t _ l => (ih t l).2]; simp)
      rw [show S s = _ from rc_eq n]
      rwa [Nat.sub_add_cancel (List.length_pos_iff.2 n)] at this
  exact ⟨S, ⟨fun γ => rc_map _ _ (by simp) fun x s z => by simp only [e, List.length_map], rfl, fun s => (key s).2,
    fun s t m => ((key s).1 (Finsupp.mem_support_iff.2 m)).2⟩, fun s t m => ((key s).1 (Finsupp.mem_support_iff.2 m)).1⟩

theorem IsCar.exists_htpy {C : List I → List I → Prop} (h : IsCar Γ C) (self : ∀ s, C s s) {F} (op : IsOp Γ F) (car : ∀ s t, F s t ≠ 0 → C s t) :
    ∃ H, Eqv Γ H ∧ H [] = 0 ∧ (∀ s, bd (H s) = dl s - F s - cob H s) ∧ ∀ s t, H s t ≠ 0 → C s t := by
  obtain ⟨φ, e, k⟩ := h.fill
  let H := rc 0 fun s z => φ s.length s (dl s - F s - z)
  have key (s : List I) : H s ∈ sp (C s) (s.length + 1) ∧ bd (H s) = dl s - F s - cob H s := by
    induction s using faces with
    | nil => simp [op.nil, show H [] = 0 from rfl]
    | cons s n ih =>
      rw [show H s = _ from rc_eq n]
      refine k s.length s n (dl s - F s - cob H s) (sub_mem (sub_mem (delta_mem_span (self s) rfl) ?_) (cob_mem fun t u l => chainSpan_mono (ih t l).1 (h.mono _ _ · u) l))
        (by rw [map_sub, map_cob bd, cob_congr fun t _ l => (ih t l).2]; simp [cob_sub, op.bd])
      exact fun t m => ⟨car s t (Finsupp.mem_support_iff.1 m), op.len s t (Finsupp.mem_support_iff.1 m)⟩
  exact ⟨H, fun γ => rc_map _ _ (by simp) fun x s z => by simp only [← e, List.length_map, map_sub, map_delta₂, op.eqv γ], rfl, fun s => (key s).2,
    fun s t m => ((key s).1 (Finsupp.mem_support_iff.2 m)).1⟩

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

def hl (s : List V) : Set V := convexHull ℝ {x | x ∈ s}

def cn (B : Set V) : Set V := {x | ∃ c ≥ (0 : ℝ), ∃ y ∈ B, c • y = x}

theorem mem_hull_of_mem₂ {s : List V} {x} (h : x ∈ s) : x ∈ hl s := subset_convexHull ℝ _ h
theorem hl_subset_of_convex {s : List V} {K} (c : Convex ℝ K) (h : ∀ x ∈ s, x ∈ K) : hl s ⊆ K := convexHull_min h c
theorem hull_subset_hull {s t : List V} (h : ∀ x ∈ s, x ∈ hl t) : hl s ⊆ hl t := hl_subset_of_convex (convex_convexHull _ _) h

theorem exists_sub (π : I → V) (cv : Convex ℝ (range π)) (lin : ∀ γ : Γ, ∃ A : V →ₗ[ℝ] V, ∀ j, π (γ • j) = A (π j)) (ok Sm : List I → Prop)
    (anti : ∀ s t, s ⊆ t → ok t → ok s) (ok_act : ∀ (γ : Γ) s, ok (List.map (γ • ·) s) → ok s) (act : ∀ (γ : Γ) s, Sm s → Sm (s.map (γ • ·)))
    (near : ∀ s, ok s → ∀ x ∈ hl (s.map π), ∃ W ∈ 𝓝[hl (s.map π)] x, ∀ t, (∀ y ∈ t, π y ∈ W) → Sm t) :
    ∃ S, IsOp Γ S ∧ ∀ s t : List I, S s t ≠ 0 → (∀ y ∈ t, π y ∈ hl (s.map π)) ∧ (ok s → t ≠ [] → Sm t) := by
  let In (t s : List I) := ∀ y ∈ t, π y ∈ hl (s.map π)
  have sub {t s : List I} (u : t ⊆ s) : In t s := fun y m => mem_hull_of_mem₂ (List.mem_map_of_mem (u m))
  have tr {r t s} (a : In r t) (b : In t s) : In r s := fun y m => hull_subset_hull (List.forall_mem_map.2 b) (a y m)
  have mv (γ : Γ) {t s} (a : In t s) : In (t.map (γ • ·)) (s.map (γ • ·)) := List.forall_mem_map.2 fun y m => by
    obtain ⟨A, e⟩ := lin γ
    rw [e]
    exact hl_subset_of_convex (K := A ⁻¹' hl _) ((convex_convexHull _ _).linear_preimage A)
      (List.forall_mem_map.2 fun j m => by rw [mem_preimage, ← e]; exact mem_hull_of_mem₂ (List.mem_map_of_mem (List.mem_map_of_mem m))) (a y m)
  suffices h : IsCar Γ fun s t => In t s ∧ (ok s → ∀ r, r ≠ [] → In r t → Sm r) from
    (h.exists_op ⟨sub (by simp), fun _ r n k => by simpa [hl] using k _ (r.head_mem n)⟩).imp fun S k =>
      ⟨k.1, fun s t m => ⟨(k.2 s t m).1, fun o n => (k.2 s t m).2 o t n (sub (by simp))⟩⟩
  refine ⟨fun s s' r u k => ⟨tr k.1 (sub u), fun o => k.2 (anti _ _ u o)⟩, fun γ s t k => ⟨mv γ k.1, fun o r n i => ?_⟩, fun s ne n z hz cl => ?_⟩
  · rw [← mv_inv γ r]; exact act γ _ (k.2 (ok_act γ s o) _ (by simpa) (inv_mv γ t ▸ mv γ⁻¹ i))
  obtain ⟨w, hw, e⟩ := acyclic (C := hl (s.map π)) (S := fun K => K ⊆ hl (s.map π) → ok s → ∀ r, r ≠ [] → (∀ y ∈ r, π y ∈ K) → Sm r) (n := n) (z := mp π z)
    (convex_convexHull _ _) ⟨_, mem_hull_of_mem₂ (List.mem_map_of_mem (s.head_mem ne))⟩ (fun x m => by
      by_cases o : ok s
      · obtain ⟨W, a, b⟩ := near s o x m
        exact ⟨_, mem_nhdsWithin_iff_eventually.1 a, fun K u _ v _ r _ k => b r fun y m => u (k y m) (v (k y m))⟩
      · exact ⟨univ, univ_mem, fun _ _ _ _ k => (o k).elim⟩)
    (ex_mem hz fun t a l => delta_mem_span ⟨hl (t.map π), hull_subset_hull (List.forall_mem_map.2 a.1), convex_convexHull _ _, fun _ => a.2, fun _ => mem_hull_of_mem₂⟩ (by simpa))
    (by rw [bd_mp, cl, map_zero])
  have : Nonempty I := ⟨s.head ne⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : V → I, ∀ x ∈ range π, π (σ x) = x := ⟨_, fun _ => Function.invFun_eq⟩
  obtain ⟨v, hv, e'⟩ := exists_boundary_of_contiguous (fun j => σ (π j)) hz cl fun t r a b => by
    have : In r t := fun y i => by
      obtain m | ⟨x, m, rfl⟩ := b y i
      · exact mem_hull_of_mem₂ (List.mem_map_of_mem m)
      · rw [hσ _ ⟨x, rfl⟩]; exact mem_hull_of_mem₂ (List.mem_map_of_mem m)
    exact ⟨tr this a.1, fun o u n i => a.2 o u n (tr i this)⟩
  refine ⟨v + mp σ w, add_mem hv (ex_mem hw fun t ⟨K, a, b, c, d⟩ l => delta_mem_span ?_ (by simpa)), by rw [map_add, e', bd_mp, e, mp_mp, sub_add_cancel]⟩
  have k : ∀ y ∈ t.map σ, π y ∈ K := List.forall_mem_map.2 fun x m => by
    rw [hσ x (hl_subset_of_convex cv (List.forall_mem_map.2 fun j _ => ⟨j, rfl⟩) (a (d x m)))]; exact d x m
  exact ⟨fun y m => a (k y m), fun o r n i => c a o r n fun y m => hl_subset_of_convex b (List.forall_mem_map.2 k) (i y m)⟩

end ArtinAllFields.SphereSpectrum.PoincareDuality₃.ConeGeometry
