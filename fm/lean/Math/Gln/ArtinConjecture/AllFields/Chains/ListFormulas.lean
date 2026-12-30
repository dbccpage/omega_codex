import Gln.ArtinConjecture.AllFields.Chains.Basic
import Gln.ArtinConjecture.AllFields.Chains.AcyclicModels
noncomputable section
namespace ArtinAllFields.Ch
open ArtinSoluble.Z.K Shuffle Models
variable {I J M N : Type} [AddCommGroup M] [AddCommGroup N]

def aw (g : ℕ) (m : List I → List I → M) (s : List I) : M := m (s.take (s.length - g)) (s.drop (s.length - (g + 1)))

namespace Shuffle
variable {g : ℕ} {m : List I → List I → M} {s : List I} {x : I} {c c' : List I → M}

theorem alexanderWhitney_of_short (h : s.length ≤ g) : aw g m s = m [] s := by
  simp [aw, Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (h.trans g.le_succ)]

theorem aw_cons_of_length_eq (h : s.length = g) : aw g m (x :: s) = m [x] (x :: s) := by simp [aw, h]

theorem aw_cons_of_lt_length (h : g < s.length) : aw g m (x :: s) = aw g (fun t => m (x :: t)) s := by
  rw [aw, List.length_cons, Nat.succ_sub h.le, Nat.succ_sub h]
  rfl

theorem alexanderWhitney_eq_ite (g : ℕ) (h : ∀ t u, u.length ≠ g + 1 → m t u = 0) : AlexanderWhitney m s = if g < s.length then aw g m s else 0 := by
  induction s generalizing m with
  | nil => rfl
  | cons x s ih =>
    rw [AlexanderWhitney, ih fun _ => h _]
    obtain k | k | k := lt_trichotomy s.length g
    · simp [h _ (x :: s) (by simpa using k.ne), k.not_gt, k.not_ge]
    · simp [aw_cons_of_length_eq k, k]
    · simp [h _ (x :: s) (by simpa using k.ne'), aw_cons_of_lt_length k, k, k.le]

def dif (x : I) (c : List I → M) : List I → M
  | [] => c []
  | y :: s => dif y (fun t => c (y :: t) - c (x :: t)) s

def normalizedCochain (c : List I → M) : List I → M
  | [] => c []
  | x :: s => dif x (fun t => c (x :: t)) s

@[simp] theorem dif_zero : dif x (fun _ => (0 : M)) s = 0 := by induction s generalizing x <;> simp [dif, *]

theorem dif_sub : dif x c s - dif x c' s = dif x (fun t => c t - c' t) s := by
  induction s generalizing x c c' with
  | nil => rfl
  | cons y s ih => simp only [dif, ih, sub_sub_sub_comm (c _) (c _)]

theorem addMonoidHom_map_nor (f : M →+ N) : f (normalizedCochain c s) = normalizedCochain (fun t => f (c t)) s := by
  have k (s : List I) (x c) : f (dif x c s) = dif x (fun t => f (c t)) s := by induction s generalizing x c <;> simp [dif, *]
  cases s <;> simp [normalizedCochain, k]

theorem nor_list_map (f : J → I) (s : List J) : normalizedCochain c (s.map f) = normalizedCochain (fun t => c (t.map f)) s := by
  have k (s : List J) (x) (c : List I → M) : dif (f x) c (s.map f) = dif x (fun t => c (t.map f)) s := by
    induction s generalizing x c <;> simp [dif, *]
  cases s <;> simp [normalizedCochain, k]

theorem normalize_mem_addSubgroup {S : AddSubgroup M} (h : ∀ t, t.length = s.length → c t ∈ S) : normalizedCochain c s ∈ S := by
  have k (s : List I) (x) (c : List I → M) (h : ∀ t, t.length = s.length → c t ∈ S) : dif x c s ∈ S := by
    induction s generalizing x c with
    | nil => exact h _ rfl
    | cons y s ih => exact ih _ _ fun t e => sub_mem (h _ (by simpa)) (h _ (by simpa))
  cases s
  exacts [h _ rfl, k _ _ _ fun t e => h _ (by simpa)]

theorem normal_nor (c : List I → M) : Normal (normalizedCochain c) := fun s x t => by
  have k (s y) (c : List I → M) : dif y c (s ++ x :: x :: t) = 0 := by induction s generalizing y c <;> simp [dif, *]
  cases s <;> simp [normalizedCochain, dif, k]

theorem cob_nor_eq_nor_cob : cob (normalizedCochain c) s = normalizedCochain (cob c) s := by
  have a (s x y) (c : List I → M) : cob (dif x c) (y :: s) = dif y c s := by
    induction s generalizing x y c with
    | nil => simp [cob_cons, dif]
    | cons z s ih => rw [cob_cons]; simp only [dif]; rw [ih, dif_sub]; simp
  have b (s x) (c : List I → M) : dif x (cob c) s = 0 := by
    induction s generalizing x c with
    | nil => rfl
    | cons z s ih => simp only [dif, cob_cons, sub_sub_sub_cancel_left, ← cob_sub]; exact ih _ _
  cases s with
  | nil => rfl
  | cons x s =>
    simp only [normalizedCochain.eq_2, cob_cons]
    rw [← dif_sub, b]
    cases s with
    | nil => rfl
    | cons y s => rw [a, normalizedCochain, dif_sub]; simp [dif]

theorem ev_ite_mem (P : I → Prop) [DecidablePred P] (z) : ev (fun x => if P x then FreeAbelianGroup.of x else 0) z ∈ sp P := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact zero_mem _
  | of x => rw [ev_of]; split_ifs with h; exacts [of_mem h, zero_mem _]
  | neg x h => rwa [map_neg, neg_mem_iff]
  | add x y a b => rw [map_add]; exact add_mem a b

end Shuffle

theorem coboundary_alexanderWhitney₂ (g : ℕ) {m : List I → List I → M} (h : m [] = 0) (s : List I) :
    cob (aw g m) s = aw g (fun t u => cob (m · u) t) s + (-1 : ℤ) ^ (s.length + g) • aw (g + 1) (fun t => cob (m t)) s := by
  by_cases l : s.length ≤ g + 1
  · have a : cob (aw g m) s = 0 := (cob_congr fun t _ e => by rw [alexanderWhitney_of_short (by omega), h]; rfl).trans cob_zero
    have b (t u : List I) (e : t.length ≤ 1) : cob (m · u) t = 0 := by rcases t with _ | ⟨_, _ | _⟩ <;> simp [cob_cons, h] at e ⊢
    rw [a, alexanderWhitney_of_short l, aw, b _ _ (by simp; omega)]
    simp [h, Pi.zero_def]
  clear h
  induction s generalizing m with
  | nil => simp at l
  | cons x s ih =>
    rw [List.length_cons] at l
    rw [cob_cons, aw_cons_of_lt_length (g := g) (by omega)]
    by_cases e : s.length = g + 1
    · rw [aw_cons_of_length_eq e, cob_congr fun t _ k => aw_cons_of_length_eq (by omega)]
      obtain ⟨y, t, rfl⟩ := List.exists_cons_of_length_eq_add_one e
      obtain rfl : t.length = g := by simpa using e
      rw [Even.neg_one_pow ⟨t.length + 1, by simp; omega⟩, cob_cons (c := m [x])]
      simp [aw, cob_cons]
    · rw [aw_cons_of_lt_length (by omega), cob_congr fun t _ k => aw_cons_of_lt_length (by omega), ih (by omega)]
      simp only [aw, cob_cons, List.length_cons]
      module

theorem eilenbergZilber_coboundary₃ {c : List (I × J) → M} (h : c [] = 0) (s : List I) (t : List J) :
    ez (cob c) s t = cob (ez c · t) s - (-1 : ℤ) ^ s.length • cob (ez c s) t := by
  simpa [h] using ez_cob_eq_cob_sub_sign_smul_cob c s t

theorem exists_finsupp_eilenbergZilber_eq_sum (s : List I) (t : List J) : ∃ z : List (I × J) →₀ ℤ,
    (∀ r ∈ z.support, r ≠ [] ∧ r.length + 1 = s.length + t.length ∧ (∀ i, i ∈ r.map Prod.fst ↔ i ∈ s) ∧ ∀ j, j ∈ r.map Prod.snd ↔ j ∈ t) ∧
    ∀ (M : Type) [AddCommGroup M] (c : List (I × J) → M), ez c s t = z.sum fun r n => n • c r := by
  refine ⟨ez (Finsupp.single · 1) s t, ?_, fun M _ c => by rw [← Finsupp.linearCombination_apply, map_eilenbergZilber₂]; simp⟩
  exact ez_mem_of_forall_mem (S := Finsupp.supported ℤ ℤ {r : List (I × J) | r ≠ [] ∧ r.length + 1 = s.length + t.length ∧
    (∀ i, i ∈ r.map Prod.fst ↔ i ∈ s) ∧ ∀ j, j ∈ r.map Prod.snd ↔ j ∈ t}) fun r a b c d => Finsupp.single_mem_supported ℤ 1 ⟨a, b, c, d⟩

theorem eilenbergZilber_list_map {I' J' : Type} (f : I' → I) (g : J' → J) (c : List (I × J) → M) (s t) :
    ez c (List.map f s) (List.map g t) = ez (fun r => c (r.map (Prod.map f g))) s t := ez_list_map_map f g c s t

theorem ez_eq_sign_smul_ez_swap (c : List (I × J) → M) (s t) :
    ez c s t = (-1 : ℤ) ^ ((s.length + 1) * (t.length + 1)) • ez (fun r => c (r.map Prod.swap)) t s := ez_eq_neg_one_pow_smul_swap c s t

theorem ez_ez_assoc {L : Type} (c : List ((I × J) × L) → M) (s t u) :
    ez (ez c · u) s t = ez (ez (fun r => c (r.map (Equiv.prodAssoc I J L).symm)) s) t u := ez_ez_eq_ez_prodAssoc c s t u

theorem ez_aw_projection_formula (g : ℕ) {m : List (I × J) → List J → M} (h : m [] = 0) (n : ∀ r, Normal (m r)) (s t) :
    ez (aw g fun r u => m r (u.map Prod.snd)) s t = aw g (fun t u => ez (m · u) s t) t := by
  by_cases l : s.length + t.length ≤ g + 1
  · rw [eilenbergZilber_congr₂ fun r _ e _ _ => alexanderWhitney_of_short (by omega)]
    cases s with
    | nil => simp [aw]
    | cons x s => rw [alexanderWhitney_of_short (by simp at l; omega)]; simp [h]
  suffices k : ez (aw g fun r u => m r (u.map Prod.snd)) s t = if g < t.length then aw g (fun t u => ez (m · u) s t) t else 0 by
    rw [k, ite_eq_left_iff]
    intro e
    simp [alexanderWhitney_of_short (not_lt.1 e), h]
  clear h
  induction s, t using Shuffle.ind generalizing m with
  | l | r => simp [aw]
  | cons x s y t a b =>
    simp only [List.length_cons] at *
    by_cases e : s.length + t.length = g
    · rw [ez_cons_cons_congr (c' := fun r => m [(x, y)] (r.map Prod.snd)) fun r k => aw_cons_of_length_eq (k.trans e), ez_map_snd_cons_of_normal (n _)]
      cases s with
      | nil => simp at e; simp [e, aw_cons_of_length_eq e, eilenbergZilber_cons_cons₂]
      | cons z s => rw [if_neg (by simp at e; omega)]; simp
    have z {t : List J} (h : s.length + t.length ≠ 0) (a : M) : e0 s • e0 t • a = 0 := by cases s <;> cases t <;> simp at h ⊢
    rw [eilenbergZilber_cons_cons₂, z (by omega), eilenbergZilber_congr₂ (s := s) fun r _ k _ _ => aw_cons_of_lt_length (by simp at k; omega),
      eilenbergZilber_congr₂ (t := t) fun r _ k _ _ => aw_cons_of_lt_length (by simp at k; omega),
      a (m := fun r => m ((x, y) :: r)) (fun _ => n _) (by omega), b (m := fun r => m ((x, y) :: r)) (fun _ => n _) (by omega)]
    obtain k | k | k := lt_trichotomy t.length g
    · simp [k.not_gt, k.not_ge]
    · simp only [aw_cons_of_length_eq k, eilenbergZilber_cons_cons₂]
      rw [z (by rw [List.length_nil]; omega)]
      simp [k]
    · simp only [aw_cons_of_lt_length k, eilenbergZilber_cons_cons₂]
      simp only [aw]
      rw [z (by rw [List.length_take]; omega)]
      simp [k, k.le]

theorem exists_normal : ∃ (ν : ∀ n, (Fin n → Fin n) →₀ ℤ) (h : ∀ n, (Fin (n + 1) → Fin n) →₀ ℤ), ∀ (I M : Type) [AddCommGroup M] (c : List I → M),
    let H := fun (c : List I → M) (s : List I) => (h s.length).sum fun f n => n • c (.ofFn (s.get ∘ f))
    let c' := fun s : List I => (ν s.length).sum fun f n => n • c (.ofFn (s.get ∘ f))
    Normal c' ∧ ∀ s, c s - c' s = cob (H c) s + H (cob c) s := by
  let K (I : Type) := hl (simplex I) id fun s => b₁ s - normalizedCochain b₁ s
  have rk {I : Type} (s : List I) : K I s ∈ sp fun y => y.tl.length = s.length :=
    hl_mem_sp_rk_eq_length (U := simplex I) _ (fun s => sub_mem (b₁_mem fun _ e => congrArg List.length e)
      (normalize_mem_addSubgroup fun t l => b₁_mem fun _ e => (congrArg List.length e).trans l)) s
  choose ν hν using fun n => exists_finsupp (normalize_mem_addSubgroup (S := sp fun t : List (Fin n) => t.length = n) (c := .of) (s := List.finRange n)
    fun t e => of_mem (by simpa using e)) (List.ofFn (n := n)) id fun _ => exists_ofFn
  choose h hh using fun n => exists_finsupp (rk (List.finRange n)) (List.ofFn (n := n + 1)) NonemptySimplex.l
    fun x e => exists_ofFn (by simpa [NonemptySimplex.len] using e)
  refine ⟨ν, h, fun I M _ c => ?_⟩
  intro H c'
  have e : c' = normalizedCochain c := funext fun s => by
    simp only [c', ← List.map_ofFn]
    exact (hν s.length M fun t => c (t.map s.get)).trans (by rw [addMonoidHom_map_nor]; simp only [ev_of, id]; rw [← nor_list_map, List.map_get_finRange])
  have eH (c) : H c = fun s => ev (fun x => c x.l) (K I s) := funext fun s => (by
    simp only [H, ← List.map_ofFn]
    refine (hh s.length M fun t => c (t.map s.get)).trans ?_
    have : Natural (List.map s.get) (NonemptySimplex.map s.get) (K _) (K _) :=
      natural_hl _ _ (simplex_cone _) fun t => by simp only [map_sub, addMonoidHom_map_nor, b₁_map, nor_list_map]
    conv_rhs => rw [← List.map_get_finRange s, ← this, map_ev]
    simp)
  simp only [e, eH]
  refine ⟨normal_nor c, fun s => ?_⟩
  have k : ev (simplex I).bd (K I s) = b₁ s - normalizedCochain b₁ s - cob (K I) s := boundary_listConeHomotopy _ (sub_self _)
    (fun s => by simp only [map_sub, addMonoidHom_map_nor, bd_b₁, cob_sub]; rw [cob_nor_eq_nor_cob]) (fun s => by
      simp only [map_sub, addMonoidHom_map_nor, ε_b₁]
      rcases s with _ | ⟨_, _ | _⟩ <;> simp [normalizedCochain, dif]) s
  cases s with
  | nil => simp [normalizedCochain, K, hl, b₁]
  | cons x s =>
    apply_fun ev fun x => c x.l at k
    rw [map_ev, ev_congr (rk _) (c' := fun x => cob c x.l)] at k
    · rw [k]
      simp only [map_sub, addMonoidHom_map_nor, map_cob, ev_b₁]
      simp [normalizedCochain]
    · intro y l
      have : e1 y.l = 0 := (simplex I).ε_rk y (by simp [simplex, l])
      simp [simplex, map_cob, ev_b₁, cob_sub, cob_e0, this]

theorem exists_cupOne (g g' : ℕ) : ∃ z : ∀ n, (Fin (g + 1) → Fin n) × (Fin (g' + 1) → Fin n) →₀ ℤ,
    ∀ (I M : Type) [AddCommGroup M] (m : List I → List I → M) (s : List I), s.length = g + g' + 1 →
      (∀ t ⊆ s, ∀ u ⊆ s, t.length = g + 2 → u.length = g' + 1 → cob (m · u) t = 0) →
      (∀ t ⊆ s, ∀ u ⊆ s, t.length = g + 1 → u.length = g' + 2 → cob (m t) u = 0) →
      aw g' m s - (-1 : ℤ) ^ (g * g') • aw g (flip m) s =
        cob (fun t : List I => (z t.length).sum fun f n => n • m (.ofFn (t.get ∘ f.1)) (.ofFn (t.get ∘ f.2))) s := by
  let K (I : Type) := hl (square I I) (fun i => (i, i)) fun s => AlexanderWhitney b₂ s - AlexanderWhitney (tensorSymmetry b₂) s
  choose z hz using fun n => exists_finsupp (P := fun x : NonemptySimplex (Fin n) × NonemptySimplex (Fin n) => x.1.l.length = g + 1 ∧ x.2.l.length = g' + 1)
    (ev_ite_mem _ (K _ (List.finRange n))) (Prod.map (List.ofFn (n := g + 1)) (List.ofFn (n := g' + 1))) (Prod.map NonemptySimplex.l NonemptySimplex.l)
    fun x e => ⟨((exists_ofFn e.1).choose, (exists_ofFn e.2).choose), Prod.ext (exists_ofFn e.1).choose_spec (exists_ofFn e.2).choose_spec⟩
  refine ⟨z, fun I M _ m s l c₁ c₂ => ?_⟩
  let m' (t u : List I) := if t.length = g + 1 ∧ u.length = g' + 1 then m t u else 0
  have e (t : List I) : ((z t.length).sum fun f n => n • m (.ofFn (t.get ∘ f.1)) (.ofFn (t.get ∘ f.2))) =
      ev (fun x => m' x.1.l x.2.l) (K I t) := by
    have : Natural (List.map t.get) (Prod.map (NonemptySimplex.map t.get) (NonemptySimplex.map t.get)) (K _) (K _) :=
      natural_hl _ _ (fun _ => square_cone _ _ _) fun t => by simp only [map_sub, map_alexanderWhitney₂, AW_list_map, tensorSymmetry, map_zsmul, b₂_map, List.length_map]
    conv_rhs => rw [← List.map_get_finRange t, ← this, map_ev]
    simp only [← List.map_ofFn]
    refine (hz t.length M fun x => m (x.1.map t.get) (x.2.map t.get)).trans ?_
    simp [map_ev, m', apply_ite]
  have k : ev (square I I).bd (K I s) = AlexanderWhitney b₂ s - AlexanderWhitney (tensorSymmetry b₂) s - cob (K I) s := boundary_listConeHomotopy _ (sub_self _)
    (fun s => by
      have k (t u) : ev (square I I).bd (tensorSymmetry b₂ t u) = cob₂ (tensorSymmetry b₂) t u := by simp only [totalCoboundary_swap, tensorSymmetry, map_zsmul, bd_b₂]
      simp only [map_sub, map_alexanderWhitney₂, k, bd_b₂, cob_sub]
      rw [AW_cob_eq_cob_AW_add_sub, AW_cob_eq_cob_AW_add_sub]
      simp [tensorSymmetry])
    (fun s => by
      simp only [map_sub, map_alexanderWhitney₂, tensorSymmetry, map_zsmul, ε_b₂, sub_eq_zero]
      congr! 3 with t u
      rcases t with _ | ⟨_, _ | _⟩ <;> simp) s
  have mem : K I s ∈ sp fun x => x.1.l ⊆ s ∧ x.2.l ⊆ s := hl_mem _ (fun x h => square_in h h) fun r h =>
    sub_mem (AW_mem_addSubgroup fun t a u b _ _ => b₂_in (List.Subset.trans a h) (List.Subset.trans b h)) (AW_mem_addSubgroup fun t a u b _ _ => zsmul_mem (b₂_in (List.Subset.trans b h) (List.Subset.trans a h)) _)
  have val := ev_b₂ m' (by simp [m']) (by simp [m'])
  apply_fun ev fun x => m' x.1.l x.2.l at k
  rw [map_ev, ev_congr mem (c' := fun _ => 0), ev_zero, map_sub, eq_comm, sub_eq_zero, map_cob] at k
  · simp only [e, ← k, map_sub, map_alexanderWhitney₂, tensorSymmetry, map_zsmul, val]
    rw [alexanderWhitney_eq_ite g' (by simp +contextual [m']), alexanderWhitney_eq_ite g (by simp +contextual [m']), if_pos (by omega), if_pos (by omega)]
    have a : g + g' + 1 - g' = g + 1 := by omega
    have b : g + g' + 1 - g = g' + 1 := by omega
    have c : (-1 : ℤ) ^ ((g' + 1 + 1) * (g + 1 + 1)) = (-1) ^ (g * g') := by ring_nf; simp [pow_mul']
    simp [aw, m', l, a, b, c, flip]
  · intro x h
    have a : cob (m' · x.2.l) x.1.l = 0 := by
      by_cases k : x.1.l.length = g + 2 ∧ x.2.l.length = g' + 1
      exacts [(cob_congr fun t _ e => if_pos (by omega)).trans (c₁ _ h.1 _ h.2 k.1 k.2), (cob_congr fun t _ e => if_neg (by omega)).trans cob_zero]
    have b : cob (m' x.1.l) x.2.l = 0 := by
      by_cases k : x.1.l.length = g + 1 ∧ x.2.l.length = g' + 2
      exacts [(cob_congr fun t _ e => if_pos (by omega)).trans (c₂ _ h.1 _ h.2 k.1 k.2), (cob_congr fun t _ e => if_neg (by omega)).trans cob_zero]
    simp only [square, map_cob₂, val]
    simp [cob₂, a, b]

end ArtinAllFields.Ch
