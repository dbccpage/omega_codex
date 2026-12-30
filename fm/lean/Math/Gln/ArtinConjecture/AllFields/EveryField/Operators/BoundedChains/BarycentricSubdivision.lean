import Gln.ArtinConjecture.AllFields.Chains.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.BoundedChains
open ArtinSoluble.Z.K Filter Finsupp
variable {I J ι M M' : Type} [AddCommGroup M] [AddCommGroup M']

abbrev ListChains (J : Type) := List J →₀ ℤ
def gen (s : List J) : ListChains J := single s 1
def lin (η : List J → M) : ListChains J →+ M := (linearCombination ℤ η).toAddMonoidHom
@[simp] theorem lin_gen (η : List J → M) (s) : lin η (gen s) = η s := by simp [lin, gen]
theorem lin_eq (η : List J → M) (z : ListChains J) : lin η z = ∑ s ∈ z.support, z s • η s := rfl
theorem map_lin (f : M →+ M') (η : List J → M) (z) : f (lin η z) = lin (fun s => f (η s)) z := by simp [lin_eq]
theorem lin_sub (η η' : List J → M) (z) : lin (fun s => η s - η' s) z = lin η z - lin η' z := by simp [lin_eq, smul_sub]
theorem lin_self (z : ListChains J) : lin gen z = z := by simp only [lin_eq, gen, smul_single_one]; exact z.sum_single

def bd : ListChains J →+ ListChains J := lin (cob gen)
def cone (x : J) : ListChains J →+ ListChains J := lin fun s => gen (x :: s)
def psh (f : I → J) : ListChains I →+ ListChains J := lin fun s => gen (s.map f)

theorem bd_gen (s : List J) : bd (gen s) = cob gen s := lin_gen ..
theorem cone_gen (x) (s : List J) : cone x (gen s) = gen (x :: s) := lin_gen ..
theorem psh_gen (f : I → J) (s) : psh f (gen s) = gen (s.map f) := lin_gen ..
theorem bd_cone (x : J) (z) : bd (cone x z) = z - cone x (bd z) := by
  rw [← lin_self z]; simp only [map_lin, cone_gen, bd_gen, cob_cons, lin_sub, map_cob]
theorem bd_bd (z : ListChains J) : bd (bd z) = 0 := by rw [← lin_self z]; simp only [map_lin, bd_gen, map_cob]; simp [lin_eq]
theorem psh_cone (f : I → J) (x z) : psh f (cone x z) = cone (f x) (psh f z) := by rw [← lin_self z]; simp only [map_lin, cone_gen, psh_gen, List.map_cons]
theorem psh_bd (f : I → J) (z) : psh f (bd z) = bd (psh f z) := by rw [← lin_self z]; simp only [map_lin, bd_gen, psh_gen, map_cob, cob_map]
theorem psh_psh (f : I → J) (g : ι → I) (z) : psh f (psh g z) = psh (f ∘ g) z := by rw [← lin_self z]; simp only [map_lin, psh_gen, List.map_map]

theorem lin_supp {η : List I → ListChains J} {z r} (h : lin η z r ≠ 0) : ∃ s, z s ≠ 0 ∧ η s r ≠ 0 := by
  rw [lin_eq, Finset.sum_apply'] at h
  exact (Finset.exists_ne_zero_of_sum_ne_zero h).imp fun _ k => mul_ne_zero_iff.1 k.2

theorem gen_supp {s r : List J} (h : gen s r ≠ 0) : r = s := (single_apply_ne_zero.1 h).1

theorem face_ind {P : List J → Prop} (nil : P []) (h : ∀ s ≠ [], (∀ t ⊆ s, t.length + 1 = s.length → P t) → P s) (s) : P s :=
  if e : s = [] then e ▸ nil else h s e fun t _ _ => face_ind nil h t
termination_by s.length

section
variable (b : List J → J)

theorem exists_rec (a : List J → ListChains J) (ε : ℤ) (z : ListChains J) : ∃ F : List J → ListChains J, F [] = z ∧ ∀ s ≠ [], F s = a s + ε • cone (b s) (cob F s) := by
  let F (k : ℕ) : List J → ListChains J := k.rec (fun _ => z) fun _ F s => a s + ε • cone (b s) (cob F s)
  refine ⟨fun s => F s.length s, rfl, fun s ne => ?_⟩
  obtain ⟨x, s, rfl⟩ := List.exists_cons_of_ne_nil ne
  rw [cob_congr (c' := F s.length) fun t _ e => by rw [Nat.succ_injective e]]; rfl

theorem cone_supp {F : List J → ListChains J} {x s r} (h : cone x (cob F s) r ≠ 0) : ∃ r', r = x :: r' ∧ ∃ t ⊆ s, t.length + 1 = s.length ∧ F t r' ≠ 0 := by
  obtain ⟨r', a, e⟩ := lin_supp h
  refine ⟨r', gen_supp e, ?_⟩
  contrapose! a
  exact cob_mem (S := (applyAddHom (M := ℤ) r').ker) a

structure IsSd (D h : List J → ListChains J) : Prop where
  nil : D [] = gen [] ∧ h [] = 0
  D_eq : ∀ s ≠ [], D s = cone (b s) (cob D s)
  h_eq : ∀ s ≠ [], h s = cone (b s) (gen s - cob h s)

theorem exists_sd : ∃ D h, IsSd b D h := by
  obtain ⟨D, a, e⟩ := exists_rec b 0 1 (gen [])
  obtain ⟨h, a', e'⟩ := exists_rec b (fun s => cone (b s) (gen s)) (-1) 0
  exact ⟨D, h, ⟨a, a'⟩, by simpa using e, by simpa [sub_eq_add_neg] using e'⟩

namespace IsSd
variable {b} {D h : List J → ListChains J} (k : IsSd b D h)
include k

theorem bd_h (s) : bd (h s) = gen s - D s - cob h s := by
  induction s using face_ind with
  | nil => simp [k.nil]
  | h s ne ih =>
    rw [k.h_eq s ne, bd_cone, map_sub, map_cob, cob_congr ih, cob_sub, cob_sub, cob_cob, bd_gen, sub_zero, sub_sub_cancel, ← k.D_eq s ne]; abel

theorem bd_D (s) : bd (D s) = cob D s := by
  have := bd_bd (h s)
  simp only [k.bd_h, map_sub, map_cob, cob_sub, cob_cob, bd_gen] at this
  linear_combination (norm := abel) -this

theorem nat {f : J → J} (e : ∀ s ≠ [], b (s.map f) = f (b s)) (s : List J) : D (s.map f) = psh f (D s) ∧ h (s.map f) = psh f (h s) := by
  induction s using face_ind with
  | nil => simp [k.nil, psh_gen]
  | h s ne ih =>
    rw [k.D_eq s ne, k.h_eq s ne, k.D_eq _ (by simpa), k.h_eq _ (by simpa), psh_cone, psh_cone, e s ne, cob_map, cob_map,
      cob_congr fun t a l => (ih t a l).1, cob_congr fun t a l => (ih t a l).2]
    simp only [map_sub, map_cob, psh_gen, and_self]

theorem D_supp {s r} (m : D s r ≠ 0) : r.length = s.length ∧ ∀ v ∈ r, ∀ w ∈ r, ∃ t ⊆ s, ∃ t' ⊆ t, t' ≠ [] ∧ (v = b t ∧ w = b t' ∨ w = b t ∧ v = b t') := by
  induction s using face_ind generalizing r with
  | nil => rw [k.nil.1] at m; simp [gen_supp m]
  | h s ne ih =>
    rw [k.D_eq s ne] at m
    obtain ⟨r, rfl, t, le, l, m⟩ := cone_supp m
    obtain ⟨e, ih⟩ := ih t le l m
    have one : ∀ v ∈ b s :: r, ∃ t ⊆ s, t ≠ [] ∧ v = b t := List.forall_mem_cons.2 ⟨⟨s, by simp, ne, rfl⟩, fun v m =>
      let ⟨_, a, t', c, n, e⟩ := ih v m v m; ⟨t', fun _ m => le (a (c m)), n, e.elim And.right And.right⟩⟩
    refine ⟨by simp; omega, List.forall_mem_cons.2 ⟨fun w m => ?_, fun v m => List.forall_mem_cons.2 ⟨?_, fun w m' => ?_⟩⟩⟩
    · obtain ⟨t, a, n, e⟩ := one w m; exact ⟨s, by simp, t, a, n, .inl ⟨rfl, e⟩⟩
    · obtain ⟨t, a, n, e⟩ := one v (.tail _ m); exact ⟨s, by simp, t, a, n, .inr ⟨rfl, e⟩⟩
    · exact (ih v m w m').imp fun _ a => ⟨fun _ m => le (a.1 m), a.2⟩

theorem h_supp {s r} (m : h s r ≠ 0) : r.length = s.length + 1 ∧ ∀ v ∈ r, v ∈ s ∨ ∃ t ⊆ s, t ≠ [] ∧ v = b t := by
  induction s using face_ind generalizing r with
  | nil => simp [k.nil] at m
  | h s ne ih =>
    by_cases e : r = b s :: s
    · exact e ▸ ⟨rfl, List.forall_mem_cons.2 ⟨.inr ⟨s, by simp, ne, rfl⟩, fun _ => .inl⟩⟩
    rw [k.h_eq s ne, map_sub, cone_gen, Finsupp.sub_apply, not_imp_comm.1 gen_supp e, zero_sub, neg_ne_zero] at m
    obtain ⟨r, rfl, t, le, l, m⟩ := cone_supp m
    obtain ⟨e, ih⟩ := ih t le l m
    exact ⟨by simp; omega, List.forall_mem_cons.2 ⟨.inr ⟨s, by simp, ne, rfl⟩, fun v m => (ih v m).imp (le ·) (.imp fun _ a => ⟨fun _ m => le (a.1 m), a.2⟩)⟩⟩
end IsSd
end

structure IsFlow (t : ι → ℤ) (Δ : Set (ι → ℤ)) (e : ℕ) (n : ℕ → List (I × (ι → ℤ)) → ListChains (I × (ι → ℤ))) : Prop where
  nat : ∀ m (f : I → I) β (s : List _), n m (s.map (Prod.map f (· + β))) = psh (Prod.map f (· + β)) (n m s)
  car : ∀ m s r, n m s r ≠ 0 → r.length = s.length + e ∧ ∀ v ∈ r, v.1 ∈ s.map Prod.fst
  small : ∀ s, ∃ Ω : Set _, Ω.Finite ∧ ∀ᶠ m in atTop, ∀ r, n m s r ≠ 0 → ∀ v ∈ r, v.2 - m • t ∈ Ω ∧ ∀ w ∈ r, w.2 - v.2 ∈ Δ

theorem exists_flow [Inhabited I] [Finite ι] (t : ι → ℤ) : ∃ Δ D h, Δ.Finite ∧ IsFlow (I := I) t Δ 0 D ∧ IsFlow t Δ 1 h ∧ D 0 = gen ∧
    ∀ m s, bd (h m s) = D m s - D (m + 1) s - cob (h m) s := by
  have ex (s : List (I × (ι → ℤ))) (ne : s ≠ []) (i : ι) : ∃ c, ∃ v ∈ s, ∃ w ∈ s, c = (v.2 i + w.2 i) / 2 + t i ∧ ∀ u ∈ s, v.2 i ≤ u.2 i ∧ u.2 i ≤ w.2 i := by
    obtain ⟨v, a, l⟩ := Set.exists_min_image _ (·.2 i) s.finite_toSet (s.exists_mem_of_ne_nil ne)
    obtain ⟨w, a', l'⟩ := Set.exists_max_image _ (·.2 i) s.finite_toSet (s.exists_mem_of_ne_nil ne)
    exact ⟨_, v, a, w, a', rfl, fun u m => ⟨l u m, l' u m⟩⟩
  choose! c hc using ex
  obtain ⟨D, h, k⟩ := exists_sd fun s : List (I × (ι → ℤ)) => (s.headI.1, c s)
  obtain ⟨F, F0, F1⟩ : ∃ F : ℕ → List (I × (ι → ℤ)) → ListChains _, F 0 = gen ∧ ∀ m s, F (m + 1) s = lin D (F m s) :=
    ⟨fun m => m.rec gen fun _ F s => lin D (F s), rfl, fun _ _ => rfl⟩
  have nat (f : I → I) (β : ι → ℤ) := k.nat (f := Prod.map f (· + β)) fun s ne => Prod.ext (by cases s; exacts [absurd rfl ne, rfl]) (funext fun i => by
    obtain ⟨v, a, w, b, e, l⟩ := hc s ne i
    obtain ⟨_, a', _, b', e', l'⟩ := hc (s.map (Prod.map f (· + β))) (by simpa) i
    obtain ⟨v', a2, rfl⟩ := List.mem_map.1 a'
    obtain ⟨w', b2, rfl⟩ := List.mem_map.1 b'
    simp only [List.forall_mem_map, Prod.map_snd, Pi.add_apply] at e' l' ⊢
    have := l v' a2; have := l w' b2; have := l' v a; have := l' w b
    omega)
  have Fn (m) (f : I → I) (β) (s : List _) : F m (s.map (Prod.map f (· + β))) = psh (Prod.map f (· + β)) (F m s) := by
    induction m with
    | zero => rw [F0, psh_gen]
    | succ m ih => rw [F1, F1, ih, ← lin_self (F m s)]; simp only [map_lin, psh_gen, lin_gen, nat]
  have hd {s : List (I × (ι → ℤ))} (ne : s ≠ []) : s.headI ∈ s := by cases s; exacts [absurd rfl ne, .head _]
  have car (m s) : ∀ r, F m s r ≠ 0 → r.length = s.length + 0 ∧ ∀ v ∈ r, v.1 ∈ s.map Prod.fst := by
    induction m with intro r a
    | zero => rw [F0] at a; rw [gen_supp a]; exact ⟨rfl, fun _ => List.mem_map_of_mem⟩
    | succ m ih =>
      obtain ⟨r', a, b⟩ := lin_supp (F1 m s ▸ a)
      refine ⟨(k.D_supp b).1.trans (ih _ a).1, fun v m => ?_⟩
      obtain ⟨_, l, u, l', n, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := (k.D_supp b).2 v m v m <;> exact (ih _ a).2 u.headI (l (l' (hd n)))
  have small (s : List (I × (ι → ℤ))) (i : ι) : ∃ B : ℕ, ∀ (m : ℕ) r, F m s r ≠ 0 → ∀ v ∈ r, ∀ w ∈ r,
      -B ≤ v.2 i - m * t i ∧ v.2 i - m * t i ≤ B ∧ w.2 i - v.2 i ≤ max 1 (2 * B - m : ℤ) := by
    obtain ⟨B, hB⟩ := (s.finite_toSet.image fun v => (v.2 i).natAbs).bddAbove
    refine ⟨B, fun m => ?_⟩
    induction m with intro r a v hv w hw
    | zero =>
      obtain rfl := gen_supp (F0 ▸ a)
      have : (v.2 i).natAbs ≤ B := hB ⟨v, hv, rfl⟩
      have : (w.2 i).natAbs ≤ B := hB ⟨w, hw, rfl⟩
      omega
    | succ m ih =>
      obtain ⟨r', a, b⟩ := lin_supp (F1 m s ▸ a)
      obtain ⟨u, l, u', l', n, e⟩ := (k.D_supp b).2 v hv w hw
      obtain ⟨x, mx, y, my, _, bt⟩ := hc u (List.ne_nil_of_mem (l' (hd n))) i
      obtain ⟨x', mx', y', my', _, -⟩ := hc u' n i
      have := bt x' (l' mx'); have := bt y' (l' my'); have := ih _ a x (l mx) y (l my); have := ih _ a y (l my) y (l my)
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := e <;> simp only [Nat.cast_succ, add_one_mul] <;> omega
  choose B small using small
  have fin (B : ι → ℕ) : {x : ι → ℤ | ∀ i, (x i).natAbs ≤ B i + (t i).natAbs}.Finite :=
    (Set.Finite.pi' fun i => Set.finite_Icc (-(B i + (t i).natAbs : ℤ)) (B i + (t i).natAbs)).subset fun x m i => by have := m i; constructor <;> omega
  have late (s) : ∀ᶠ m in atTop, ∀ i, 2 * B s i ≤ m := eventually_all.2 fun _ => eventually_ge_atTop _
  refine ⟨_, F, fun m s => lin h (F m s), fin fun _ => 1, ⟨Fn, car, fun s => ⟨_, fin (B s), (late s).mono fun m l r a v hv => ?_⟩⟩,
    ⟨fun m f β s => ?_, fun m s r a => ?_, fun s => ⟨_, fin (B s), (late s).mono fun m l r a v hv => ?_⟩⟩, F0, fun m s => ?_⟩
  · refine ⟨fun i => ?_, fun w hw i => ?_⟩ <;> simp only [Pi.sub_apply, Pi.smul_apply, Int.nsmul_eq_mul]
    · have := small s i m r a v hv v hv; omega
    · have := small s i m r a v hv w hw; have := small s i m r a w hw v hv; have := l i; omega
  · rw [Fn, ← lin_self (F m s)]; simp only [map_lin, psh_gen, lin_gen, nat]
  · obtain ⟨r', a, b⟩ := lin_supp a
    refine ⟨by rw [(k.h_supp b).1, (car _ _ _ a).1], fun v m => ?_⟩
    obtain m | ⟨u, l, n, rfl⟩ := (k.h_supp b).2 v m
    exacts [(car _ _ _ a).2 v m, (car _ _ _ a).2 u.headI (l (hd n))]
  · obtain ⟨r', a, b⟩ := lin_supp a
    have near (i) : ∀ v ∈ r, ∃ x ∈ r', v.2 i = x.2 i ∨ v.2 i = x.2 i + t i := fun v hv => by
      obtain m | ⟨u, le, n, rfl⟩ := (k.h_supp b).2 v hv
      · exact ⟨v, m, .inl rfl⟩
      obtain ⟨x, mx, y, my, _, bt⟩ := hc u n i
      have := bt x mx; have := small s i m r' a x (le mx) y (le my); have := l i
      exact ⟨x, le mx, .inr (by dsimp only; omega)⟩
    refine ⟨fun i => ?_, fun w hw i => ?_⟩ <;> simp only [Pi.sub_apply, Pi.smul_apply, Int.nsmul_eq_mul] <;> obtain ⟨x, mx, _⟩ := near i v hv
    · have := small s i m r' a x mx x mx; omega
    · obtain ⟨y, my, _⟩ := near i w hw
      have := small s i m r' a x mx y my; have := small s i m r' a y my x mx; have := l i; omega
  · have : bd (F m s) = cob (F m) s := by
      induction m with
      | zero => rw [F0, bd_gen]
      | succ m ih => rw [funext (F1 m), ← map_cob, ← ih]; beta_reduce; rw [← lin_self (F m s)]; simp only [map_lin, bd_gen, lin_gen, k.bd_D, map_cob]
    beta_reduce
    rw [← map_cob, ← this, F1, ← lin_self (F m s)]
    simp only [map_lin, bd_gen, lin_gen, k.bd_h, map_cob, lin_sub]

end ArtinAllFields.EF.Op.BoundedChains
