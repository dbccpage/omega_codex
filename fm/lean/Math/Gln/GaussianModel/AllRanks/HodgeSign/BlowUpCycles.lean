import Gln.GaussianModel.AllRanks.HodgeSign.ClassRing

namespace Grand.Sign.Nullity.HasGenericMembers
open Finset Filter
variable {U J : Type} [AddCommGroup U] [Fintype J] {N : Nullity U} (rich : N.HasGenericMembers) {H : Val U → ℝ} {k : ℕ}
include rich

theorem exists_cycles {D : J → Val U → ℝ} {L : J → Fin k → Val U → ℝ} {T : Set N.Ring} (fin : T.Finite) (d : ∀ j, IsEffective (D j))
    (p : ∀ j i, IsPolytope (L j i)) (d' : ∀ j, IsPolytope (H - D j)) (p' : ∀ j i, IsPolytope (H - L j i)) (mem : ∀ j, ∏ i, N.cl (L j i) ∈ T)
    (dim : ∀ j, ∀ m ∈ T, (∏ i, N.cl (L j i)) * m ∈ N.nullOn {G | D j G ≠ 0}) :
    ∃ A : J → Val U → ℝ, (∀ j, IsToric (A j)) ∧ (∀ j, IsPolytope (H - A j)) ∧ (∀ᶠ G in N.places, ∀ j, 0 ≤ A j G) ∧
      (∀ j, (N.cl (D j) - N.cl (A j)) * ∏ i, (N.cl (L j i) - N.cl (A j)) = 0) ∧ (∀ j, ∀ m ∈ T, m ∈ N.nullOn {G | A j G ≠ 0}) ∧
      Pairwise fun a b => ∀ᶠ G in N.places, A a G ≠ 0 → A b G = 0 := by
  have := fin.to_subtype
  obtain ⟨l, _, pos, null⟩ := rich.members' fun j : J × Fin k => p j.1 j.2
  have one (j : J × T) := null (j.1, ·) (Prod.mk_right_injective _) (.ne (d j.1).toric .fun_zero) (dim j.1 _ j.2.2)
  have two (j : {j : J × J // j.1 ≠ j.2}) := null (Sum.elim (j.1.1, ·) (j.1.2, ·)) (by simp [Function.Injective, j.2, j.2.symm]) (x := 1)
    (.ne (d j.1.1).toric .fun_zero) (by simpa using dim j.1.1 _ (mem j.1.2))
  obtain ⟨u, pos, one, two⟩ := (pos.and ((eventually_all.2 one).and (eventually_all.2 two))).exists
  let F (j) : Fin (k + 1) → Val U → ℝ := Fin.cons (D j) fun i G => L j i G - G (u (j, i))
  have t (j) : ∀ i, IsToric (F j i) := Fin.cases (d j).toric fun i => ((p j i).sub_unit _).toric
  replace pos := pos.mono fun G h j => least_pos (D := F j) (G := G) (Fin.cases ((d j).nonneg G) fun i => h (j, i))
  have rest (j) (i : Fin k) : IsPolytope (H - F j i.succ) := by
    convert (p' j i).add (isPolytope_unit (u (j, i))) using 1
    exact (sub_add ..).symm
  refine ⟨fun j => least (F j), fun j => isToric_least (t j), fun j => isPolytope_sub_least (Fin.cases (d' j) (rest j)),
    pos.mono fun G h j => (h j).1, fun j => ?_, fun j m n => nullOn_subset (one (j, ⟨m, n⟩)) ?_, fun a b n => ?_⟩
  · simpa only [Fin.prod_univ_succ, F, Fin.cons_zero, Fin.cons_succ, cl_sub_unit (p j _).toric] using prod_sub_least (N := N) (t j)
  · exact pos.mono fun G h n => ⟨((h j).2 n 0).ne', fun i => (h j).2 n i.succ⟩
  · exact ((one_mem_nullOn.1 (two ⟨(a, b), n⟩)).and pos).mono fun G h x => by_contra fun y =>
      h.1 ⟨((h.2 a).2 x 0).ne', Sum.forall.2 ⟨fun i => (h.2 a).2 x i.succ, fun i => (h.2 b).2 y i.succ⟩⟩

theorem exists_fibres {A : J → Val U → ℝ} (p : IsPolytope H) (t : ∀ j, IsToric (A j)) (p' : ∀ j, IsPolytope (H - A j))
    (nonneg : ∀ᶠ G in N.places, ∀ j, 0 ≤ A j G) (z : U) : ∃ F : J → Val U → ℝ, (∀ j, IsToric (F j)) ∧ (∀ᶠ G in N.places, ∀ j, F j G ≠ 0 → A j G ≠ 0) ∧
      (∀ j, N.cl (F j) * N.cl (poles z) = 0) ∧ (∀ j, (N.cl (A j) - N.cl (F j)) * (N.cl (poles z) - N.cl (F j)) = 0) ∧
      ∀ s : Finset J, N.cl H + ∑ j ∈ s, (N.cl (poles z) - N.cl (F j)) ∈ N.cone := by
  obtain ⟨l, _, pos, null⟩ := rich.members' fun _ : J => isPolytope_poles z
  have one (j : J) := null (fun _ : Unit => j) (Function.injective_of_subsingleton _) (x := N.cl (poles z)) .univ (by simp [← sq, cl_poles_sq])
  have two (j : {j : J × J // j.1 ≠ j.2}) := null (fun s => bif s then j.1.1 else j.1.2) (by simp [Function.Injective, j.2, j.2.symm]) (x := 1) .univ
    (by simp [cl_poles_sq])
  obtain ⟨u, pos, one, two⟩ := (pos.and ((eventually_all.2 one).and (eventually_all.2 two))).exists
  let Φ (j) (G : Val U) := poles z G - G (u j)
  have q (j) : IsPolytope (Φ j) := (isPolytope_poles z).sub_unit _
  have f (j) := (t j).inf (q j).toric
  have e (j) : N.cl (poles z) - N.cl (A j ⊓ Φ j) = N.cl (Φ j - A j ⊓ Φ j) := by rw [cl_sub (q j).toric (f j), cl_sub_unit (isToric_poles z)]
  refine ⟨_, f, pos.mono fun G h j n e => n (by simpa [e, Φ] using h j), fun j => ?_, fun j => ?_, fun s => ?_⟩
  · exact cl_mul (nullOn_subset (one j) ((pos.and nonneg).mono fun G h n => ⟨trivial, fun _ => (lt_min_iff.1 ((le_min (h.2 j) (h.1 j)).lt_of_ne' n)).2⟩))
  · rw [e, ← cl_sub (t j) (f j)]
    exact cl_mul_cl ((t j).sub (f j)) (.of_forall fun G => by simp only [Pi.sub_apply, Pi.inf_apply]; grind)
  obtain ⟨P, a, b⟩ : ∃ P, IsPolytope P ∧ ∀ᶠ G in N.places, P G = H G + ∑ j ∈ s, (Φ j G - min (A j G) (Φ j G)) := by
    induction s using cons_induction with
    | empty => exact ⟨H, p, by simp⟩
    | cons j s n ih =>
      obtain ⟨P, a, b⟩ := ih
      refine ⟨_, a.max ((p' j).add (q j)), ?_⟩
      filter_upwards [b, nonneg, eventually_all.2 fun j => one_mem_nullOn.1 (two j)] with G b h apart
      have zero {i} (l : Φ i G ≤ 0) : Φ i G - min (A i G) (Φ i G) = 0 := by simp [l.trans (h i)]
      have x : 0 ≤ ∑ j ∈ s, (Φ j G - min (A j G) (Φ j G)) := sum_nonneg (by simp)
      have y (l : 0 < Φ j G) : ∑ j ∈ s, (Φ j G - min (A j G) (Φ j G)) = 0 :=
        sum_eq_zero fun i m => zero (not_lt.1 fun l' => apart ⟨(i, j), ne_of_mem_of_not_mem m n⟩ ⟨trivial, Bool.forall_bool.2 ⟨l, l'⟩⟩)
      have := h j
      simp only [sum_cons, Pi.add_apply, Pi.sub_apply, b]
      clear * - x y this
      grind
  have m (j) := (q j).toric.sub (f j)
  simp only [e]
  rw [← cl_sum m, ← cl_add p.toric (.sum fun j _ => m j), ← cl_congr a.toric (p.toric.add (.sum fun j _ => m j)) (by simpa using b)]
  exact cl_mem_cone a

theorem exists_exceptional {D : J → Val U → ℝ} {L : J → Fin k → Val U → ℝ} {T : Set N.Ring} (fin : T.Finite) (h : IsPolytope H)
    (d : ∀ j, IsEffective (D j)) (p : ∀ j i, IsPolytope (L j i)) (d' : ∀ j, IsPolytope (H - D j)) (p' : ∀ j i, IsPolytope (H - L j i))
    (mem : ∀ j, ∏ i, N.cl (L j i) ∈ T) (dim : ∀ j, ∀ m ∈ T, (∏ i, N.cl (L j i)) * m ∈ N.nullOn {G | D j G ≠ 0}) (z : Bool → U) :
    ∃ e : Bool × J → N.Ring, (Pairwise fun a b => e a * e b = 0) ∧ (∀ b, e b * N.cl (poles (z b.1)) = 0) ∧ (∀ b, ∀ m ∈ T, e b * m = 0) ∧
      (∀ b, e b * ((N.cl (D b.2) - e b) * ∏ i, (N.cl (L b.2 i) - e b)) = N.cl (poles (z b.1)) * (N.cl (D b.2) * ∏ i, N.cl (L b.2 i))) ∧
      ∀ s (t : Finset J), N.cl H + ∑ j ∈ t, (N.cl (poles (z s)) - e (s, j)) ∈ N.cone := by
  obtain ⟨A, t, a, pos, rel, null, orth⟩ := rich.exists_cycles (J := Bool × J) fin (d ·.2) (p ·.2) (d' ·.2) (p' ·.2) (mem ·.2) (dim ·.2)
  choose F f sub apart quad room using fun s => rich.exists_fibres h (fun j => t (s, j)) (fun _ => a _) (pos.mono fun _ h _ => h _) (z s)
  refine ⟨fun b => N.cl (F b.1 b.2), fun a b n => cl_mul_cl (f _ _) ?_, fun _ => apart _ _,
    fun b m n => cl_mul (nullOn_subset (null b m n) ((sub b.1).mono fun _ h => h b.2)), fun ⟨s, j⟩ => ?_, room⟩
  · filter_upwards [orth n, sub a.1, sub b.1] with G o x y n using by_contra fun m => y _ m (o (x _ n))
  · have shift (a b : N.Ring) : a - b ∣ (N.cl (D j) - a) * ∏ i, (N.cl (L j i) - a) - (N.cl (D j) - b) * ∏ i, (N.cl (L j i) - b) :=
      dvd_mul_sub_mul ⟨-1, by ring⟩ (dvd_prod_sub fun _ => ⟨-1, by ring⟩)
    obtain ⟨u, x⟩ := shift (N.cl (A (s, j))) (N.cl (F s j))
    obtain ⟨v, y⟩ := shift (N.cl (F s j)) 0
    simp only [sub_zero] at y
    linear_combination (N.cl (poles (z s)) - N.cl (F s j)) * (x - rel (s, j)) + u * quad s j + N.cl (poles (z s)) * y + v * apart s j

end Grand.Sign.Nullity.HasGenericMembers
