import Gln.GaussianModel.Arakelov.Currents.CycleModels.MultiplierBounds

noncomputable section
namespace Arakelov.Current
open Filter Finset Polynomial
open GaussianVarieties (Qbar)
variable {f g : ℤ → ℝ} {x y : ℝ} {n : ℕ} {o : ℤ}

def Value (f : ℤ → ℝ) (x : ℝ) : Prop := ∃ p : ℝ[X], p.eval 0 = x ∧ ∀ᶠ k in atTop, f k = p.eval (k : ℝ)

theorem Value.unique (h : Value f x) (k : Value g y) (e : f =ᶠ[atTop] g := by rfl) : x = y := by
  obtain ⟨⟨p, rfl, h⟩, q, rfl, k⟩ := h, k
  obtain ⟨a, l⟩ := eventually_atTop.1 (((EventuallyEq.symm h).trans e).trans k)
  rw [eq_of_infinite_eval_eq p q (((Set.Ici_infinite a).image Int.cast_injective.injOn).mono (Set.image_subset_iff.2 l))]

theorem Value.congr (h : Value f x) (e : f =ᶠ[atTop] g) : Value g x := h.imp fun _ => .imp_right e.symm.trans

theorem Value.sum {κ : Type*} {f : κ → _} {x : κ → ℝ} (h : ∀ j, Value (f j) (x j)) (s) (c : κ → ℝ) : Value (fun k => ∑ j ∈ s, c j * f j k) (∑ j ∈ s, c j * x j) := by
  choose p z e using h
  exact ⟨∑ j ∈ s, c j • p j, by simp [eval_finsetSum, z], ((eventually_all_finset s).2 fun j _ => e j).mono fun _ e => by simp +contextual [eval_finsetSum, e]⟩

def IsEventuallyPolynomial (n : ℕ) (o : ℤ) (f : ℤ → ℝ) : Prop := ∀ k ≥ o, ∑ V : Finset (Fin (n + 1)), (-1) ^ #V * f (k + #V) = 0

theorem isEventuallyPolynomial_eval {p : ℝ[X]} (l : p.natDegree ≤ n) : IsEventuallyPolynomial n o (p.eval ·) := fun k _ => by
  have := congrFun (fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le l)) k
  rw [← mul_zero ((-1) ^ (n + 1)), ← show _ = (0 : ℝ) from this, fwdDiff_iter_eq_sum_shift, ← powerset_univ, sum_powerset_apply_card fun j => (-1) ^ j * p.eval ((k + j : ℤ) : ℝ),
    card_fin, mul_sum]
  refine sum_congr rfl fun j m => ?_
  rw [← pow_mul_pow_sub (-1 : ℝ) (Nat.le_of_lt_succ (mem_range.1 m))]
  obtain e | e := neg_one_pow_eq_or ℝ (n + 1 - j) <;> simp [e] <;> ring

variable (n o) in
theorem exists_lagrange : ∃ b : Fin (n + 1) → ℝ[X], (∀ j, (b j).natDegree ≤ n) ∧ ∀ f, IsEventuallyPolynomial n o f → ∀ k ≥ o, f k = ∑ j : Fin _, f (o + j) * (b j).eval (k : ℝ) := by
  have inj : Set.InjOn (fun j : Fin (n + 1) => ((o + j : ℤ) : ℝ)) (univ : Finset (Fin (n + 1))) := fun _ _ _ _ => by simp [Fin.ext_iff]
  have deg j := (Lagrange.natDegree_basis inj (mem_univ j)).trans_le (c := n) (by simp)
  refine ⟨_, deg, fun f h k l => ?_⟩
  induction k using Int.strongRec (m := o) with
  | lt => omega
  | ge k _ ih =>
    by_cases low : k ≤ o + n
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1), o + j = k := ⟨⟨(k - o).toNat, by omega⟩, by dsimp; omega⟩
      rw [Fintype.sum_eq_single j fun i n => mul_eq_zero_of_right _ (Lagrange.eval_basis_of_ne (v := fun j : Fin _ => ((o + j : ℤ) : ℝ)) n (mem_univ _)),
        Lagrange.eval_basis_self inj (mem_univ j), mul_one]
    have zero := (h (k - (n + 1)) (by omega)).trans (sum_eq_zero (s := univ) fun j _ => mul_eq_zero_of_right (f (o + j.1)) (isEventuallyPolynomial_eval (deg j) (k - (n + 1)) le_rfl)).symm
    simp only [mul_sum, mul_left_comm (f _)] at zero
    rw [sum_comm, ← sub_eq_zero, ← sum_sub_distrib, Fintype.sum_eq_single univ fun V n => by
      have := (card_lt_iff_ne_univ V).2 n
      rw [Fintype.card_fin] at this; rw [← mul_sum, ← ih _ (by omega) (by omega), sub_self], ← mul_sum] at zero
    simpa [sub_eq_zero] using zero

variable {R : Type} [Ring R] [Algebra Qbar R] {r : ℕ} {K : GaussianVarieties.Heart.Bundle R r}

theorem nonempty_rows {R : Type} [GaussianFoundations.Laurent.OpField R] [Algebra Qbar R] {K : GaussianVarieties.Heart.Bundle R r} (h : Theta.IsLinear K) : Nonempty (K.cx.V 1) := not_isEmpty_iff.1 fun _ => by
  obtain ⟨κ, n, C, -, H⟩ := exists_bounds h 0
  let 𝒜 : Graded ℤ R := ⟨⊤, trivial, fun _ _ => trivial⟩
  let x : 𝒜.Axes r := ⟨⊤, 1, trivial, 1, fun _ => trivial, fun _ => .one_left⟩
  let T : 𝒜.Mod R := .ofFamily (Module.toModuleEnd R R) ⊤ (by simp)
  have := (H (x := x) ⟨_, fun _ => trivial, _, id, fun _ => map_one _, GaussianVarieties.Marked.commute_halves⟩ (.ofBig R) T 0 0 le_rfl fun k _ => ⟨(QuaternionForms.Gauge.eq_zero _ fun m z => by
    simpa only [Graded.Axes.axis_val, show x.form 0 = 1 from rfl, mul_one, T.act_one] using T.koszul_kills x.axis (e := 0) (g := 1) (a := 0 + k • x.unit) (by simp)
      (fun _ => (add_zero _).symm) z 0 trivial).trans_le bot_le, by simp [T, Graded.Mod.length]⟩).lower
  rw [Subsingleton.elim (covered ..) ⊥] at this
  exact h.rank.not_ge (by simpa [mix, T, Graded.Mod.len, Graded.Mod.length] using this)

def Undoes (K : GaussianVarieties.Heart.Bundle R r) (a : ℤ) (c : Fin (r + 1) → ℝ) : Prop := ∀ p : ℝ[X], p.natDegree ≤ r → ∑ j, c j * mix K 1 (fun k : ℤ => p.eval (k : ℝ)) (a + j) = p.eval 0

theorem exists_undoes (h : Theta.IsLinear K) (a) : ∃ c, Undoes K a c := by
  let M : Module.End ℝ ℝ[X] := ∑ q ∈ range (r + 2), ((-1) ^ q * Fintype.card (K.cx.V (q + 2)) : ℝ) • taylor (K.tw (q + 2) : ℝ)
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 <| mem_span_of_iInf_ker_le_ker (K := leval 0 ∘ₗ (degreeLE ℝ r).subtype)
    (L := fun j : Fin (r + 1) => leval (a + j : ℝ) ∘ₗ M ∘ₗ (degreeLE ℝ r).subtype) fun ⟨p, l⟩ z => by
      have zero : M p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f := fun j : Fin (r + 1) => (a + j : ℝ)) _ (fun _ _ => by simp [Fin.ext_iff]) (by simpa using z) <| by
        rw [Fintype.card_fin, Nat.lt_succ_iff, LinearMap.sum_apply]
        exact natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_smul_le ..).trans ((natDegree_taylor ..).trans_le (natDegree_le_of_degree_le (mem_degreeLE.1 l)))
      simp [show p = 0 by simpa [M, ← sum_mul, h.rank.ne'] using congr(($zero).coeff p.natDegree)]
  exact ⟨c, fun p l => by simpa [M, mix, taylor_eval, eval_finsetSum] using congr($e ⟨p, mem_degreeLE.2 (degree_le_of_natDegree_le l)⟩)⟩

theorem Undoes.sum {a c} (h : Undoes K a c) (lin : Theta.IsLinear K) {κ : Type} [Fintype κ] {b : κ → ℝ[X]} {y : κ → ℝ} (deg : ∀ j, (b j).natDegree ≤ r)
    (e : ∀ k ≥ a - (r + 3), f k = ∑ j, y j * (b j).eval (k : ℝ)) : ∑ j, c j * mix K 1 f (a + j) = ∑ j, y j * (b j).eval 0 := by
  simp only [← h _ (deg _), mix, fun (j : Fin (r + 1)) q => e (a + j + K.tw (q + 2) • 1) (by rw [lin.tw, smul_eq_mul]; omega), mul_sum, mul_left_comm _ (y _)]
  rw [sum_comm_cycle]

theorem Undoes.value {a c} (h : Undoes K a c) (lin : Theta.IsLinear K) (k : IsEventuallyPolynomial r (a - (r + 3)) f) : Value f (∑ j, c j * mix K 1 f (a + j)) :=
  let ⟨b, deg, e⟩ := exists_lagrange r (a - (r + 3))
  h.sum lin deg (e f k) ▸ (Value.sum (fun j => ⟨b j, rfl, .of_forall fun _ => rfl⟩) ..).congr (.symm (eventually_atTop.2 ⟨_, e f k⟩))

theorem Undoes.value₂ {s} {L : GaussianVarieties.Heart.Bundle R s} {a c a' c'} (h : Undoes K a c) (h' : Undoes L a' c') (lin : Theta.IsLinear K) (lin' : Theta.IsLinear L) {f : ℤ → ℤ → ℝ}
    (p : ∀ l ≥ a' - (s + 3), IsEventuallyPolynomial r (a - (r + 3)) (f · l)) (q : ∀ k ≥ a - (r + 3), IsEventuallyPolynomial s (a' - (s + 3)) (f k)) :
    Value (fun k => f k k) (∑ i, c' i * mix L 1 (fun l => ∑ j, c j * mix K 1 (f · l) (a + j)) (a' + i)) := by
  obtain ⟨⟨b, deg, e⟩, b', deg', e'⟩ := exists_lagrange r (a - (r + 3)), exists_lagrange s (a' - (s + 3))
  rw [h'.sum lin' deg' (y := fun i : Fin (s + 1) => ∑ j : Fin _, f (a - (r + 3) + j) (a' - (s + 3) + i) * (b j).eval 0) fun l m => by
    simp only [h.sum lin deg (e _ (p l m)), fun j : Fin (r + 1) => e' _ (q (a - (r + 3) + j) (by omega)) l m, sum_mul, mul_right_comm _ (eval (l : ℝ) _)]; exact sum_comm]
  refine ⟨∑ i : Fin _, (∑ j : Fin _, f (a - (r + 3) + j) (a' - (s + 3) + i) • b j) * b' i, by simp [eval_finsetSum], ?_⟩
  filter_upwards [eventually_ge_atTop (a - (r + 3)), eventually_ge_atTop (a' - (s + 3))] with k l m
  simp only [e _ (p k m) k l, fun j : Fin (r + 1) => e' _ (q (a - (r + 3) + j) (by omega)) k m, sum_mul, eval_finsetSum, eval_mul, eval_smul, smul_eq_mul]
  rw [sum_comm]; congr! 2; ring

end Arakelov.Current
