import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.ChainSmoothing
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.WalshTests

noncomputable section
namespace GaussianFoundations.Points.Hardness
open Maass Maass.HardSubspace₂.Permutations Finset Lin.Sub Equiv
variable {L : Lin} [Tensor L] {α κ I P : Type} [Fintype α] [Finite κ] [Finite P] {F : ℕ → L.Sub α} {T : ℕ}

def reflect (A : Set α) (X : L.Sub α) : L.Sub α := X.comap (1 - (cut A + cut A))

theorem mem_reflect {A : Set α} {X : L.Sub α} {x} : x ∈ reflect A X ↔ x - (A.indicator x + A.indicator x) ∈ X := by simp [reflect, cut]

theorem reflection (A : Set α) : Reflection (reflect (L := L) A) := by
  have i : Function.Involutive fun x : α → L.M => x - (A.indicator x + A.indicator x) := fun x => funext fun a => by by_cases m : a ∈ A <;> simp [m]
  have e (X : L.Sub α) : reflect A (reflect A X) = X := Lin.Sub.ext fun x => by rw [mem_reflect, mem_reflect]; exact congr($(i x) ∈ X).to_iff
  have l (X : L.Sub α) : rk (reflect A X) ≤ rk X :=
    (rk_mono (b := X.map (1 - (cut A + cut A))) fun x m => ⟨_, mem_reflect.1 m, .trans (by simp [cut, -map_sub]) (i x)⟩).trans (rk_map_le ..)
  exact ⟨fun _ _ => Lin.Sub.comap_mono _, e, fun X => (l X).antisymm (by simpa only [e] using l (reflect A X))⟩

def squares (T : ℕ) (F : ℕ → L.Sub α) (g : Mat (κ × α) (κ × α)) : ℝ :=
  ∑ d ∈ range T, drop T d (fun t => ((F t).right κ).map g) fun t => (F t).right κ

theorem squares_comp (c : Chain T F) (f g : Mat (κ × α) (κ × α)) : squares T F (f.comp g) ≤ 2 * (squares T F f + squares T F g) := by
  let D (g : Mat (κ × α) (κ × α)) d := drop T d (fun t => ((F t).right κ).map g) fun t => (F t).right κ
  have a d e (l : d + d ≤ e) : D (f.comp g) e ≤ D f d + D g d := by
    let u t := exc (((F (t + d)).right κ).map g) ((F t).right κ)
    have : ∑ t ∈ range T, u (t + d) ≤ D g d := by
      have a := (sum_range_add u d T).symm.trans (add_comm d T ▸ sum_range_add u T d)
      rw [sum_eq_zero (f := fun t => u (T + t)) fun t _ => by simp [u, c.bot (show T ≤ T + t + d by omega)], add_zero] at a
      simpa only [add_comm d] using! (le_add_of_nonneg_left (sum_nonneg fun _ _ => exc_nonneg ..)).trans a.le
    grw [← this]; simp only [D, drop, ← sum_add_distrib, ← Lin.Sub.map_map]; refine sum_le_sum fun t _ => ?_
    grw [excess_triangle₄ _ (((F (t + d)).right κ).map f), excess_map_le₃, c.anti (show t + d + d ≤ t + e by omega), add_comm]
  have b n : ∑ d ∈ range (2 * n), D (f.comp g) d ≤ 2 * (∑ d ∈ range n, D f d + ∑ d ∈ range n, D g d) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [Nat.mul_succ, sum_range_succ]; linarith [a n (2 * n) (by omega), a n (2 * n + 1) (by omega)]
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => sum_nonneg fun _ _ => exc_nonneg ..).trans (b T)

def shuffle (σ : α → Perm P) : Mat ((P → Bool) × α) ((P → Bool) × α) := .pull fun p => (p.1 ∘ σ p.2, p.2)

omit [Tensor L] in
theorem mem_shuffle {σ : α → Perm P} {X : L.Sub _} {x} : x ∈ X.map (shuffle σ) ↔ (fun p => x (p.1 ∘ (σ p.2).symm, p.2)) ∈ X :=
  ⟨by rintro ⟨x, m, rfl⟩; simpa [shuffle, Function.comp_def] using m, fun m => ⟨_, m, by simp [shuffle, Function.comp_def]⟩⟩

theorem squares_conj (c : Chain T F) (σ : α → Perm P) (s : Perm P) :
    squares T F (shuffle (σ * (fun _ => s) * σ⁻¹)) ≤ 4 * squares T F (shuffle σ) + 2 * squares T F (shuffle σ⁻¹) := by
  have e (σ τ : α → Perm P) : squares T F (shuffle (σ * τ)) = squares T F ((shuffle σ).comp (shuffle τ)) := by
    simp only [squares, ← Lin.Sub.map_map]; congr! 3; ext; simp only [mem_shuffle]; rfl
  have z : squares T F (shuffle fun _ => s) = 0 := sum_eq_zero fun d _ => sum_eq_zero fun t _ => excess_eq_zero₂.2 <| by
    rintro _ ⟨x, m, rfl⟩; simpa [shuffle] using fun _ => c.anti (t.le_add_right d) (mem_right.1 m _)
  grw [e, squares_comp c, e, squares_comp c]; linarith

variable [Fintype I] [DecidableEq I] (π : α → I → I) (S : Finset I)

def smoothed (T : ℕ) (F : ℕ → L.Sub α) : ℕ → L.Sub α := smooth (fun p : I × I => reflect {a | π a p.1 = p.2}) T (pairs S) F

theorem smoothed_mem {C : Class L} (h : ∀ t, C (F t)) (t) : C (smoothed π S T F t) :=
  smooth_rel (fun X (_ : Prop) => C X) (g' := fun _ => id) (F' := ⊤) C.top C.bot C.sup C.inf (fun _ _ _ => C.comap) h _ t

theorem squares_smoothed (σ : α → Perm P) : squares T (smoothed π S T F) (shuffle σ) ≤ squares T F (shuffle σ) := by
  have := Fintype.ofFinite (P → Bool)
  have e (σ : α → Perm P) t : ((smoothed π S T F t).right _).map (shuffle σ) = smoothed (π ·.2) S T (fun t => ((F t).right _).map (shuffle σ)) t := by
    refine map_smooth (fun X : L.Sub α => (X.right _).map (shuffle σ)) ?_ (by simp) (fun _ _ => by rw [right_sup, Lin.Sub.map_sup]) (fun _ _ => ?_) (fun _ _ => ?_) _ t
    all_goals ext; simp only [mem_shuffle, Lin.Sub.mem_inf, mem_reflect, mem_right, forall_and]
    exacts [by simp, .rfl]
  have one (X : L.Sub _) : X.map (shuffle (1 : α → Perm P)) = X := Lin.Sub.ext fun _ => mem_shuffle
  have k := e 1
  simp only [one] at k; simp only [squares, e]; simp only [k]
  exact sum_le_sum fun d _ => drop_smooth (fun _ => reflection _) _

theorem total_smoothed_le_two_mul_of_cutBy (c : Chain T F) {B : ℕ → L.Sub α} (h : ∀ t, ∀ i ∈ S, ∀ j, CutBy {a | π a i = j} (B t)) :
    total T F (smoothed π S T F) ≤ 2 * total T F B :=
  total_smooth_le_two_mul_of_fixed (fun _ => reflection _) _ c fun (i, j) m t => .symm <| eq_of_le_of_rk_le (fun x k =>
    have := h t i (by simpa [pairs] using m) j x k; mem_reflect.2 (sub_mem k (add_mem this this))) ((reflection _).rk_eq _).le

def LowersOne (F : ℕ → L.Sub α) (A : Set α) : Prop := ∀ t, ∀ x ∈ F (t + 1), A.indicator x ∈ F t

theorem smoothed_lowers (two : Halves L) (c : Chain T F) (i) (m : i ∈ S) (j) : LowersOne (smoothed π S T F) {a | π a i = j} := fun t x k => by
  have l := smooth_steps (T := T) (g := fun p : I × I => reflect (L := L) {a | π a p.1 = p.2}) (fun _ => reflection _) (pairs S) (j := (i, j)) (by simpa [pairs])
    (fun p X => Lin.Sub.ext fun x => by
      simp only [mem_reflect]; congr! 1; ext a; by_cases u : π a i = j <;> by_cases v : π a p.1 = p.2 <;> simp [u, v]) F t
  have := sub_mem ((c.smooth (fun _ => reflection _) _).anti t.le_succ k) (l (mem_reflect.1 (((reflection {a | π a i = j}).invol _).ge k)))
  rw [sub_sub_cancel] at this; exact two.mem this

def exchange (π : Perm I) : Perm (I ⊕ I) := Function.Involutive.toPerm
  (Sum.elim (fun i => if i ∈ S then .inr (π i) else .inl i) fun j => if π.symm j ∈ S then .inl (π.symm j) else .inr j)
  (by rintro (i | j) <;> dsimp <;> split_ifs <;> simp [*])

omit [Fintype I]

theorem exchange_inl {π i} : exchange S π (.inl i) = if i ∈ S then .inr (π i) else .inl i := rfl
theorem exchange_inr {π : Perm I} {j} : exchange S π (.inr j) = if π.symm j ∈ S then .inl (π.symm j) else .inr j := rfl

theorem exchange_eq (π : Perm I) : exchange S π = .sumCongr 1 π * exchange S 1 * (.sumCongr 1 π)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]; ext (i | i) <;> by_cases m : i ∈ S <;> simp [exchange_inl, exchange_inr, Perm.one_def, m]

omit [Tensor L] in
theorem exchange_lowers {π : α → Perm I} (c : Antitone F) (h : ∀ i ∈ S, ∀ j, LowersOne F {a | π a i = j}) (x z) : LowersOne F {a | exchange S (π a) x = z} := by
  have const (p : Prop) : LowersOne F {_a | p} := fun t x m => by by_cases h : p <;> simp [h, c t.le_succ m]
  have l i z : LowersOne F {a | exchange S (π a) (.inl i) = z} := by
    simp only [exchange_inl]; split_ifs with m; swap; exact const _
    obtain j | j := z; exacts [by simpa using const False, by simpa using h i m j]
  obtain i | j := x; · exact l i z
  obtain i | k := z; · convert l i (.inr j) using 3; rw [← eq_symm_apply]; exact eq_comm
  obtain rfl | n := eq_or_ne j k
  swap; · convert const False; rw [exchange_inr]; split_ifs <;> simp [n]
  intro t x k; convert sub_mem (c t.le_succ k) (sum_mem fun i m => h i m j t x k); ext a
  by_cases n : (π a).symm j ∈ S <;> simp only [exchange_inr] <;> simp [Set.indicator_apply, ← eq_symm_apply, n]

end GaussianFoundations.Points.Hardness
