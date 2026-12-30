import Gln.GaussianModel.FiniteCovers.Companions.DigitInduction.SwapProducts
import Gln.GaussianModel.FiniteCovers.Rigidity.Marks
import Gln.GaussianModel.Foundations.Motives.Readings.Fano

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Rigid Function MeasureTheory

variable {ℓ d n : ℕ} [Fact ℓ.Prime]

@[simps] def listed {m : ℕ} (f : Fin m → SlidingFunctions.Digit) (i : ∀ a b, f a = f b → a = b) : Register SlidingFunctions.Digit (Fin ℓ) (Fin m → Fin ℓ) :=
  ⟨Finset.univ.image f, fun x j => x (f j), by simp [funext_iff, Set.EqOn], Injective.surjective_comp_right i⟩

def grid (d n : ℕ) (x : State ℓ) : Fin d → ℤ := place ((box ℓ d n).read x)

theorem vec_eq_grid (x : State ℓ) (l) : vec d n x l = grid d n x l / ℓ ^ n := by
  rw [vec, part, num_eq_read (show -(n : ℤ) + (2 * n : ℕ) = n by omega), zpow_neg, zpow_natCast, grid, place, Int.cast_natCast]; rfl

theorem grid_succ (x : State ℓ) (l) :
    grid d (n + 1) x l = ((reg ℓ 0 l (-(n + 1 : ℕ)) (2 * n + 1)).read x).val + (ℓ ^ (2 * n + 1) : ℕ) * (x (digit 0 l n) : ℕ) := by
  have := vec_eq_grid (n := n + 1) x l; have p := base_pos (ℓ := ℓ)
  rw [vec, part, ← num_add (b := n) (by omega) (by omega), num_eq_read (m := 2 * n + 1) (by omega), num,
    show Finset.Ico (n : ℤ) (n + 1 : ℕ) = {(n : ℤ)} by ext; simp; omega, eq_div_iff (by positivity), zpow_neg, zpow_natCast] at this
  apply Int.cast_injective (α := ℝ); rw [← this, Finset.sum_singleton, zpow_natCast]
  generalize ZMod.val _ = a; push_cast; field_simp; ring

def Moves (n : ℕ) (g : Gate SlidingFunctions.Digit (Fin ℓ)) (s : Fin d → ℤ) : Prop :=
  ∀ x, (∀ m μ, phase m μ (pull g x) = phase m μ x) ∧ ∃ j : ℤ, |j| ≤ ℓ ∧ grid d n (pull g x) = grid d n x + j • s

variable {I : Finset ℕ} {s : ℕ → Fin d → ℤ} {τ : Fin d → ℤ} {w M V : ℕ}

def IsShortGateProduct (n : ℕ) (G : Gate SlidingFunctions.Digit (Fin ℓ)) (I : Finset ℕ) (s : ℕ → Fin d → ℤ) (K : ℝ) : Prop :=
  ∀ (len : GroupSeminorm (Gate SlidingFunctions.Digit (Fin ℓ))) (ε), (∀ g, Moves n g (0 : Fin d → ℤ) → len g ≤ ε) →
    (∀ i ∈ I, ∀ g, Moves n g (s i) → len g ≤ ε) → len G ≤ K * ε

variable (l : Fin d) (b : ∀ i ∈ I, ∀ l, |s i l| ≤ w) (eτ : τ = M • ∑ i ∈ I, s i) (short : I.card * w ≤ V)
  (near : ∀ k, |τ k - if k = l then ((ℓ ^ (2 * n + 1) : ℕ) : ℤ) else 0| ≤ V)
include b eτ short near

theorem exists_gate_exchange_top_digit : ∃ G, Moves (n + 1) G τ ∧ IsShortGateProduct (n + 1) G I s (Nat.card (Sym2 (Fin ℓ × Fin ℓ)) * ((2 * (ℓ * M) + 1) * (2 * I.card + 1))) ∧
    unif.real {x : State ℓ | ¬∀ k : Fin d, pull G x (digit 0 k n) = if k = l then x (.inr 0) else x (digit 0 k n)} ≤
      d * (2 * ((ℓ + 1) * V) / ℓ ^ (2 * n + 1)) := by
  have two := (Fact.out : ℓ.Prime).one_lt
  let K := (box ℓ d (n + 1)).prod ((listed (fun i : Fin 2 => .inr i) fun _ _ => by simp [Fin.ext_iff]).map (finTwoArrowEquiv _))
    (by simp [Finset.disjoint_right])
  have read (g : Equiv.Perm _) (x) : grid d (n + 1) (pull (K.perm g⁻¹) x) = place (g (K.read x)).1 := congrArg (place ∘ Prod.fst) (K.read_perm g⁻¹ x)
  have moves {g : Equiv.Perm _} {s} (h : ∀ p, ∃ j : ℤ, |j| ≤ ℓ ∧ place (g p).1 = place p.1 + j • s) : Moves (n + 1) (K.perm g⁻¹) s := fun x =>
    ⟨fun m μ => dependsOn_phase m μ fun i k => K.perm_apply _ _ (by obtain ⟨_, _, _, rfl⟩ := mem_reg.1 k; simp [K]), read g x ▸ h _⟩
  set Q : ℕ := ℓ ^ (2 * n + 1) with hQ
  obtain ⟨G, along, exact, routed⟩ := exists_gate_swap_digit (m := ℓ ^ (2 * (n + 1))) two (fun v => .ofNat ℓ (v l / Q).toNat) b eτ
  refine ⟨K.perm G⁻¹, moves along, fun len ε z h => ?_, ?_⟩
  · have step {s} (h : ∀ g, Moves (n + 1) g s → len g ≤ ε) : Step (len.comp K.perm) s ε := fun g k => by
      simpa using h _ (moves (g := g) fun p => (k p).imp fun _ k => ⟨by omega, k.2⟩)
    simpa only [map_inv, map_inv_eq_map, GroupSeminorm.comp_apply, Nat.cast_mul, mul_assoc] using routed _ ε (step z) fun i m => step (h i m)
  let B := (ℓ + 1) * V
  let F : Finset (ZMod Q) := (Finset.Ico (-B : ℤ) B).image (↑)
  refine le_trans (measureReal_mono (s₂ := ⋃ k : Fin d, {x | (reg ℓ 0 k (-(n + 1 : ℕ)) (2 * n + 1)).read x ∈ (F : Set (ZMod Q))})
    fun x => not_imp_comm.1 fun m => ?_) ((measureReal_iUnion_fintype_le _).trans ?_)
  swap
  · simp only [Boxes.Register.unif_mem, Set.ncard_coe_finset, Nat.card_zmod, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
    gcongr; exact mod_cast show F.card ≤ 2 * B from Finset.card_image_le.trans (by simp; omega)
  have low (k : Fin d) : ∃ a : ℤ, B ≤ a ∧ a + B < Q ∧ grid d (n + 1) x k = a + Q * (x (digit 0 k n) : ℕ) := by
    have o : (reg ℓ 0 k (-(n + 1 : ℕ)) (2 * n + 1)).read x ∉ F := fun o => m (Set.mem_iUnion.2 ⟨k, o⟩)
    rw [grid_succ]; generalize (reg ℓ 0 k (-(n + 1 : ℕ)) (2 * n + 1)).read x = t at o
    have : t.val < Q := t.val_lt
    refine ⟨_, not_lt.1 fun c => o (Finset.mem_image.2 ⟨t.val, Finset.mem_Ico.2 ⟨by omega, c⟩, by simp⟩),
      not_le.1 fun c => o (Finset.mem_image.2 ⟨t.val - Q, Finset.mem_Ico.2 (by omega), by simp⟩), rfl⟩
  have split {v a : ℤ} {u : Fin ℓ} (p : V ≤ a) (q : a + V < Q) (e : v = a + Q * (u : ℕ)) :
      v / Q = (u : ℕ) ∧ (I.card * w : ℕ) ≤ v ∧ v + (I.card * w : ℕ) < (ℓ ^ (2 * (n + 1)) : ℕ) := by
    have : (Q : ℤ) * (u : ℕ) + Q ≤ (ℓ ^ (2 * (n + 1)) : ℕ) := mod_cast Nat.mul_le_mul_left Q u.2
    have : 0 ≤ (Q : ℤ) * (u : ℕ) := by positivity
    exact ⟨by rw [e, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt] <;> omega, by omega⟩
  have eB : (B : ℤ) = ℓ * V + V := by simp [B, add_mul]
  have old (k) := let ⟨_, _, _, e⟩ := low k; split (v := grid d (n + 1) x k) (u := x (digit 0 k n)) (by rw [eB] at *; nlinarith) (by rw [eB] at *; nlinarith) e
  have new (k) := let ⟨a, p, q, e⟩ := low k
    have : |(x (.inr 0) - x (digit 0 l n) : ℤ) * (τ k - if k = l then (Q : ℤ) else 0)| ≤ ℓ * V := by
      rw [abs_mul]; gcongr; exacts [abs_le.2 (by omega), near k]
    split (v := (grid d (n + 1) x + (x (.inr 0) - x (digit 0 l n) : ℤ) • τ) k) (u := if k = l then x (.inr 0) else x (digit 0 k n))
      (a := a + (x (.inr 0) - x (digit 0 l n) : ℤ) * (τ k - if k = l then (Q : ℤ) else 0)) (by linarith [abs_le.1 this]) (by linarith [abs_le.1 this])
      (by rw [Pi.add_apply, e, Pi.smul_apply, smul_eq_mul]; split_ifs with h <;> [rw [h]; skip] <;> ring)
  have e := (read G x).trans <| exact (K.read x) (grid d (n + 1) x + (x (.inr 0) - x (digit 0 l n) : ℤ) • τ)
    (by rw [show place (K.read x).1 = grid d (n + 1) x from rfl, (old l).1, Int.toNat_natCast, Fin.ofNat_val_eq_self]; rfl)
    (fun k => (old k).2) (fun k => (new k).2) (by rw [(new l).1, Int.toNat_natCast, Fin.ofNat_val_eq_self]; simp [K])
  intro k
  have := (new k).1
  rwa [← e, grid_succ, Int.add_mul_ediv_left _ _ (mod_cast NeZero.ne _), Int.ediv_eq_zero_of_lt (by omega) (Nat.cast_lt.2 (ZMod.val_lt _)), zero_add,
    Nat.cast_inj, Fin.val_inj] at this

theorem exists_exchange {L : Lin} [World L] (R : Digits L ℓ) : ∃ G, Moves (n + 1) G τ ∧
    IsShortGateProduct (n + 1) G I s (Nat.card (Sym2 (Fin ℓ × Fin ℓ)) * ((2 * (ℓ * M) + 1) * (2 * I.card + 1))) ∧
    d2 (R.gate G • R.q (ones (digits (l + 1) n (n + 1 : ℕ)))) (R.q (ones (digits l n (n + 1 : ℕ))) + R.q (ones {.inr 0})) ≤
      2 * √(d + 6) * (d * (2 * ((ℓ + 1) * V) / ℓ ^ (2 * n + 1)) : ℝ) ^ (3⁻¹ : ℝ) := by
  obtain ⟨G, moves, routed, rare⟩ := exists_gate_exchange_top_digit l b eτ short near
  let K := listed (ℓ := ℓ) (fun i : Fin (l + 1) => digit 0 i n) fun _ _ => by simp [Fin.ext_iff]
  let K' := listed (ℓ := ℓ) (fun i : Fin (l + 1) => if i.1 = l then .inr 0 else digit 0 i n) fun i j => by
    split_ifs <;> simp [Fin.ext_iff]; omega
  have e : digits (l + 1) n (n + 1 : ℕ) = K.digits := by ext; simp [K, mem_digits, Fin.exists_iff, ← and_assoc, ← le_antisymm_iff]
  have e' : digits l n (n + 1 : ℕ) ∪ {.inr 0} = K'.digits := by
    ext i; simp only [K', listed_digits, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', Finset.mem_union]
    simp [mem_digits, Fin.exists_iff]; grind
  refine ⟨G, moves, routed, ?_⟩
  rw [← R.q_add, ← ones_union (by simp), e, e', ← R.flag_of_digits K.read_eq, ← R.flag_of_digits K'.read_eq, R.digits_lemma1 K.reads]
  refine R.readings.d2_le_of_rare (K.reads.gate _) K'.reads (by simpa using Nat.pow_le_pow_right (NeZero.pos ℓ) l.2)
    (le_trans (measureReal_mono fun x => mt fun h => funext fun i => (h ⟨i, by omega⟩).trans ?_) rare)
  simp [K', Fin.ext_iff, apply_ite x]

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
