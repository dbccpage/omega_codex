import Gln.GaussianModel.AllRanks.HodgeSign.ClassRules

namespace Grand.HodgeSignConclusion

open Limit Pointwise

variable {n : ℕ} {P ι : Type} [Classes n P] {R : ι → ℝ}

def Comb (N : ℝ) (S : Set (Class P)) (x : Class P) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (β : A → ℂ) (y : A → Class P), Fintype.card A ≤ N ∧ (∀ a, ‖β a‖ ≤ N) ∧ (∀ a, y a ∈ S) ∧ x = ∑ a, β a • y a

namespace Comb

variable {N N' : ℝ} {S S' : Set (Class P)} {x x' : Class P}

theorem nonneg : Comb N S x → 0 ≤ N := fun ⟨_, _, _, _, h, _⟩ => (Nat.cast_nonneg _).trans h

theorem mono (h : Comb N S x) (l : N ≤ N') (s : S ⊆ S') : Comb N' S' x :=
  let ⟨A, _, β, y, a, b, c, d⟩ := h
  ⟨A, _, β, y, a.trans l, fun _ => (b _).trans l, fun _ => s (c _), d⟩

theorem zero : Comb 0 S 0 := ⟨Empty, inferInstance, 0, 0, by simp⟩

theorem of_mem (h : x ∈ S) : Comb 1 S x := ⟨Unit, inferInstance, 1, fun _ => x, by simpa⟩

theorem add (h : Comb N S x) (h' : Comb N' S x') : Comb (N + N') S (x + x') := by
  have p := h.nonneg
  have p' := h'.nonneg
  obtain ⟨A, _, β, y, a, b, c, rfl⟩ := h
  obtain ⟨A', _, β', y', a', b', c', rfl⟩ := h'
  exact ⟨A ⊕ A', inferInstance, Sum.elim β β', Sum.elim y y', by simpa using add_le_add a a',
    Sum.forall.2 ⟨fun k => (b k).trans (by simpa), fun k => (b' k).trans (by simpa)⟩, Sum.forall.2 ⟨c, c'⟩, by simp⟩

theorem sum {A : Type} {s : Finset A} {N : A → ℝ} {x : A → Class P} (h : ∀ a ∈ s, Comb (N a) S (x a)) : Comb (∑ a ∈ s, N a) S (∑ a ∈ s, x a) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons a s _ ih => simpa only [Finset.sum_cons] using (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

theorem smul (h : Comb N S x) (c : ℂ) : Comb (big ‖c‖ * N) S (c • x) := by
  have p := h.nonneg
  obtain ⟨A, _, β, y, a, b, m, rfl⟩ := h
  refine ⟨A, _, fun k => c * β k, y, a.trans (le_mul_of_one_le_left p (one_le_big _)), fun k => ?_, m, by simp [Finset.smul_sum, mul_smul]⟩
  exact norm_mul_le_of_le (le_big _) (b k)

theorem mul (h : Comb N S x) (h' : Comb N' S' x') : Comb (N * N') (S * S') (x * x') := by
  have p := h.nonneg
  obtain ⟨A, _, β, y, a, b, c, rfl⟩ := h
  obtain ⟨A', _, β', y', a', b', c', rfl⟩ := h'
  exact ⟨A × A', inferInstance, fun k => β k.1 * β' k.2, fun k => y k.1 * y' k.2, by simpa using mul_le_mul a a' (by simp) p,
    fun k => norm_mul_le_of_le (b _) (b' _), fun k => Set.mul_mem_mul (c _) (c' _), by simp only [Finset.sum_mul_sum, Fintype.sum_prod_type, smul_mul_smul_comm]⟩

theorem mul_left (h : Comb N S x) (c : Class P) (s : ∀ y ∈ S, c * y ∈ S') : Comb N S' (c * x) := by
  obtain ⟨A, _, β, y, a, b, m, rfl⟩ := h
  exact ⟨A, _, β, _, a, b, fun k => s _ (m k), by simp [Finset.mul_sum]⟩

protected theorem star (h : Comb N S x) (s : ∀ y ∈ S, star y = y) : Comb N S (star x) := by
  obtain ⟨A, _, β, y, a, b, m, rfl⟩ := h
  exact ⟨A, _, star β, y, a, by simpa, m, by simp [s _ (m _)]⟩

end Comb

variable (R) in
def Within (N : ι → ℝ) (S : ι → Set (Class P)) (X : ι → Class P) : Prop :=
  ∃ Y : ι → Class P, (∀ i, Comb (N i) (S i) (Y i)) ∧ Negligible R fun i => X i - Y i

variable {N N' : ι → ℝ} {S S' : ι → Set (Class P)} {X X' : ι → Class P} {c : ι → ℂ}

namespace Within

theorem mono (h : Within R N S X) (l : ∀ i, N i ≤ N' i) (s : ∀ i, S i ⊆ S' i) : Within R N' S' X :=
  h.imp fun _ h => ⟨fun i => (h.1 i).mono (l i) (s i), h.2⟩

theorem congr (h : Within R N S X) (e : ∀ i, X' i = X i) : Within R N S X' := by rwa [funext e]

theorem add : Within R N S X → Within R N' S X' → Within R (fun i => N i + N' i) S fun i => X i + X' i :=
  fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, fun i => (a i).add (a' i), (b.add b').congr fun i => by ring⟩

theorem sum {A : Type} {s : Finset A} {N : A → ι → ℝ} {X : A → ι → Class P} (h : ∀ a ∈ s, Within R (N a) S (X a)) :
    Within R (fun i => ∑ a ∈ s, N a i) S fun i => ∑ a ∈ s, X a i := by
  choose! Y a b using h
  exact ⟨_, fun i => .sum fun k hk => a k hk i, by simpa using Negligible.sum b⟩

theorem mul_left (h : Within R N S X) (hc : Bounded R X') (s : ∀ i, ∀ y ∈ S i, X' i * y ∈ S' i) : Within R N S' fun i => X' i * X i :=
  let ⟨_, a, b⟩ := h
  ⟨_, fun i => (a i).mul_left _ (s i), (hc.mul_negligible b).congr fun i => by ring⟩

theorem smul_left (h : Within R N S X) (hc : Bounded R c) (s : ∀ i, ∀ y ∈ S i, c i • y ∈ S' i) : Within R N S' fun i => c i • X i := by
  simpa using h.mul_left (S' := S') (bounded_smul hc (.const 1)) (by simpa)

end Within

variable (R) in
structure Spans (S : ι → Set (Class P)) (X : ι → Class P) : Prop where
  bounded : Bounded R X
  out : ∃ N, Bounded R N ∧ Within R N S X

namespace Spans

theorem mono (h : Spans R S X) (s : ∀ i, S i ⊆ S' i) : Spans R S' X := ⟨h.1, h.2.imp fun _ h => ⟨h.1, h.2.mono (fun _ => le_rfl) s⟩⟩

theorem congr (h : Spans R S X) (e : ∀ i, X' i = X i) : Spans R S X' := by rwa [funext e]

theorem of_negligible (h : Negligible R X) : Spans R S X := ⟨h.bounded, _, .const 0, _, fun _ => .zero, by simpa⟩

theorem of_mem (h : Bounded R X) (m : ∀ i, X i ∈ S i) : Spans R S X := ⟨h, _, .const 1, _, fun i => .of_mem (m i), by simpa using Negligible.zero⟩

theorem add : Spans R S X → Spans R S X' → Spans R S fun i => X i + X' i := fun ⟨a, _, b, c⟩ ⟨a', _, b', c'⟩ => ⟨a.add a', _, b.add b', c.add c'⟩

theorem near (h : Spans R S X) (e : Negligible R fun i => X' i - X i) : Spans R S X' := by simpa using h.add (of_negligible e)

theorem smul (h : Spans R S X) (hc : Bounded R c) : Spans R S fun i => c i • X i :=
  let ⟨a, _, b, _, d, e⟩ := h
  ⟨bounded_smul hc a, _, hc.norm.big.mul b, _, fun i => (d i).smul (c i), by simpa only [smul_sub] using negligible_smul hc e⟩

theorem mul : Spans R S X → Spans R S' X' → Spans R (fun i => S i * S' i) fun i => X i * X' i := fun ⟨a, _, b, _, d, e⟩ ⟨a', _, b', _, d', e'⟩ =>
  ⟨a.mul a', _, b.mul b', _, fun i => (d i).mul (d' i), ((e.mul_bounded a').add ((a.sub e.bounded).mul_negligible e')).congr fun i => by ring⟩

protected theorem star (h : Spans R S X) (s : ∀ i, ∀ y ∈ S i, star y = y) : Spans R S fun i => star (X i) :=
  let ⟨a, _, b, _, d, e⟩ := h
  ⟨a.mono (by simp), _, b, _, fun i => (d i).star (s i), e.mono fun i => by rw [← star_sub, norm_star]⟩

theorem fibre {A : ι → Type} [∀ i, Fintype (A i)] {X : (Σ i, A i) → Class P} (h : Spans (fun a : Σ i, A i => R a.1) (fun a => S a.1) X)
    (hA : Bounded R fun i => (Fintype.card (A i) : ℝ)) : Spans R S fun i => ∑ a, X ⟨i, a⟩ :=
  let ⟨a, _, b, _, d, e⟩ := h
  ⟨bounded_fibre hA a, _, bounded_fibre hA b, _, fun i => .sum fun k _ => d ⟨i, k⟩, by simpa using negligible_fibre hA e⟩

end Spans

end Grand.HodgeSignConclusion
