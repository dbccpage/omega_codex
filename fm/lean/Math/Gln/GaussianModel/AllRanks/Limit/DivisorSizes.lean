import Gln.GaussianModel.AllRanks.Limit.ConvexDivisors
import Gln.GaussianModel.AllRanks.Limit.BoundedSums

namespace Grand.Limit

variable {P : Type} [Divisors P] {ι κ V W K : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedRing K] {R R' : ι → ℝ}
  {u v : ι → P → V} {w : ι → P → W} {S S' : ι → Set P} {c : ι → K} {f : ι → P → K}

namespace BoundedSize

theorem of_le (h : BoundedSize R u) (e : ∀ i p, ‖w i p‖ ≤ ‖u i p‖) : BoundedSize R w := let ⟨M, a, b⟩ := h; ⟨M, a, fun i => (b i).of_le (e i)⟩
protected theorem congr (h : BoundedSize R u) (e : ∀ i p, u i p = v i p) : BoundedSize R v := h.of_le fun i p => by rw [e]
theorem comp (h : BoundedSize R u) (e : κ → ι) : BoundedSize (fun k => R (e k)) fun k => u (e k) := let ⟨_, a, b⟩ := h; ⟨_, a.comp e, fun _ => b _⟩
protected theorem trans (h : BoundedSize R' u) (hR : Bounded R R') : BoundedSize R u := let ⟨M, a, b⟩ := h; ⟨M, a.trans hR, b⟩
protected theorem neg (h : BoundedSize R u) : BoundedSize R fun i p => -u i p := h.of_le fun _ _ => (norm_neg _).le
protected theorem add (h : BoundedSize R u) (h' : BoundedSize R v) : BoundedSize R fun i p => u i p + v i p :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, a.add a', fun i => (b i).add (b' i)⟩
protected theorem sub (h : BoundedSize R u) (h' : BoundedSize R v) : BoundedSize R fun i p => u i p - v i p := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
protected theorem mul (h : BoundedSize R f) (hc : Bounded R c) : BoundedSize R fun i p => c i * f i p :=
  let ⟨_, a, b⟩ := h; ⟨_, hc.norm.mul a, fun i => (b i).mul_left (c i)⟩
protected theorem max {u v : ι → P → ℝ} (h : BoundedSize R u) (h' : BoundedSize R v) : BoundedSize R fun i p => max (u i p) (v i p) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, a.max a', fun i => ((b i).mono (le_max_left ..)).max ((b' i).mono (le_max_right ..))⟩
protected theorem min {u v : ι → P → ℝ} (h : BoundedSize R u) (h' : BoundedSize R v) : BoundedSize R fun i p => min (u i p) (v i p) :=
  (h.neg.max h'.neg).neg.congr fun _ _ => by rw [max_neg_neg, neg_neg]

end BoundedSize

theorem negligibleOn_iff : NegligibleOn R S u ↔ Negligible (fun x : Σ i, S i => R x.1) fun x => ‖u x.1 x.2‖ / majorant x.2.1 := by
  constructor
  · rintro ⟨ε, a, b⟩
    exact (a.comp Sigma.fst).of_nonneg (fun _ => div_nonneg (norm_nonneg _) (majorant_pos _).le) fun x => (div_le_iff₀ (majorant_pos _)).2 (b _ _ x.2.2)
  · intro h
    obtain ⟨ε, a, -, b⟩ := h.exists_uniform Sigma.fst
    exact ⟨ε, a, fun i p hp => (div_le_iff₀ (majorant_pos _)).1 ((le_abs_self _).trans (b ⟨i, p, hp⟩))⟩

namespace NegligibleOn

theorem of_pow (h : ∀ K : ℕ, ∃ M, ∀ i, ∀ p ∈ S i, ‖u i p‖ ≤ M / big (R i) ^ K * majorant p) : NegligibleOn R S u :=
  let ⟨ε, a, _, b⟩ := exists_negligible (R := R) (Q := fun i ε => ∀ p ∈ S i, ‖u i p‖ ≤ ε * majorant p)
    (fun _ _ _ l h p hp => (h p hp).trans (mul_le_mul_of_nonneg_right l (majorant_pos p).le)) h
  ⟨ε, a, b⟩

theorem exists_uniform {S : κ → Set P} {u : κ → P → V} (e : κ → ι) (h : NegligibleOn (fun k => R (e k)) S u) :
    ∃ ε : ι → ℝ, Negligible R ε ∧ (∀ i, 0 < ε i) ∧ ∀ k, ∀ p ∈ S k, ‖u k p‖ ≤ ε (e k) * majorant p :=
  let ⟨_, a, b⟩ := h; let ⟨ε, a, pos, c⟩ := a.exists_uniform e
  ⟨ε, a, pos, fun k p hp => (b k p hp).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (c k)) (majorant_pos p).le)⟩

theorem exists_pos (h : NegligibleOn R S u) : ∃ ε : ι → ℝ, Negligible R ε ∧ (∀ i, 0 < ε i) ∧ ∀ i, ∀ p ∈ S i, ‖u i p‖ ≤ ε i * majorant p :=
  h.exists_uniform id

theorem of_le (h : NegligibleOn R S u) (e : ∀ i, ∀ p ∈ S i, ‖w i p‖ ≤ ‖u i p‖) : NegligibleOn R S w :=
  let ⟨ε, a, b⟩ := h; ⟨ε, a, fun i p hp => (e i p hp).trans (b i p hp)⟩
protected theorem congr (h : NegligibleOn R S u) (e : ∀ i, ∀ p ∈ S i, u i p = v i p) : NegligibleOn R S v := h.of_le fun i p hp => by rw [e i p hp]
theorem mono (h : NegligibleOn R S u) (e : ∀ i, S' i ⊆ S i) : NegligibleOn R S' u := let ⟨ε, a, b⟩ := h; ⟨ε, a, fun i p hp => b i p (e i hp)⟩
theorem of_eq_zero (e : ∀ i, ∀ p ∈ S i, u i p = 0) : NegligibleOn R S u := ⟨_, .zero, fun i p hp => by simp [e i p hp]⟩
theorem comp (h : NegligibleOn R S u) (e : κ → ι) : NegligibleOn (fun k => R (e k)) (fun k => S (e k)) fun k => u (e k) :=
  let ⟨_, a, b⟩ := h; ⟨_, a.comp e, fun _ => b _⟩
protected theorem trans (h : NegligibleOn R' S u) (hR : Bounded R' R) : NegligibleOn R S u := let ⟨M, a, b⟩ := h; ⟨M, a.trans hR, b⟩
protected theorem neg (h : NegligibleOn R S u) : NegligibleOn R S fun i p => -u i p := h.of_le fun _ _ _ => (norm_neg _).le
protected theorem add (h : NegligibleOn R S u) (h' : NegligibleOn R S v) : NegligibleOn R S fun i p => u i p + v i p :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, a.add a', fun i p hp => (norm_add_le _ _).trans (by linarith [b i p hp, b' i p hp])⟩
protected theorem sub (h : NegligibleOn R S u) (h' : NegligibleOn R S v) : NegligibleOn R S fun i p => u i p - v i p := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
protected theorem symm (h : NegligibleOn R S fun i p => u i p - v i p) : NegligibleOn R S fun i p => v i p - u i p := by simpa using h.neg
theorem triangle {w : ι → P → V} (h : NegligibleOn R S fun i p => u i p - v i p) (h' : NegligibleOn R S fun i p => v i p - w i p) :
    NegligibleOn R S fun i p => u i p - w i p := by simpa using h.add h'
protected theorem mul (h : NegligibleOn R S f) (hc : Bounded R c) : NegligibleOn R S fun i p => c i * f i p :=
  let ⟨_, a, b⟩ := h; ⟨_, hc.norm.mul_negligible a, fun i p hp => (norm_mul_le _ _).trans (by rw [mul_assoc]; gcongr; exact b i p hp)⟩
protected theorem union (h : NegligibleOn R S u) (h' : NegligibleOn R S' u) : NegligibleOn R (fun i => S i ∪ S' i) u :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'
  ⟨_, a.max a', fun i p hp => by rw [max_mul_of_nonneg _ _ (majorant_pos p).le]; exact le_max_iff.2 (hp.imp (b i p) (b' i p))⟩

theorem sum_finset {A : ι → Type*} {s : ∀ i, Finset (A i)} {u : ∀ i, A i → P → V} (hs : Bounded R fun i => ((s i).card : ℝ))
    (h : NegligibleOn (fun x : Σ i, s i => R x.1) (fun x => S x.1) fun x => u x.1 x.2) : NegligibleOn R S fun i p => ∑ a ∈ s i, u i a p :=
  let ⟨ε, a, _, b⟩ := h.exists_uniform Sigma.fst
  ⟨_, hs.mul_negligible a, fun i p hp => (norm_sum_le_of_le (n := fun _ => ε i * majorant p) _ fun a ha => b ⟨i, a, ha⟩ p hp).trans (by simp [mul_assoc])⟩

theorem size (h : NegligibleOn R S u) (e : ∀ i p, u i p ≠ 0 → p ∈ S i) : NegligibleSize R u :=
  let ⟨ε, a, pos, b⟩ := h.exists_pos
  ⟨ε, a, fun i p => (eq_or_ne (u i p) 0).elim (fun z => by simpa [z] using (mul_pos (pos i) (majorant_pos p)).le) fun z => b i p (e i p z)⟩

end NegligibleOn

namespace NegligibleSize

theorem on (h : NegligibleSize R u) (S : ι → Set P := fun _ => .univ) : NegligibleOn R S u := let ⟨ε, a, b⟩ := h; ⟨ε, a, fun i p _ => b i p⟩
theorem exists_pos (h : NegligibleSize R u) : ∃ ε : ι → ℝ, Negligible R ε ∧ (∀ i, 0 < ε i) ∧ ∀ i, SizeLE (u i) (ε i) :=
  let ⟨ε, a, pos, b⟩ := h.on.exists_pos; ⟨ε, a, pos, fun i p => b i p trivial⟩
theorem boundedSize (h : NegligibleSize R u) : BoundedSize R u := let ⟨ε, a, b⟩ := h; ⟨ε, a.bounded, b⟩
theorem of_le (h : NegligibleSize R u) (e : ∀ i p, ‖w i p‖ ≤ ‖u i p‖) : NegligibleSize R w := let ⟨M, a, b⟩ := h; ⟨M, a, fun i => (b i).of_le (e i)⟩
protected theorem congr (h : NegligibleSize R u) (e : ∀ i p, u i p = v i p) : NegligibleSize R v := h.of_le fun i p => by rw [e]
theorem comp (h : NegligibleSize R u) (e : κ → ι) : NegligibleSize (fun k => R (e k)) fun k => u (e k) := (h.on.comp e).size (by simp)
protected theorem trans (h : NegligibleSize R' u) (hR : Bounded R' R) : NegligibleSize R u := (h.on.trans hR).size (by simp)
protected theorem zero : NegligibleSize R fun _ (_ : P) => (0 : V) := ⟨_, .zero, fun _ => .zero le_rfl⟩
protected theorem neg (h : NegligibleSize R u) : NegligibleSize R fun i p => -u i p := h.on.neg.size (by simp)
protected theorem add (h : NegligibleSize R u) (h' : NegligibleSize R v) : NegligibleSize R fun i p => u i p + v i p := (h.on.add h'.on).size (by simp)
protected theorem sub (h : NegligibleSize R u) (h' : NegligibleSize R v) : NegligibleSize R fun i p => u i p - v i p := (h.on.sub h'.on).size (by simp)
protected theorem symm (h : NegligibleSize R fun i p => u i p - v i p) : NegligibleSize R fun i p => v i p - u i p := h.on.symm.size (by simp)
theorem triangle {w : ι → P → V} (h : NegligibleSize R fun i p => u i p - v i p) (h' : NegligibleSize R fun i p => v i p - w i p) :
    NegligibleSize R fun i p => u i p - w i p := (h.on.triangle h'.on).size (by simp)
protected theorem mul (h : NegligibleSize R f) (hc : Bounded R c) : NegligibleSize R fun i p => c i * f i p := (h.on.mul hc).size (by simp)

end NegligibleSize

theorem BoundedSize.negligible_mul (h : BoundedSize R f) (hc : Negligible R c) : NegligibleSize R fun i p => c i * f i p :=
  let ⟨_, a, b⟩ := h; ⟨_, hc.norm.mul_bounded a, fun i => (b i).mul_left (c i)⟩

end Grand.Limit
