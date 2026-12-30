import Gln.GaussianModel.AllRanks.Limit.ConvexDivisors
import Mathlib.Algebra.BigOperators.Field

namespace Grand.Limit

variable {P : Type} [Divisors P] {T : Type*} {M M' c : ℝ} {k : ℕ} {u v w H : P → ℝ}

theorem DominatedSizeLE.mono (h : DominatedSizeLE u M) (hM : M ≤ M') : DominatedSizeLE u M' := let ⟨a, H, b, c⟩ := h; ⟨a.mono hM, H, b.mono hM, c⟩
theorem DominatedSizeLE.congr (h : DominatedSizeLE u M) (e : ∀ p, u p = v p) : DominatedSizeLE v M := funext e ▸ h
theorem IsConvex.dominatedSizeLE_of_sizeLE (h : IsConvex u) (hM : SizeLE u M) : DominatedSizeLE u M := ⟨hM, u, hM, h.dominates⟩
theorem DominatedSizeLE.zero (h : 0 ≤ M) : DominatedSizeLE (fun _ : P => 0) M := IsConvex.zero.dominatedSizeLE_of_sizeLE (.zero h)
theorem DominatedSizeLE.neg (h : DominatedSizeLE u M) : DominatedSizeLE (fun p => -u p) M := let ⟨a, H, b, c⟩ := h; ⟨a.neg, H, b, c.neg⟩
theorem DominatedSizeLE.add (h : DominatedSizeLE u M) (h' : DominatedSizeLE v M') : DominatedSizeLE (fun p => u p + v p) (M + M') :=
  let ⟨a, _, b, c⟩ := h; let ⟨a', _, b', c'⟩ := h'; ⟨a.add a', _, b.add b', c.add c'⟩
theorem DominatedSizeLE.sub (h : DominatedSizeLE u M) (h' : DominatedSizeLE v M') : DominatedSizeLE (fun p => u p - v p) (M + M') := h.add h'.neg
theorem DominatedSizeLE.const_mul (h : DominatedSizeLE u M) (c : ℝ) : DominatedSizeLE (fun p => c * u p) (|c| * M) :=
  let ⟨a, _, b, d⟩ := h; ⟨a.mul_left c, _, b.const_mul (abs_nonneg c), d.mul le_rfl⟩

theorem Dominates.exists_dominatedSizeLE (h : Dominates H u) : ∃ M, DominatedSizeLE u M :=
  let ⟨a, ha⟩ := h.exists_size; let ⟨b, hb⟩ := h.convex.exists_size; ⟨_, ha.mono (le_max_left a b), H, hb.mono (le_max_right a b), h⟩

theorem DominatedSizeLE.tsum {u : T → P → ℝ} {M : T → ℝ} (h : ∀ t, DominatedSizeLE (u t) (M t)) (hM : Summable M) : DominatedSizeLE (fun p => ∑' t, u t p) (∑' t, M t) := by
  choose a H b d using h
  refine ⟨.tsum a hM, _, .tsum b hM, ?_, ?_⟩
  · exact (IsConvex.tsum (fun t => (d t).1) (fun t => (b t).add (a t)) (hM.add hM)).congr fun p =>
      (SizeLE.summable b hM p).tsum_add (SizeLE.summable a hM p)
  · exact (IsConvex.tsum (fun t => (d t).2) (fun t => (b t).sub (a t)) (hM.add hM)).congr fun p =>
      (SizeLE.summable b hM p).tsum_sub (SizeLE.summable a hM p)

theorem IsOperation.dominatedSizeLE_sum {A : Type*} [Fintype A] {u : A → P → ℝ} {N : A → ℝ} (hw : IsOperation M u w) (hM : 0 ≤ M) (h : ∀ a, DominatedSizeLE (u a) (N a)) :
    DominatedSizeLE w (3 * M * ∑ a, N a) := by
  choose a H b d using h
  have s := hw.sizeLE a
  exact ⟨s.mono (by linarith [s.nonneg]), _, (s.add (((SizeLE.sum fun i _ => b i).const_mul hM).const_mul zero_le_two)).mono (by linarith),
    hw.dominates hM d⟩

omit [Divisors P] in
theorem isOperation_max (u v : P → ℝ) : IsOperation 1 ![u, v] fun p => max (u p) (v p) := fun p => by
  rcases le_total (u p) (v p) with h | h
  · exact ⟨![0, 1], by simp, by simpa using h, by simp⟩
  · exact ⟨![1, 0], by simp, by simpa using h, by simp⟩

theorem DominatedSizeLE.max (h : DominatedSizeLE u M) (h' : DominatedSizeLE v M') : DominatedSizeLE (fun p => max (u p) (v p)) (3 * (M + M')) := by
  simpa using (isOperation_max u v).dominatedSizeLE_sum (N := ![M, M']) zero_le_one (by simp [h, h'])

theorem TameLE.sizeLE (h : TameLE k u M) : SizeLE u (2 * M) := by
  obtain ⟨v, a, b⟩ := h 1 le_rfl
  simpa [two_mul] using b.add a.1

theorem TameLE.nonneg (h : TameLE k u M) : 0 ≤ M := by linarith [h.sizeLE.nonneg]
theorem TameLE.congr (h : TameLE k u M) (e : ∀ p, u p = v p) : TameLE k v M := funext e ▸ h

theorem TameLE.mono (h : TameLE k u M) (hM : M ≤ M') : TameLE k u M' := fun J hJ =>
  let ⟨v, a, b⟩ := h J hJ; ⟨v, a.mono (by gcongr), b.mono (by gcongr)⟩

theorem TameLE.anti {k' : ℕ} (h : TameLE k' u M) (hk : k ≤ k') : TameLE k u M := fun J hJ =>
  let ⟨v, a, b⟩ := h J hJ; ⟨v, a, b.mono (div_le_div_of_nonneg_left h.nonneg (by positivity) (pow_le_pow_right₀ hJ hk))⟩

theorem DominatedSizeLE.tameLE (h : DominatedSizeLE u M) (k : ℕ) : TameLE k u M := fun J hJ =>
  ⟨u, h.mono (le_mul_of_one_le_right h.1.nonneg hJ), by simpa using SizeLE.zero (P := P) (V := ℝ) (div_nonneg h.1.nonneg (by positivity))⟩

theorem TameLE.add (h : TameLE k u M) (h' : TameLE k v M') : TameLE k (fun p => u p + v p) (M + M') := fun J hJ =>
  let ⟨_, a, b⟩ := h J hJ; let ⟨_, a', b'⟩ := h' J hJ
  ⟨_, (a.add a').mono (add_mul ..).ge, ((b.add b').mono (add_div ..).ge).congr fun _ => by ring⟩

theorem TameLE.const_mul (h : TameLE k u M) (c : ℝ) : TameLE k (fun p => c * u p) (|c| * M) := fun J hJ =>
  let ⟨_, a, b⟩ := h J hJ; ⟨_, (a.const_mul c).mono (mul_assoc ..).ge, ((b.mul_left c).mono (mul_div_assoc ..).ge).congr fun _ => by ring⟩

theorem TameLE.neg (h : TameLE k u M) : TameLE k (fun p => -u p) M := by simpa using h.const_mul (-1)
theorem TameLE.sub (h : TameLE k u M) (h' : TameLE k v M') : TameLE k (fun p => u p - v p) (M + M') := h.add h'.neg

theorem TameLE.tsum {u : T → P → ℝ} {M : T → ℝ} (h : ∀ t, TameLE k (u t) (M t)) (hM : Summable M) :
    TameLE k (fun p => ∑' t, u t p) (∑' t, M t) := fun J hJ => by
  choose v a b using fun t => h t J hJ
  refine ⟨_, (DominatedSizeLE.tsum a (hM.mul_right J)).mono tsum_mul_right.le, ((SizeLE.tsum b (hM.div_const _)).mono tsum_div_const.le).congr fun p => ?_⟩
  exact (SizeLE.summable (fun t => (h t).sizeLE) (hM.mul_left 2) p).tsum_sub (SizeLE.summable (fun t => (a t).1) (hM.mul_right J) p)

theorem TameLE.sum {s : Finset T} {u : T → P → ℝ} {M : T → ℝ} (h : ∀ t ∈ s, TameLE k (u t) (M t)) :
    TameLE k (fun p => ∑ t ∈ s, u t p) (∑ t ∈ s, M t) := by
  induction s using Finset.cons_induction with
  | empty => exact (DominatedSizeLE.zero le_rfl).tameLE k
  | cons t s ht ih => simpa only [Finset.sum_cons] using (h t (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem IsOperation.exists_near {A : Type*} [Fintype A] {u v : A → P → ℝ} {ε : A → ℝ} (hw : IsOperation M u w)
    (h : ∀ a, SizeLE (fun p => u a p - v a p) (ε a)) : ∃ w', IsOperation M v w' ∧ SizeLE (fun p => w p - w' p) (M * ∑ a, ε a) := by
  let S : Set (A → ℝ) := {c | (∀ a, |c a| ≤ M) ∧ ∀ q, ∑ a, c a * u a q ≤ w q}
  have hS : IsCompact S := by
    refine (isCompact_Icc (a := fun _ : A => -M) (b := fun _ => M)).of_isClosed_subset ?_
      fun c hc => ⟨fun a => (abs_le.1 (hc.1 a)).1, fun a => (abs_le.1 (hc.1 a)).2⟩
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).inter (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)
  choose c hc he hle using hw
  choose d hd hmax using fun p => hS.exists_isMaxOn ⟨c p, hc p, hle p⟩ (f := fun c => ∑ a, c a * v a p) (by fun_prop)
  refine ⟨fun p => ∑ a, d p a * v a p, fun p => ⟨d p, (hd p).1, rfl, fun q => hmax q (hd p)⟩, fun p => abs_le.2 ?_⟩
  have a := (sizeLE_sum_mul h (hc p)).le p
  have b := (sizeLE_sum_mul h (hd p).1).neg_le p
  simp only [mul_sub, Finset.sum_sub_distrib] at a b
  have e : ∑ a, c p a * v a p ≤ ∑ a, d p a * v a p := hmax p (show c p ∈ S from ⟨hc p, hle p⟩)
  constructor <;> linarith [(hd p).2 p, he p]

theorem IsOperation.tameLE {A : Type*} [Fintype A] {u : A → P → ℝ} {N : A → ℝ} (hw : IsOperation M u w) (hM : 0 ≤ M)
    (h : ∀ a, TameLE k (u a) (N a)) : TameLE k w (3 * M * ∑ a, N a) := fun J hJ => by
  choose v a b using fun a => h a J hJ
  obtain ⟨w', hw', e⟩ := hw.exists_near b
  exact ⟨w', (hw'.dominatedSizeLE_sum hM a).mono (by rw [← Finset.sum_mul, ← mul_assoc]), e.mono (by
    have := e.nonneg; rw [← Finset.sum_div] at this ⊢; rw [mul_div_assoc]; linarith)⟩

theorem TameLE.max (h : TameLE k u M) (h' : TameLE k v M') : TameLE k (fun p => max (u p) (v p)) (3 * (M + M')) := by
  simpa using (isOperation_max u v).tameLE (k := k) (N := ![M, M']) zero_le_one (by simp [h, h'])

theorem TameLE.interpolate {δ : ℝ} (h : TameLE (2 * k + 1) u M) (hδ : 0 < δ) (hu : SizeLE u (M * δ ^ (2 * k + 1))) : TameLE k u (M * δ) := by
  have hM := h.nonneg
  rcases le_total 1 δ with h1 | h1
  · exact (h.anti (by omega)).mono (le_mul_of_one_le_right hM h1)
  intro J hJ
  have J0 : 0 < J := one_pos.trans_le hJ
  rcases le_total (δ ^ 2 * J) 1 with h2 | h2
  · refine ⟨_, .zero (by positivity), (hu.mono ?_).congr fun _ => (sub_zero _).symm⟩
    rw [le_div_iff₀ (by positivity)]
    calc _ = M * δ * (δ ^ 2 * J) ^ k := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h2)
  · obtain ⟨v, a, b⟩ := h (δ * J) (h2.trans (by gcongr; nlinarith))
    refine ⟨v, a.mono (mul_assoc ..).ge, b.mono ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ M * J ^ k * (δ ^ 2 * J) ^ (k + 1) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h2)
      _ = _ := by ring

end Grand.Limit
