import Gln.GaussianModel.AllRanks.TestFunctions.Basic

noncomputable section

namespace Grand

open Filter Topology 𝔸

variable {α ι E F : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] {N k : ℕ}

theorem Schwartz.Decays.tsum {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace E] {g : α → V → E} {M : ℕ → α → ℝ}
    (d : ∀ k a, Decays k (M k a) (g a)) (s : ∀ k, Summable (M k)) (k) : Decays k (∑' a, M k a) fun u => ∑' a, g a u := by
  have b (j : ℕ) (a : α) (u : V) (_ : (j : ℕ∞) ≤ ⊤) := (d j a).bound.le j le_rfl u
  refine ⟨contDiff_tsum (d 0 · |>.smooth) (fun j _ => s j) b, fun j l u => ?_⟩
  rw [iteratedFDeriv_tsum_apply (d 0 · |>.smooth) (fun j _ => s j) b le_top]
  exact tsum_of_norm_bounded ((s k).hasSum.div_const _) fun a => (d k a).le j l u

namespace Test

def BoundedAt (T : Test ι E → F) (N : ℕ) : Prop := ∃ k C, ∀ φ, φ.level ∣ N → ‖T φ‖ ≤ C * φ.seminorm k

theorem BoundedAt.of_gauge {T : Test ι E → F} {C : ℝ} (h : ∀ φ, ‖T φ‖ ≤ C * φ.gauge k) (n : N ≠ 0) : BoundedAt T N :=
  ⟨k, |C| * N ^ k, fun φ d => (h φ).trans ((mul_le_mul (le_abs_self C) (gauge_le d n le_rfl) (φ.gauge_nonneg k) (abs_nonneg C)).trans_eq (mul_assoc ..).symm)⟩

structure Sums (φ : α → Test ι E) (N : ℕ) (ψ : Test ι E) : Prop where
  ne_zero : N ≠ 0
  level (a) : (φ a).level ∣ N
  summable (k : ℕ) : Summable fun a => (φ a).seminorm k
  hasSum (x) : HasSum (fun a => φ a x) (ψ x)

variable {φ : α → Test ι E} {ψ : Test ι E}

theorem hasLevel_tsum (n : N ≠ 0) (l : ∀ a, (φ a).level ∣ N) : HasLevel (fun x => ∑' a, φ a x) N :=
  have h (a : α) := (φ a).hasLevel.mono (l a) n
  ⟨n, fun z => by_contra fun m => z (by simp [fun a => not_not.1 (mt (h a).support m)]), fun p q => tsum_congr fun a => (h a).periodic p q⟩

theorem Sums.coe_eq (h : Sums φ N ψ) : ⇑ψ = fun x => ∑' a, φ a x := funext fun x => (h.hasSum x).tsum_eq.symm
theorem Sums.level_dvd (h : Sums φ N ψ) : ψ.level ∣ N := HasLevel.dvd (h.coe_eq ▸ hasLevel_tsum h.ne_zero h.level)

theorem Sums.equiv {β : Type} (h : Sums φ N ψ) (e : β ≃ α) : Sums (fun b => φ (e b)) N ψ :=
  ⟨h.ne_zero, fun _ => h.level _, fun k => e.summable_iff.2 (h.summable k), fun x => e.hasSum_iff.2 (h.hasSum x)⟩

theorem Sums.prod {β : Type} [Fintype β] {φ : β → α → Test ι E} {ψ : β → Test ι E} (n : N ≠ 0) (h : ∀ b, Sums (φ b) N (ψ b)) :
    Sums (fun p : α × β => φ p.2 p.1) N (∑ b, ψ b) := by
  classical
  have key {G : Type} [NormedAddCommGroup G] (f : β → α → G) (v : β → G) (h : ∀ b, HasSum (f b) (v b)) : HasSum (fun p : α × β => f p.2 p.1) (∑ b, v b) := by
    simpa using hasSum_sum (s := .univ) fun b _ => ((Prod.mk_left_injective b).hasSum_iff (f := fun p : α × β => if b = p.2 then f b p.1 else 0) (a := v b)
      (by simp +contextual)).1 (by simpa [Function.comp_def] using h b)
  exact ⟨n, fun p => (h p.2).level p.1, fun k => ⟨_, key (fun b a => (φ b a).seminorm k) _ fun b => ((h b).summable k).hasSum⟩,
    fun x => by rw [sum_apply]; exact key (φ · · x) _ fun b => (h b).hasSum x⟩

variable [CompleteSpace E]

theorem decays_tsum (s : ∀ k, Summable fun a => (φ a).seminorm k) (k) : Decays k (∑' a, (φ a).seminorm k) fun x => ∑' a, φ a x :=
  fun y => Schwartz.Decays.tsum (fun k a => (φ a).decays k y) s k

theorem exists_sums (n : N ≠ 0) (l : ∀ a, (φ a).level ∣ N) (s : ∀ k, Summable fun a => (φ a).seminorm k) : ∃ ψ, Sums φ N ψ :=
  ⟨⟨_, (hasLevel_tsum n l).isTest fun k => ⟨_, decays_tsum s k⟩⟩, n, l, s, fun x => ((s 0).of_norm_bounded fun a => (φ a).norm_le_seminorm 0 x).hasSum⟩

namespace Sums

theorem seminorm_le (h : Sums φ N ψ) (k) : ψ.seminorm k ≤ ∑' a, (φ a).seminorm k := Decays.le (h.coe_eq ▸ decays_tsum h.summable k)

omit [CompleteSpace E] in
theorem tail (h : Sums φ N ψ) (s : Finset α) : Sums (fun a : {a // a ∉ s} => φ a) N (ψ - ∑ a ∈ s, φ a) :=
  ⟨h.ne_zero, (h.level ·), fun k => (h.summable k).subtype _, fun x => by simpa using s.hasSum_iff_compl.1 (h.hasSum x)⟩

theorem tendsto (h : Sums φ N ψ) (k) : Tendsto (fun s : Finset α => (ψ - ∑ a ∈ s, φ a).seminorm k) atTop (𝓝 0) :=
  squeeze_zero (fun _ => seminorm_nonneg ..) (fun s => (h.tail s).seminorm_le k) (tendsto_tsum_compl_atTop_zero fun a => (φ a).seminorm k)

theorem tendsto_gauge (h : Sums φ N ψ) (k) : Tendsto (fun s : Finset α => (ψ - ∑ a ∈ s, φ a).gauge k) atTop (𝓝 0) :=
  squeeze_zero (fun _ => Test.gauge_nonneg ..) (fun s => gauge_le (h.tail s).level_dvd h.ne_zero le_rfl) (by simpa using (h.tendsto k).const_mul ((N : ℝ) ^ k))

theorem apply (h : Sums φ N ψ) {H : Type} [FunLike H (Test ι E) F] [AddMonoidHomClass H (Test ι E) F] {T : H} (b : BoundedAt T N) :
    HasSum (fun a => T (φ a)) (T ψ) := by
  obtain ⟨k, C, b⟩ := b
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) (mul_zero C ▸ (h.tendsto k).const_mul C))
  rw [norm_sub_rev, ← map_sum, ← map_sub]; exact b _ (h.tail s).level_dvd

end Sums

end Test

end Grand
