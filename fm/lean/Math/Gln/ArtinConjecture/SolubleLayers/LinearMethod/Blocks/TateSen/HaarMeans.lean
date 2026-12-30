import Mathlib
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk
open scoped Classical
variable {G B B' M M' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [NormedCommRing B] [NormedCommRing B']

structure Haar (σ : G → B → B) (c : ℝ) where
  V : ℕ → Subgroup G
  [fin : ∀ k, Fintype (G ⧸ V k)]
  le : ∀ k, V (k + 1) ≤ V k
  small : ∀ s ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, (V k : Set G) ⊆ s
  y : ∀ k, G ⧸ V k → B
  norm_le : ∀ k q, ‖y k q‖ ≤ c
  act : ∀ k (g : G) q, y k (g • q) = σ g (y k q)
  fibre : ∀ k q, ∑ r with Subgroup.quotientMapOfLE (le k) r = q, y (k + 1) r = y k q
  sum_zero : ∑ q, y 0 q = 1

attribute [instance] Haar.fin

namespace Haar
variable {σ : G → B → B} {c : ℝ} (μ : Haar σ c)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem map_smul_quot {V W : Subgroup G} (h : W ≤ V) (g : G) (r : G ⧸ W) :
    Subgroup.quotientMapOfLE h (g • r) = g • Subgroup.quotientMapOfLE h r := QuotientGroup.induction_on r fun _ => rfl

theorem nonempty (U : ℕ → Subgroup G) (op : ∀ k, IsOpen (U k : Set G)) (tr : ∀ g, (∀ k, g ∈ U k) → g = 1) (n1 : ‖(1 : B)‖ ≤ 1)
    (one : ∀ g, σ g 1 = 1) (mul : ∀ g a b, σ g (a * b) = σ g a * σ g b)
    (step : ∀ (V W : Subgroup G) [Fintype (G ⧸ W)] (h : W ≤ V), IsOpen (W : Set G) → ∀ c : ℝ, 1 < c → ∃ z : G ⧸ W → B, (∀ r, ‖z r‖ ≤ c) ∧
      (∀ (g : G) r, z (g • r) = σ g (z r)) ∧ ∀ q, ∑ r with Subgroup.quotientMapOfLE h r = q, z r = 1) (c1 : 1 < c) : Nonempty (Haar σ c) := by
  obtain ⟨V, V0, Vs⟩ : ∃ V : ℕ → Subgroup G, V 0 = ⊤ ∧ ∀ k, V (k + 1) = V k ⊓ U k :=
    ⟨@Nat.rec (fun _ => Subgroup G) ⊤ fun k V => V ⊓ U k, rfl, fun _ => rfl⟩
  have le (k : ℕ) : V (k + 1) ≤ V k := (Vs k).trans_le inf_le_left
  have o (k : ℕ) : IsOpen (V k : Set G) := by
    induction k with
    | zero => rw [V0]; exact isOpen_univ
    | succ k ih => rw [Vs]; exact ih.inter (op k)
  have fin (k : ℕ) : Fintype (G ⧸ V k) := @Fintype.ofFinite _ ((V k).quotient_finite_of_isOpen (o k))
  obtain ⟨d, d1, d2, -⟩ := exists_seq_strictMono_tendsto' c1
  have d0 (k) := one_pos.trans (d2 k).1
  choose z z1 z2 z3 using fun k : ℕ => step (V k) (V (k + 1)) (le k) (o (k + 1)) _ ((one_lt_div (d0 k)).2 (d1 k.lt_succ_self))
  obtain ⟨y, y0, ys⟩ : ∃ y : ∀ k, G ⧸ V k → B, (∀ q, y 0 q = 1) ∧ ∀ k r, y (k + 1) r = z k r * y k (Subgroup.quotientMapOfLE (le k) r) :=
    ⟨fun k => k.rec 1 fun k y r => z k r * y (Subgroup.quotientMapOfLE (le k) r), fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨V, le, fun s hs => ?_, y, fun k q => le_trans ?_ (d2 k).2.le, fun k g q => ?_, fun k q => ?_, ?_⟩
  · have a : Antitone fun k => SetLike.coe (B := G) (V k) := antitone_nat_of_succ_le le
    obtain ⟨k, hk⟩ := exists_subset_nhds_of_compactSpace (U := s) a.directed_ge (fun k => (V k).isClosed_of_isOpen (o k)) <| mem_nhdsSet_iff_forall.2 fun g hg => by
      rwa [tr g fun k => ((Vs k).le (Set.mem_iInter.1 hg (k + 1))).2]
    exact (eventually_ge_atTop k).mono fun _ h => (a h).trans hk
  · induction k with
    | zero => rw [y0]; exact n1.trans (d2 0).1.le
    | succ k ih => rw [ys]; exact (norm_mul_le_of_le (z1 k q) (ih _)).trans_eq (div_mul_cancel₀ _ (d0 k).ne')
  · induction k with
    | zero => rw [y0, y0, one]
    | succ k ih => rw [ys, ys, z2, map_smul_quot, ih, mul]
  · rw [← one_mul (y k q), ← z3 k q, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r hr => by rw [ys, (Finset.mem_filter.1 hr).2]
  · have : Subsingleton (G ⧸ V 0) := by rw [V0]; exact QuotientGroup.subsingleton_quotient_top
    rw [Fintype.sum_subsingleton _ ((1 : G) : G ⧸ V 0), y0]

theorem sum_one (k : ℕ) : ∑ q, μ.y k q = 1 := by
  induction k with
  | zero => exact μ.sum_zero
  | succ k ih => rw [← ih, ← Finset.sum_fiberwise _ (Subgroup.quotientMapOfLE (μ.le k))]; simp only [μ.fibre]

def map {σ' : G → B' → B'} (f : B →+* B') (b : ∀ x, ‖f x‖ ≤ ‖x‖) (e : ∀ g x, f (σ g x) = σ' g (f x)) : Haar σ' c where
  __ := μ
  y k q := f (μ.y k q)
  norm_le k q := (b _).trans (μ.norm_le k q)
  act k g q := by rw [μ.act, e]
  fibre k q := by rw [← map_sum, μ.fibre]
  sum_zero := by rw [← map_sum, μ.sum_zero, map_one]

include μ in
theorem nonneg : 0 ≤ c := (norm_nonneg _).trans (μ.norm_le 0 (1 : G))

variable [NormedAddCommGroup M] [IsUltrametricDist M] [CompleteSpace M] [Module B M] [IsBoundedSMul B M] {F F' : G → M}

theorem sum_le (k : ℕ) {f : G ⧸ μ.V k → M} {e : ℝ} (h : ∀ q, ‖f q‖ ≤ e) : ‖∑ q, μ.y k q • f q‖ ≤ c * e :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun q _ =>
    (norm_smul_le _ _).trans (mul_le_mul (μ.norm_le k q) (h q) (norm_nonneg _) μ.nonneg)

theorem tendsto_diff (hF : Continuous F) (l : ℕ → ℕ) (s t : ∀ k, G ⧸ μ.V (l k) → G) (h : ∀ k q, (s k q : G ⧸ μ.V k) = t k q) :
    Tendsto (fun k => ∑ q, μ.y _ q • F (t k q) - ∑ q, μ.y _ q • F (s k q)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε e0 => ?_
  obtain ⟨e, e0, he⟩ := exists_pos_mul_lt e0 c
  have : ∀ᶠ v in 𝓝 (1 : G), ∀ g ∈ Set.univ, ‖F (g * v) - F g‖ < e := isCompact_univ.eventually_forall_of_forall_eventually fun g _ =>
    (isOpen_lt (f := fun z : G × G => ‖F (z.2 * z.1) - F z.2‖) (by fun_prop) continuous_const).mem_nhds (by simpa)
  filter_upwards [μ.small _ this] with k hk
  simp only [dist_zero_right, ← Finset.sum_sub_distrib, ← smul_sub]
  exact (μ.sum_le _ fun q => by simpa using (hk (QuotientGroup.eq.1 (h k q)) (s k q) trivial).le).trans_lt he

def mean (F : G → M) : M := limUnder atTop fun k => ∑ q, μ.y k q • F q.out

theorem tendsto_mean (hF : Continuous F) : Tendsto (fun k => ∑ q, μ.y k q • F q.out) atTop (𝓝 (μ.mean F)) := by
  refine (NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero ((μ.tendsto_diff hF (· + 1)
    (fun k r => (Subgroup.quotientMapOfLE (μ.le k) r).out) (fun _ r => r.out) fun k r => ?_).congr fun k => ?_)).tendsto_limUnder
  · exact (QuotientGroup.out_eq' _).trans (congrArg (Subgroup.quotientMapOfLE (μ.le k)) (QuotientGroup.out_eq' r).symm)
  · rw [sub_right_inj, ← Finset.sum_fiberwise _ (Subgroup.quotientMapOfLE (μ.le k))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← μ.fibre k, Finset.sum_smul]
    exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2]

theorem norm_mean_le (hF : Continuous F) {e : ℝ} (h : ∀ g, ‖F g‖ ≤ e) : ‖μ.mean F‖ ≤ c * e :=
  le_of_tendsto' (μ.tendsto_mean hF).norm fun k => μ.sum_le k fun _ => h _

@[simp] theorem mean_const (m : M) : μ.mean (fun _ => m) = m :=
  tendsto_nhds_unique (μ.tendsto_mean continuous_const) (by simp [← Finset.sum_smul, sum_one])

theorem mean_add (hF : Continuous F) (hF' : Continuous F') : μ.mean (fun g => F g + F' g) = μ.mean F + μ.mean F' :=
  tendsto_nhds_unique (μ.tendsto_mean (by fun_prop)) (by
    simpa only [smul_add, Finset.sum_add_distrib] using (μ.tendsto_mean hF).add (μ.tendsto_mean hF'))

theorem norm_mean_sub_le (hF : Continuous F) {e : ℝ} {m : M} (h : ∀ g, ‖F g - m‖ ≤ e) : ‖μ.mean F - m‖ ≤ c * e := by
  simpa only [sub_eq_add_neg, μ.mean_add hF continuous_const, mean_const] using μ.norm_mean_le (F := fun g => F g - m) (by fun_prop) h

variable [NormedAddCommGroup M'] [IsUltrametricDist M'] [CompleteSpace M'] {𝓕 : Type} [FunLike 𝓕 M M'] [AddMonoidHomClass 𝓕 M M']

theorem mean_map [Module B' M'] [IsBoundedSMul B' M'] {σ' : G → B' → B'} (f : B →+* B') (b) (e : ∀ g x, f (σ g x) = σ' g (f x))
    (hF : Continuous F) (T : 𝓕) (hT : Continuous T) (l : ∀ (b : B) m, T (b • m) = f b • T m) :
    (μ.map f b e).mean (fun g => T (F g)) = T (μ.mean F) :=
  tendsto_nhds_unique (tendsto_mean _ (by fun_prop)) (((hT.tendsto _).comp (μ.tendsto_mean hF)).congr fun k => by
    simp only [Function.comp, map_sum, l]; rfl)

variable [Module B M'] [IsBoundedSMul B M']

theorem mean_linear (hF : Continuous F) (T : 𝓕) (hT : Continuous T) (l : ∀ (b : B) m, T (b • m) = b • T m) :
    μ.mean (fun g => T (F g)) = T (μ.mean F) := μ.mean_map (σ' := σ) (.id B) (fun _ => le_rfl) (fun _ _ => rfl) hF T hT l

theorem mean_act (hF : Continuous F) {F' : G → M'} (T : 𝓕) (hT : Continuous T) (h : G) (l : ∀ (b : B) m, T (b • m) = σ h b • T m)
    (e : ∀ g, F' (h * g) = T (F g)) : T (μ.mean F) = μ.mean F' := by
  have hF' : Continuous F' := Continuous.congr (f := fun g => T (F (h⁻¹ * g))) (by fun_prop) (by simp [← e])
  have := (μ.tendsto_diff hF' (fun k => k) (fun _ q => q.out) (fun _ q => h * (h⁻¹ • q).out) fun k q => by
    rw [← smul_eq_mul, MulAction.Quotient.mk_smul_out]; simp).add (μ.tendsto_mean hF')
  simp only [sub_add_cancel, zero_add] at this
  refine tendsto_nhds_unique (((hT.tendsto _).comp (μ.tendsto_mean hF)).congr fun k => ?_) this
  rw [Function.comp, map_sum]
  exact Fintype.sum_equiv (MulAction.toPerm h) _ _ fun q => by simp [l, e, μ.act]

variable {𝓔 : Type} [FunLike 𝓔 M M] [AddMonoidHomClass 𝓔 M M]

theorem cocycle (hF : Continuous F) (T : 𝓔) (hT : Continuous T) (h : G) (l : ∀ (b : B) m, T (b • m) = σ h b • T m)
    (e : ∀ g, F (h * g) = F h + T (F g)) : F h = μ.mean F - T (μ.mean F) := by
  rw [μ.mean_act hF (F' := fun g => F g + -F h) T hT h l (by simp [e]), μ.mean_add hF continuous_const, mean_const]; abel

end Haar
end ArtinSoluble.L.Blk
