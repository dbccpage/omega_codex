import Gln.GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Basic

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Petridis Grand Grand.Count Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {𝒰 : Ultrafilter I} {N M T V C : I → Sys Ω} {κ κ' : I → ℝ} {Λ K L b c u v v' : ℝ}

namespace HasFewFunctionsInMean

theorem nonneg (h : HasFewFunctionsInMean k 𝒰 N κ v) : 0 ≤ v := by simpa using h 0 le_rfl
theorem mono (h : HasFewFunctionsInMean k 𝒰 N κ v) (l : v ≤ v') : HasFewFunctionsInMean k 𝒰 N κ v' := fun Λ z => (h Λ z).trans l
theorem congr (h : HasFewFunctionsInMean k 𝒰 N κ v) (e : N = M) : HasFewFunctionsInMean k 𝒰 M κ v := e ▸ h

theorem under (h : HasFewFunctionsInMean k 𝒰 M κ v) (u : Under k 𝒰 N M) (p : ∀ n, 0 < κ n) (x : Systems k 𝒰 N := by by_systems) (y : Systems k 𝒰 M := by by_systems) :
    HasFewFunctionsInMean k 𝒰 N κ v := fun Λ l => (u.hullIn_le x y p l).trans (h Λ l)

theorem left [Complete Ω] (h : HasFewFunctionsInMean k 𝒰 (N * M) κ v) (r : k.Rich) (p : ∀ n, 0 < κ n) (x : Systems k 𝒰 N := by by_systems) (y : Systems k 𝒰 M := by by_systems) :
    HasFewFunctionsInMean k 𝒰 N κ v := h.under (.self_mul r x y) p

theorem part [Complete Ω] (h : HasFewFunctionsInMean k 𝒰 (M * C) κ v) (z : 0 < c) (s : ∀ᶠ n in 𝒰, (N n).IsSub k (M n) ∧ c * (M n).rank ≤ (N n).rank) (p : ∀ n, 0 < κ n)
    (x : Systems k 𝒰 M := by by_systems) (y : Systems k 𝒰 C := by by_systems) : HasFewFunctionsInMean k 𝒰 (N * C) κ (v / c) := fun Λ l => by
  have := hullIn_sub_le (K := N * C) (x.mul y) p z ((s.and y).mono fun n h => ⟨h.1.1.mul_right h.2.source, by
    simp only [Pi.mul_apply, Sys.rank_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h.1.2 h.2.pos.le⟩) le_rfl l
  simp only [hullIn_zero, sub_zero] at this
  exact (le_div_iff₀' z).2 (this.trans (h Λ l))

end HasFewFunctionsInMean

def meanIn (k : SubField Ω) (𝒰 : Ultrafilter I) (N : I → Sys Ω) (κ : I → ℝ) : ℝ := ⨆ Λ : NNReal, hullIn k 𝒰 N κ Λ

theorem HasFewFunctionsInMean.mean_le (h : HasFewFunctionsInMean k 𝒰 N κ v) : meanIn k 𝒰 N κ ≤ v := ciSup_le fun Λ => h Λ Λ.2

theorem HasFewFunctionsInMean.mean (h : HasFewFunctionsInMean k 𝒰 N κ v) : HasFewFunctionsInMean k 𝒰 N κ (meanIn k 𝒰 N κ) := fun Λ l =>
  le_ciSup (f := fun Λ : NNReal => hullIn k 𝒰 N κ Λ) ⟨v, Set.forall_mem_range.2 fun Λ : NNReal => h Λ Λ.2⟩ ⟨Λ, l⟩

variable [Complete Ω]

theorem exists_petridis {T V : Sys Ω} (r : k.Rich) (t : T.Over k ⊤) (v : V.Over k ⊤) (l : 0 < L) (p : 0 < K) : ∃ X : Sys Ω, X.IsSub k T ∧
    (∀ u ≥ 0, T.rank * (T.hull k u - (T * V).hull k L / K) ≤ u * X.rank) ∧ ∀ M : Sys Ω, M.Over k ⊤ → ∀ Λ ≥ 0,
      X.rank * (V * M).hull k (K * Λ) ≤ X.rank * (K * (X * M).hull k Λ) + T.rank * (K * Λ * ((T * V).hull k L / L)) := by
  have t0 := t.pos
  have v0 := v.pos
  obtain ⟨J, ζ, j, ⟨z, -⟩, e, c, -⟩ := exists_minimiser (t.mul v) l.le
  obtain ⟨X, X', x, -, h, -, le⟩ := exists_tame r t v j (K * V.rank) (K * V.rank)
  have small : ζ ≤ (T * V).hull k L / L := (le_div_iff₀' l).2 <| sub_nonneg.1 <|
    nonneg_of_mul_nonneg_left (c ▸ sub_nonneg.2 j.size_le) (t.mul v).pos
  rw [c, Sys.rank_mul] at le
  refine ⟨X, x, fun u u0 => ?_, fun M m Λ (l' : 0 ≤ Λ) => ?_⟩
  · have cost := x.cost_raw_le_size_sub_add_mul_rank u0
    rw [t.raw_eq_rank_mul_hull] at cost
    refine le_of_mul_le_mul_right ?_ (mul_pos p v0)
    have : (T * V).hull k L / K * K = (T * V).hull k L := by field_simp
    linear_combination K * V.rank * cost + le + L * T.rank * V.rank * z - T.rank * V.rank * this
  obtain x0 | x0 := X.rank_nonneg.eq_or_lt
  · have := z.trans small
    simp only [← x0, zero_mul]; positivity
  have o := x.over t x0
  have m0 := m.pos
  obtain ⟨Y, σ, y, ⟨s, -⟩, e', c', -⟩ := exists_minimiser (o.mul m) l'
  have a := h M Y m y (K * Λ) (by positivity)
  have b := Sys.hull_le (Λ := K * Λ) (Sys.source_mem_mul y.source v.source) (by positivity)
  have d := hull_le_mul_left (Λ := K * Λ) r (v.mul m) o (by positivity)
  rw [show X * (V * M) = X * M * V by ac_rfl] at d
  simp only [c', Sys.rank_mul, e, e'] at a
  refine le_of_mul_le_mul_right ?_ (mul_pos m0 v0)
  linear_combination a + σ * X.rank * M.rank * V.rank * b + X.rank * M.rank * V.rank * d + K * Λ * T.rank * V.rank * M.rank * small

theorem HasFewFunctionsInMean.petridis (h : HasFewFunctionsInMean k 𝒰 (T * V) κ v) (r : k.Rich) (p : ∀ n, 0 < κ n) (p' : ∀ n, 0 < κ' n) (K0 : 0 < K) (u0 : 0 < u) (c0 : 0 < c)
    (big : v / K + u * c < hullIn k 𝒰 T κ u) (part : ∀ X : I → Sys Ω, (∀ᶠ n in 𝒰, (X n).IsSub k (T n) ∧ c * (T n).rank ≤ (X n).rank) → HasFewFunctionsInMean k 𝒰 (X * C) κ' b)
    (t : Systems k 𝒰 T := by by_systems) (x : Systems k 𝒰 V := by by_systems) (y : Systems k 𝒰 C := by by_systems) : HasFewFunctionsInMean k 𝒰 (V * C) κ' (K * b) := by
  intro Λ l
  obtain ⟨Λ, rfl⟩ : ∃ x, Λ = K * x := ⟨Λ / K, by field_simp⟩
  replace l : 0 ≤ Λ := nonneg_of_mul_nonneg_right l K0
  have lim : Tendsto (fun L : ℝ => K * b + K * Λ * ((v + 1) / L) / c) atTop (𝓝 (K * b)) := by
    simpa using ((((tendsto_const_nhds (x := v + 1)).div_atTop tendsto_id).const_mul (K * Λ)).div_const c).const_add (K * b)
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun L L0 => ?_)
  obtain ⟨X, e⟩ := Filter.skolem.1 ((t.and x).mono fun n h => exists_petridis r h.1 h.2 (mul_pos L0 (p n)) K0)
  have sub : ∀ᶠ n in 𝒰, (X n).IsSub k (T n) ∧ c * (T n).rank ≤ (X n).rank := by
    filter_upwards [e, t, ((tendsto_hullIn t p u0.le).sub ((tendsto_hullIn (t.mul x) p L0.le).div_const K)).eventually_const_le
      (show u * c < _ by grw [h L L0.le]; linarith)] with n e t l
    have := p n
    have := t.pos
    refine ⟨e.1, le_of_mul_le_mul_left (le_trans ?_ (e.2.1 (u * κ n) (by positivity))) (by positivity)⟩
    calc _ = (T n).rank * κ n * (u * c) := by ring
      _ ≤ _ := by grw [l]; exact le_of_eq (by simp only [Pi.mul_apply]; field_simp)
  have o : Systems k 𝒰 X := IsPart.systems ⟨c, c0, sub⟩ t
  grw [← part X sub Λ l]
  refine le_of_tendsto_of_tendsto (tendsto_hullIn (x.mul y) p' (by positivity)) (((tendsto_hullIn (o.mul y) p' l).const_mul K).add_const _) ?_
  filter_upwards [e, y, o, t, sub, eventually_hull_le (t.mul x) p L0.le ((h L L0.le).trans_lt (lt_add_one v))] with n e y o t sub few
  have := p n
  have := p' n
  have := h.nonneg
  have := t.pos
  have a := e.2.2 _ y (Λ * κ' n) (by positivity)
  rw [Pi.mul_apply] at few
  grw [few, (le_div_iff₀' c0).2 sub.2] at a
  rw [div_le_iff₀ (p' n), mul_assoc]
  exact le_of_mul_le_mul_left (a.trans_eq (by simp only [Pi.mul_apply]; field_simp)) o.pos

end FormsAsCovers.Powers
