import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.NoCommonZero
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.NarrowDenominator

noncomputable section

namespace FormsAsCovers.Summit.Model

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Tests RamanujanBound
open Free (Γ defect)
open scoped ENNReal

theorem exists_stage_unit {K E ι : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [Fintype ι] {d} (X : Variety K E d) {N Q} {z : ι → X.Lim}
    (central : ∀ i s, Commute (z i) s) (l : ∑ i, Rk ((X.Γ N).map (X.act (z i))) (X.Γ Q) < .ofReal (X.vol N)) : ∃ τ ∈ X.𝒜 N, IsUnit τ ∧ ∀ i, z i * τ ∈ X.𝒜 Q := by
  classical
  obtain ⟨ξ, ⟨m, k⟩, n⟩ := (X.Γ N ⊓ ⨅ i, (X.Γ Q).comap (X.act (z i))).ne_bot_iff.1 fun e => l.not_ge <| by
    rw [← X.Rk_Γ, ← e, Rk.self_inf]; simpa only [Rk.map_left] using Rk.iInf_le_sum ..
  obtain ⟨b, m, e, u⟩ := X.exists_isUnit (g := fun i (j : Option ι) => j.elim (z i) fun j => if j = i then -1 else 0) (p := (·.elim 1 fun _ => 0))
    (D := (·.elim N fun _ => Q)) (ξ := (·.elim ξ (z · • ξ))) (by rintro i (_ | j) s; exacts [central i s, by dsimp; split <;> simp]) (by rintro (_ | j) <;> simp)
    (by rintro (_ | j); exacts [m, (Submodule.mem_iInf _).1 k j]) (by simp) (by simpa)
  exact ⟨b none, m none, by simpa using u, fun i => (show z i * b none = b i by simpa [add_neg_eq_zero] using e i) ▸ m i⟩

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {D Q U : P → ℝ}

namespace Over
variable (Y : X.Over)

def Lowers (D Q U : P → ℝ) : Prop := ∃ g ∈ Y.secs U, IsUnit g ∧ ∀ ⦃R⦄, IsConvex R → ∀ s ∈ Y.secs (D + R), g * s ∈ Y.secs (Q + U + R)

variable {Y} in
theorem mem_of_coordinates {x} {s : Y.Ring} (h : Y.all.IsChart D x) (c : IsConvex D) (q : IsConvex Q) (m : ∀ i, x i * s ∈ Y.all.sec (Q + D)) : s ∈ Y.all.sec Q := by
  obtain ⟨b, k, e⟩ := koszul_of_isChart h q (c := Koszul.d x (Pi.single ∅ s)) (fun T => by
    rw [Koszul.d_apply]
    refine sum_mem fun i a => zsmul_mem ?_ _
    by_cases e : T.erase i = ∅
    · obtain rfl : T = {i} := by grind [Finset.erase_eq_empty_iff]
      simpa using! m i
    · simp [e]) (by simp)
  obtain ⟨z, n, u⟩ := Y.exists_central c
  have pow (j : ℕ) : z.1 ^ j ∈ Y.all.sec (0 + j • D) := by
    induction j with
    | zero => simpa using Y.all.one le_rfl
    | succ j i => rw [pow_succ, succ_nsmul, ← add_assoc]; exact Y.all.mul i n
  obtain ⟨a, -, sum⟩ := exists_sum_of_koszul (N := fun j => Y.all.sec (0 + j • D)) (pow _) fun _ => koszul_of_isChart h (Divisors.unit_mem (zero_mem _))
  have same (i) : x i * b ∅ = x i * s := by simpa [Koszul.d_apply, Koszul.sign, Subring.smul_def, Finset.filter_singleton] using congrFun e {i}
  simpa [(u.pow (d + 1)).mul_left_cancel (b := b ∅) (c := s) (by simp only [← sum, Finset.sum_mul, mul_assoc, same])] using k ∅

theorem lowers (c : IsConvex D) (q : IsConvex Q) (u : IsConvex U) (l : (d + 1) * (X.vol ((D + U) ⊔ (Q + U)) - X.vol (Q + U)) < X.vol U) : Y.Lowers D Q U := by
  have sum := Divisors.add_mem q u
  obtain ⟨⟨N, n⟩, V, v⟩ := And.intro (X.exists_near u) (X.exists_near sum)
  obtain ⟨x, chart, mem, -⟩ := Y.all.params c
  have z := sub_nonneg.2 (Free.vol_mono X sum (Divisors.sup_mem (Divisors.add_mem c u) sum) le_sup_right)
  have late := (tendsto_finsetSum .univ fun i _ => Free.tendsto_defect n v (x i).1 1).eventually_lt (ENNReal.tendsto_ofReal (Y.tower.tendsto n)) <| by
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => le_trans ?_ ((Free.defect_le (mem i) U (Q + U)).trans
      (Free.gap_le sum (Divisors.add_mem c u) (sub_add_cancel ..).ge))).trans_lt ?_
    · rw [map_one, Module.End.one_eq_id, Submodule.map_id]; rfl
    · rwa [← ENNReal.ofReal_nsmul, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), Finset.card_fin, nsmul_eq_mul, Nat.cast_succ]
  obtain ⟨τ, h⟩ : ∃ τ : Y.Ring, ∀ k, τ k ∈ (Y.variety k).𝒜 (N k) ∧ (∀ i, (x i).1 k * τ k ∈ (Y.variety k).𝒜 (V k)) ∧
      (∑ i, Rk (((Y.variety k).Γ (N k)).map ((Y.variety k).act ((x i).1 k))) ((Y.variety k).Γ (V k)) < .ofReal ((Y.variety k).vol (N k)) → IsUnit (τ k)) := by
    refine Classical.skolem (p := fun k τ => τ ∈ (Y.variety k).𝒜 _ ∧ (∀ i, (x i).1 k * τ ∈ (Y.variety k).𝒜 _) ∧ (_ → IsUnit τ)).1 fun k => (em _).elim (fun l => ?_)
      fun l => ⟨0, zero_mem _, by simp, (l · |>.elim)⟩
    exact (exists_stage_unit (Y.variety k) (fun i s => (congrFun (Subring.mem_center_iff.1 (x i).2 fun _ => s) k).symm) l).imp fun _ h => ⟨h.1, h.2.2, fun _ => h.2.1⟩
  refine ⟨Y.fn τ, ⟨τ, (Tower.mem_sec (T := Y.tower) n).2 (.of_mem (h · |>.1)), rfl⟩, isUnit_iff_rank.2 (tendsto_nhds_unique (UltraPower.tendsto_rank _ τ)
    (tendsto_const_nhds.congr' (late.mono fun k l => (isUnit_iff_rank.1 ((h k).2.2 (lt_of_le_of_lt ?_ l))).symm))), ?_⟩
  · exact Finset.sum_le_sum fun _ _ => Rk.anti_right (by rintro _ ⟨ξ, m, rfl⟩; simpa)
  rintro R r _ ⟨s, m, rfl⟩
  refine ⟨τ * s, mem_of_coordinates chart c (Divisors.add_mem sum r) fun i => ?_, map_mul Y.fn ..⟩
  rw [← mul_assoc, add_assoc _ R, add_comm R]
  exact Y.all.mul ((Tower.mem_sec (T := Y.tower) v).2 (.of_mem (h · |>.2.1 i))) m

theorem eventually_lowers (c : IsConvex D) (u : X.IsBig U) : ∃ δ > 0, ∀ ⦃D' Q⦄, IsConvex D' → IsConvex Q → (∀ p, |D' p - D p| ≤ δ * X.weak p) →
    (∀ p, |Q p - D p| ≤ δ * X.weak p) → ∀ t > (0 : ℝ), Y.Lowers (t • D') (t • Q) (t • U) := by
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt u.pos ((d + 1) * 2)
  obtain ⟨δ, z, near⟩ := X.vol_near (Divisors.add_mem c u.1) ε pos
  refine ⟨δ, z, fun D' Q e q a b t p => Y.lowers (Divisors.smul_mem p.le e) (Divisors.smul_mem p.le q) (u.smul p).1 ?_⟩
  have sum := Divisors.add_mem q u.1
  have sup := Divisors.sup_mem (Divisors.add_mem e u.1) sum
  have k := abs_le.1 (near _ sum (by simpa))
  have l := abs_le.1 (near _ sup fun p => by have := a p; have := b p; dsimp; grind)
  rw [← smul_add, ← smul_add, show t • (D' + U) ⊔ t • (Q + U) = t • ((D' + U) ⊔ (Q + U)) from funext fun _ => (mul_max_of_nonneg _ _ p.le).symm,
    X.vol_smul sup p.le, X.vol_smul sum p.le, X.vol_smul u.1 p.le, ← mul_sub, mul_left_comm]
  gcongr; nlinarith

theorem exists_lowers (c : IsConvex D) (u : X.IsBig U) : ∃ C > (0 : ℝ), ∀ t > (0 : ℝ), Y.Lowers (t • D) 0 ((C * t) • U) := by
  have zero : IsConvex (0 : P → ℝ) := Divisors.unit_mem (zero_mem _)
  obtain ⟨δ, pos, h⟩ := Y.eventually_lowers zero u
  obtain ⟨M, z, l⟩ := X.exists_le_weak c
  have r := div_pos pos z
  refine ⟨M / δ, by positivity, fun t p => ?_⟩
  convert h (Divisors.smul_mem r.le c) zero (fun p => ?_) (fun p => by simpa using (mul_pos pos (X.weak_pos p)).le) (M / δ * t) (by positivity) using 1
  · rw [smul_smul]; congr; field_simp
  · simp
  · dsimp; grw [sub_zero, abs_mul, abs_of_pos r, l]; field_simp; rfl

end Over

end FormsAsCovers.Summit.Model
