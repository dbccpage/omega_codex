import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.ChangeOfRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.MacaulayBound

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory RamanujanBound RamanujanBound.Axes Finset FormsAsCovers.Language Transport Infinity.True.Inverse.Down
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R V : Type} [Ring R] [AddCommGroup V] [Module R V] [Module ℝ G] [BigLength R]
  {ρ : B →+* Module.End R V} {b n : ℕ} {N : G → Submodule R V} {Z : Submodule R V} {η : ℝ≥0} {a c : G}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

theorem macaulay (𝔸 : Axes 𝒜 r) {M : ℕ → Submodule R V} (spans : ∀ k, M (k + 1) = ⨆ i, (M k).map (ρ (𝔸.x i))) (n : ℕ) :
    (n + 1) * 𝔤 (M (n + 1)) ⊥ ≤ (n + (r + 1)) * 𝔤 (M n) ⊥ := by
  let U (μ : Fin (r + 1) → ℕ) := (M 0).map (ρ (∏ i, 𝔸.cen i ^ μ i).1)
  have next i μ : (U μ).map (ρ (𝔸.x i)) = U (μ + Pi.single i 1) := by
    have : ∏ j, 𝔸.cen j ^ (μ + Pi.single i 1 : _ → ℕ) j = 𝔸.cen i * ∏ j, 𝔸.cen j ^ μ j := by
      simp only [Pi.add_apply, pow_add, prod_mul_distrib]; simp [Pi.single_apply, mul_comm]
    unfold U; rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, this]; rfl
  have mem {k μ} (i : Fin (r + 1)) (m : μ ∈ Nat.antidiagonalTuple _ k) : μ + Pi.single i 1 ∈ Nat.antidiagonalTuple _ (k + 1) := by
    simpa [Nat.mem_antidiagonalTuple, sum_add_distrib] using m
  have full k : M k = (Nat.antidiagonalTuple _ k).sup U := by
    induction k with
    | zero => simp only [U, Nat.antidiagonalTuple_zero_right, sup_singleton, Pi.zero_apply, pow_zero, prod_const_one]; simp [Module.End.one_eq_id]
    | succ k ih =>
      rw [spans, ih]
      refine le_antisymm (iSup_le fun i => Submodule.map_le_iff_le_comap.2 (Finset.sup_le fun μ m =>
        Submodule.map_le_iff_le_comap.1 ((next ..).trans_le (le_sup (mem i m))))) (Finset.sup_le fun ν m => ?_)
      obtain ⟨i, -, z⟩ := exists_ne_zero_of_sum_ne_zero ((Nat.mem_antidiagonalTuple.1 m).trans_ne k.succ_ne_zero)
      obtain ⟨μ, rfl⟩ := le_iff_exists_add'.1 (show Pi.single i 1 ≤ ν from fun j => by rw [Pi.single_apply]; grind)
      exact next i μ ▸ le_iSup_of_le i (Submodule.map_mono (le_sup (by simpa [Nat.mem_antidiagonalTuple, sum_add_distrib] using m)))
  rw [full, full n, Robustness.Inner.gauge_sup_eq _ toLex, Robustness.Inner.gauge_sup_eq _ toLex, mul_sum, mul_sum]
  rw [sum_congr rfl fun ν m => by rw [← Nat.cast_add_one, ← congrArg Nat.cast (Nat.mem_antidiagonalTuple.1 m), Nat.cast_sum, sum_mul], sum_comm]
  simp only [Robustness.Inner.sum_tuples]
  refine sum_comm.trans_le (sum_le_sum fun μ m => ?_)
  rw [show (n + (r + 1) : ℝ≥0∞) = ∑ i, (μ i + 1 : ℝ≥0∞) by simp [sum_add_distrib, ← Nat.mem_antidiagonalTuple.1 m], sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_right ?_ _
  rw [← next, QuaternionForms.Gauge.map_left]
  refine (𝔤).anti_right (sup_le (Finset.sup_le fun ν k => Submodule.map_le_iff_le_comap.1 ?_) bot_le)
  exact le_sup_of_le_left ((next ..).trans_le (le_sup (mem_filter.2 ⟨mem i (mem_filter.1 k).1, add_lt_add_left (mem_filter.1 k).2 (toLex (Pi.single i 1))⟩)))

theorem gen_growth (A : Rich 𝔸) {θ : ℝ} (pos : 0 < θ) (small : 2 * r * θ ≤ 1) (above : a - c - 𝔸.h ∈ A.nef) :
    𝔤 (gen 𝒜 ρ Z c (a + θ • 𝔸.h)) ⊥ ≤ .ofReal (1 + 2 * r * θ) * 𝔤 (gen 𝒜 ρ Z c a) ⊥ := by
  obtain ⟨n, x, y⟩ : ∃ n : ℕ, n * (2 * θ) ≤ 1 ∧ 1 ≤ (n + 1) * (2 * θ) :=
    ⟨⌊1 / (2 * θ)⌋₊, (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity)), (div_le_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _).le⟩
  have nef := (IsAmple.polar (A := A)).nef
  have am : IsAmple A (θ • 𝔸.h) := ⟨θ, pos, by simp⟩
  have k := macaulay (ρ := ρ) am.axes (M := fun k => gen 𝒜 ρ Z c (a + ((k - n) * θ) • 𝔸.h)) (fun k => by
    rw [show a + ((↑(k + 1) - n) * θ) • 𝔸.h = a + ((k - n) * θ) • 𝔸.h + am.axes.h by rw [am.axes_h]; push_cast; module]
    refine (gen_spans A am.axes am.nef ?_).antisymm (iSup_le fun i => keeps_gen.map_le (by simpa using am.axes.mem i))
    convert add_mem above (A.nef.smul_mem (show 0 ≤ 1 + (k - n - r) * θ by nlinarith [k.cast_nonneg (α := ℝ)]) nef) using 1
    rw [am.axes_h]; module) n
  simp only [Nat.cast_succ, add_sub_cancel_left, one_mul, sub_self, zero_mul, zero_smul, add_zero] at k
  refine (ENNReal.mul_le_mul_iff_right (a := n + 1) (by simp) (by simp)).1 (k.trans ?_)
  rw [← mul_assoc]; gcongr
  simpa (disch := positivity) only [ENNReal.ofReal_mul (p := n + 1), ENNReal.ofReal_add (p := (_ : ℕ)), ENNReal.ofReal_natCast, ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (show (n + (r + 1) : ℝ) ≤ (n + 1) * (1 + 2 * r * θ) by nlinarith [r.cast_nonneg (α := ℝ)])

theorem IsNearlyRegularLattice.spans (h : IsNearlyRegularLattice 𝔸 ρ b N η) (k : Keeps 𝒜 ρ N) (p : r ≤ n) (l : n < b) : 𝔤 (N ((n + 1) • 𝔸.h)) (⨆ i, (N (n • 𝔸.h)).map (ρ (𝔸.x i))) ≤ η := by
  have keeps := k.toSpace 𝔸
  have x (i a) := keeps.map_le (a := a) (b := a + 1) (x := .X i) (by simpa using! (space r).mem i)
  let M (a : ℤ) := if a = n + 1 then ⨆ i, (N (𝔸.toSpace.deg n)).map (ρ (𝔸.toSpace.ring (.X i))) else N (𝔸.toSpace.deg a)
  have le : M ≤ N ∘ 𝔸.toSpace.deg := fun a => by unfold M; split; exacts [‹a = _› ▸ iSup_le (x · n), le_rfl]
  have sub : Keeps (spaceDeg r) (ρ.comp 𝔸.toSpace.ring) M := .of_vars fun i a => (Submodule.map_mono (le a)).trans <| by
    unfold M; split; exacts [add_right_cancel ‹a + 1 = _› ▸ le_iSup_of_le i le_rfl, x i a]
  obtain ⟨C, t, e⟩ := sub.exists_quot keeps le
  have := (kl_ext t (all (plain r)) (n + 1) 0).2.1
  rw [kl_low fun b l j => by simp [rl_one_obj_eq_ite, e, M, l.ne], kl_one (j := 0 + 1) (by simp), add_zero, rl_one_obj_eq_ite] at this
  refine le_trans (le_of_eq ?_) (this.trans ((le_total _).trans (keeps.koszulIrregularity_eq_total.ge.trans (h.flaw _ (by lia) (by lia)))))
  simp only [e, M, ite_true, Function.comp_apply, ← Nat.cast_add_one, deg_nat, show ∀ i, 𝔸.toSpace.ring (.X i) = 𝔸.x i from 𝔸.toSpace.ring_x]

theorem IsNearlyRegularLattice.gen (h : IsNearlyRegularLattice 𝔸 ρ b N η) (k : Keeps 𝒜 ρ N) (l : n + r ≤ b) : 𝔤 (N (n • 𝔸.h + r • 𝔸.h)) (gen 𝒜 ρ (N (r • 𝔸.h)) 0 (n • 𝔸.h)) ≤ (r + 2) ^ n * η :=
  gauge_spans (M := fun n => N (n • 𝔸.h + r • 𝔸.h)) (N := fun n => PartialClassEmbedding.gen 𝒜 ρ (N (r • 𝔸.h)) 0 (n • 𝔸.h)) (ρ <| 𝔸.x ·)
    (((𝔤).eq_zero fun v m => by simpa using mem_gen (𝒜 := 𝒜) (ρ := ρ) (a := 0) (c := 0) (x := 1) (by simpa using SetLike.one_mem_graded 𝒜) m).trans_le bot_le)
    (fun n i => keeps_gen.map_le (by simpa [add_smul] using 𝔸.mem i)) fun j o => by
      simpa only [← add_smul, add_right_comm j r] using h.spans (n := j + r) k (by lia) (by lia)

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
