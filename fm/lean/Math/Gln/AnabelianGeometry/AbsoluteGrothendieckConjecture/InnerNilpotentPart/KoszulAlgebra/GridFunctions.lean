import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AnalyticStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Contraction.AugmentationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.FourierInversion

namespace AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
open AbsoluteGrothendieck.SenOperatorDepthTwo.K AbsoluteGrothendieck.SenOperatorDepthTwo.E
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h k : ℕ}

def gridMonomial (ζ : Fin h → ℂ_[p]) (a : Fin h → ZMod (p ^ k)) : ℂ_[p] := ∏ m, ζ m ^ (a m).val

def hasBoundedGridCoeffs (k : ℕ) (B : ℝ) (f : (Fin h → ℂ_[p]) → ℂ_[p]) : Prop :=
  ∃ c : (Fin h → ZMod (p ^ k)) → ℂ_[p], (∀ a, ‖c a‖ ≤ B) ∧ ∀ ζ : Fin h → ℂ_[p], IsTorsionGridPoint p k ζ → f ζ = groupRingEvalAtRoots p c ζ

theorem gridMonomial_add {ζ : Fin h → ℂ_[p]} (hζ : IsTorsionGridPoint p k ζ) (a b : Fin h → ZMod (p ^ k)) :
    gridMonomial ζ (a + b) = gridMonomial ζ a * gridMonomial ζ b := by
  unfold gridMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [Pi.add_apply, ZMod.val_add, ← pow_eq_pow_mod _ (hζ m), pow_add]

theorem gridMonomial_zero (ζ : Fin h → ℂ_[p]) : gridMonomial ζ (0 : Fin h → ZMod (p ^ k)) = 1 := by
  simp [gridMonomial]

theorem gridMonomial_single {ζ : Fin h → ℂ_[p]} (hζ : IsTorsionGridPoint p k ζ) (m : Fin h) (j : ℕ) :
    gridMonomial ζ (Pi.single m (j : ZMod (p ^ k)) : Fin h → ZMod (p ^ k)) = ζ m ^ j := by
  unfold gridMonomial
  rw [Finset.prod_eq_single m]
  · rw [Pi.single_eq_same, ZMod.val_natCast, ← pow_eq_pow_mod _ (hζ m)]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl]; simp
  · intro h0; exact absurd (Finset.mem_univ m) h0

theorem mon_update (ζ : Fin h → ℂ_[p]) (m : Fin h) (u : ℂ_[p]) (a : Fin h → ZMod (p ^ k)) :
    gridMonomial (Function.update ζ m u) a = u ^ (a m).val * gridMonomial ζ (Function.update a m 0) := by
  unfold gridMonomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m), ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
  simp only [Function.update_self, ZMod.val_zero, pow_zero, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl), Function.update_of_ne (Finset.ne_of_mem_erase hl)]

theorem isTorsionGridPoint_update {ζ : Fin h → ℂ_[p]} (hζ : IsTorsionGridPoint p k ζ) (m : Fin h) {u : ℂ_[p]} (hu : u ^ p ^ k = 1) :
    IsTorsionGridPoint p k (Function.update ζ m u) := by
  intro l
  by_cases hl : l = m
  · subst hl; rw [Function.update_self]; exact hu
  · rw [Function.update_of_ne hl]; exact hζ l

theorem rep_ev {B : ℝ} {c : (Fin h → ZMod (p ^ k)) → ℂ_[p]} (hc : ∀ a, ‖c a‖ ≤ B) :
    hasBoundedGridCoeffs k B (groupRingEvalAtRoots p c) := ⟨c, hc, fun _ _ => rfl⟩

theorem rep_nonneg {B : ℝ} {f : (Fin h → ℂ_[p]) → ℂ_[p]} (hf : hasBoundedGridCoeffs k B f) : 0 ≤ B := by
  obtain ⟨c, hc, -⟩ := hf
  exact (norm_nonneg _).trans (hc 0)

theorem hasBoundedGridCoeffs_congr {B B' : ℝ} {f g : (Fin h → ℂ_[p]) → ℂ_[p]} (hf : hasBoundedGridCoeffs k B f) (hB : B ≤ B')
    (hg : ∀ ζ, IsTorsionGridPoint p k ζ → g ζ = f ζ) : hasBoundedGridCoeffs k B' g := by
  obtain ⟨c, hc, e⟩ := hf
  exact ⟨c, fun a => (hc a).trans hB, fun ζ hζ => (hg ζ hζ).trans (e ζ hζ)⟩

theorem hasBoundedGridCoeffs_sum {ι : Type} (s : Finset ι) {B : ℝ} (hB : 0 ≤ B) {f : ι → (Fin h → ℂ_[p]) → ℂ_[p]}
    (hf : ∀ i, hasBoundedGridCoeffs k B (f i)) : hasBoundedGridCoeffs k B (fun ζ => ∑ i ∈ s, f i ζ) := by
  choose c hc e using hf
  refine ⟨fun a => ∑ i ∈ s, c i a, fun a =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun i _ => hc i a, fun ζ hζ => ?_⟩
  simp only [e _ ζ hζ, groupRingEvalAtRoots, Finset.sum_mul]
  exact Finset.sum_comm

theorem hasBoundedGridCoeffs_const_mul {B : ℝ} {f : (Fin h → ℂ_[p]) → ℂ_[p]} (hf : hasBoundedGridCoeffs k B f) (x : ℂ_[p]) :
    hasBoundedGridCoeffs k (‖x‖ * B) (fun ζ => x * f ζ) := by
  obtain ⟨c, hc, e⟩ := hf
  refine ⟨fun a => x * c a, fun a => ?_, fun ζ hζ => ?_⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hc a) (norm_nonneg _)
  · simp only [e ζ hζ, groupRingEvalAtRoots, Finset.mul_sum, mul_assoc]

theorem hasBoundedGridCoeffs_add {B : ℝ} {f g : (Fin h → ℂ_[p]) → ℂ_[p]} (hf : hasBoundedGridCoeffs k B f) (hg : hasBoundedGridCoeffs k B g) :
    hasBoundedGridCoeffs k B (fun ζ => f ζ + g ζ) := by
  obtain ⟨c, hc, e⟩ := hf
  obtain ⟨d, hd, e'⟩ := hg
  refine ⟨fun a => c a + d a, fun a => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc a) (hd a)),
    fun ζ hζ => ?_⟩
  simp only [e ζ hζ, e' ζ hζ, groupRingEvalAtRoots, add_mul, Finset.sum_add_distrib]

theorem hasBoundedGridCoeffs_sub {B : ℝ} {f g : (Fin h → ℂ_[p]) → ℂ_[p]} (hf : hasBoundedGridCoeffs k B f) (hg : hasBoundedGridCoeffs k B g) :
    hasBoundedGridCoeffs k B (fun ζ => f ζ - g ζ) :=
  hasBoundedGridCoeffs_congr (hasBoundedGridCoeffs_add hf (hasBoundedGridCoeffs_congr (hasBoundedGridCoeffs_const_mul hg (-1)) (by simp) fun _ _ => rfl)) le_rfl
    fun ζ _ => by ring

theorem hasBoundedGridCoeffs_gridMonomial_mul {B : ℝ} {f : (Fin h → ℂ_[p]) → ℂ_[p]} (hf : hasBoundedGridCoeffs k B f) (t : Fin h → ZMod (p ^ k)) :
    hasBoundedGridCoeffs k B (fun ζ => gridMonomial ζ t * f ζ) := by
  obtain ⟨c, hc, e⟩ := hf
  refine ⟨fun a => c (a - t), fun a => hc _, fun ζ hζ => ?_⟩
  simp only [e ζ hζ, groupRingEvalAtRoots, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun a => ?_
  have := gridMonomial_add hζ a t
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  unfold gridMonomial at this ⊢
  rw [this]; ring

theorem hasBoundedGridCoeffs_pow_mul {B : ℝ} {f : (Fin h → ℂ_[p]) → ℂ_[p]} (hf : hasBoundedGridCoeffs k B f) (m : Fin h) (j : ℕ) :
    hasBoundedGridCoeffs k B (fun ζ => ζ m ^ j * f ζ) :=
  hasBoundedGridCoeffs_congr (hasBoundedGridCoeffs_gridMonomial_mul hf (Pi.single m (j : ZMod (p ^ k)))) le_rfl fun ζ hζ => by
    rw [gridMonomial_single hζ]

theorem hasBoundedGridCoeffs_sub_one_mul {B : ℝ} {f : (Fin h → ℂ_[p]) → ℂ_[p]} (hf : hasBoundedGridCoeffs k B f) (m : Fin h) :
    hasBoundedGridCoeffs k B (fun ζ => (ζ m - 1) * f ζ) :=
  hasBoundedGridCoeffs_congr (hasBoundedGridCoeffs_sub (hasBoundedGridCoeffs_pow_mul hf m 1) hf) le_rfl fun ζ _ => by ring

theorem hasBoundedGridCoeffs_const (x : ℂ_[p]) : hasBoundedGridCoeffs k ‖x‖ (fun _ : Fin h → ℂ_[p] => x) := by
  classical
  refine ⟨fun a => if a = 0 then x else 0, fun a => ?_, fun ζ _ => ?_⟩
  · dsimp only; split_ifs <;> simp
  · simp [groupRingEvalAtRoots]

end
end AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
