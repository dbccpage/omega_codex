import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPTreeDecomposition Filter
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def zmodPowLift (m : ℕ) (a : ZMod (p ^ m)) : ℤ_[p] := (a.val : ℤ_[p])

theorem toZModPow_zmodPowLift (m : ℕ) (a : ZMod (p ^ m)) : PadicInt.toZModPow m (zmodPowLift p m a) = a := by
  unfold zmodPowLift
  rw [map_natCast]
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact ZMod.natCast_zmod_val a

theorem norm_le_of_toZModPow_eq_zero (m : ℕ) (y : ℤ_[p]) (h : PadicInt.toZModPow m y = 0) :
    ‖y‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]
  exact h

theorem toZModPow_eq_zero_of_norm_le₂ (m : ℕ) (y : ℤ_[p]) (h : ‖y‖ ≤ (p : ℝ) ^ (-(m : ℤ))) :
    PadicInt.toZModPow m y = 0 := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow] at h
  exact h

theorem norm_zmodPowLift_eq_one (m : ℕ) (a : ZMod (p ^ m)) (h : ((a.val : ℕ) : ZMod p) ≠ 0) :
    ‖zmodPowLift p m a‖ = 1 := by
  unfold zmodPowLift
  rw [PadicInt.norm_natCast_eq_one_iff, (Fact.out : p.Prime).coprime_iff_not_dvd]
  intro hd
  exact h ((ZMod.natCast_eq_zero_iff _ _).2 hd)

theorem tendsto_zpow_neg_of_strictMono (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    Tendsto (fun n => (p : ℝ) ^ (-((φ n + 1 : ℕ) : ℤ))) atTop (nhds 0) := by
  have e : ∀ k : ℕ, (p : ℝ) ^ (-(k : ℤ)) = ((p : ℝ)⁻¹) ^ k := fun k => by
    rw [zpow_neg, zpow_natCast, inv_pow]
  simp only [e]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hpos : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hpos hlt).comp
    (tendsto_atTop_mono (fun n => Nat.le_succ _) hφ.tendsto_atTop)

theorem lim_padic {ι : Type} [Fintype ι] (u : ∀ m : ℕ, ι → ZMod (p ^ m))
    (hu : ∀ m, 1 ≤ m → ∀ i, (((u m i).val : ℕ) : ZMod p) ≠ 0) :
    ∃ ε : ι → ℤ_[p]ˣ, ∀ x : ι → ℤ_[p],
      (∀ m, 1 ≤ m → ∑ i, u m i * PadicInt.toZModPow m (x i) = 0) →
        ∑ i, (ε i : ℤ_[p]) * x i = 0 := by
  classical
  let v : ℕ → ι → ℤ_[p] := fun n i => zmodPowLift p (n + 1) (u (n + 1) i)
  obtain ⟨a, -, φ, hφ, ha⟩ := isCompact_univ.tendsto_subseq (x := v) (fun n => Set.mem_univ _)
  have hai : ∀ i, Tendsto (fun n => v (φ n) i) atTop (nhds (a i)) := fun i =>
    (tendsto_pi_nhds.1 ha) i
  have hnorm : ∀ i, ‖a i‖ = 1 := by
    intro i
    have h1 := (hai i).norm
    have h2 : (fun n => ‖v (φ n) i‖) = fun _ => (1 : ℝ) :=
      funext fun n => norm_zmodPowLift_eq_one p _ _ (hu _ (Nat.le_add_left 1 _) i)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  refine ⟨fun i => (PadicInt.isUnit_iff.2 (hnorm i)).unit, fun x hx => ?_⟩
  have hs : Tendsto (fun n => ∑ i, v (φ n) i * x i) atTop (nhds (∑ i, a i * x i)) :=
    tendsto_finset_sum _ fun i _ => (hai i).mul_const (x i)
  have hb : ∀ n, ‖∑ i, v (φ n) i * x i‖ ≤ (p : ℝ) ^ (-((φ n + 1 : ℕ) : ℤ)) := fun n =>
    norm_le_of_toZModPow_eq_zero p _ _ (by
      rw [map_sum]
      simp only [map_mul, v, toZModPow_zmodPowLift]
      exact hx _ (Nat.le_add_left 1 _))
  have h0 := squeeze_zero (fun _ => norm_nonneg _) hb (tendsto_zpow_neg_of_strictMono p φ hφ)
  have h1 := tendsto_nhds_unique hs.norm h0
  exact norm_eq_zero.1 h1
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
