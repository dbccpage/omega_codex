import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.QuaternionActionOnCover.IteratedRoot
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section T
variable {B : Type} [NormedField B] [IsUltrametricDist B] [CompleteSpace B] [IsAlgClosed B] {l : ℕ} [Fact l.Prime]
  [CharP B l] {s : B → B} {ρ : ℝ}

def RootApproximant (l : ℕ) [Fact l.Prime] (s : B → B) (k : ℕ) (x : B) : B := s (PrimePowerRoot l k x) ^ l ^ k

theorem norm_rootApproximant_succ_sub_le (hN : IsApproximateHom s ρ) (hρ1 : ρ ≤ 1) (k : ℕ) {x : B} (hx : ‖x‖ ≤ 1) :
    ‖RootApproximant l s (k + 1) x - RootApproximant l s k x‖ ≤ ρ ^ l ^ k := by
  set y := PrimePowerRoot l (k + 1) x
  have hy : ‖y‖ ≤ 1 := norm_primePowerRoot_le_one (k + 1) hx
  have e1 : RootApproximant l s (k + 1) x = (s y ^ l) ^ l ^ k := by
    simp only [RootApproximant, y]; rw [← pow_mul, ← pow_succ']
  have e2 : RootApproximant l s k x = (s (y ^ l)) ^ l ^ k := by
    simp only [RootApproximant, y]; rw [primePowerRoot_succ_pow]
  rw [e1, e2, ← sub_pow_char_pow, norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← norm_neg, neg_sub]
  exact approximateHom_norm_map_pow_sub_le hN hρ1 hy (fun n => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy) l

theorem pow_prime_pow_le_pow_of_le_one (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ) : ρ ^ l ^ k ≤ ρ ^ k :=
  pow_le_pow_of_le_one hρ0 hρ1 (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le

theorem summable_rootApproximant_succ_sub (hN : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {x : B} (hx : ‖x‖ ≤ 1) :
    Summable fun k => RootApproximant l s (k + 1) x - RootApproximant l s k x :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one hρ0 hρ1) fun k =>
    (norm_rootApproximant_succ_sub_le hN hρ1.le k hx).trans (pow_prime_pow_le_pow_of_le_one hρ0 hρ1.le k)

def RootApproximantLimit (l : ℕ) [Fact l.Prime] (s : B → B) (x : B) : B :=
  s x + ∑' k, (RootApproximant l s (k + 1) x - RootApproximant l s k x)

theorem rootApproximant_zero (x : B) : RootApproximant l s 0 x = s x := by
  simp [RootApproximant, primePowerRoot_exponent_zero]

theorem tendsto_rootApproximant (hN : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {x : B} (hx : ‖x‖ ≤ 1) :
    Tendsto (fun n => RootApproximant l s n x) atTop (𝓝 (RootApproximantLimit l s x)) := by
  have h := (summable_rootApproximant_succ_sub hN hρ0 hρ1 hx).hasSum.tendsto_sum_nat
  have e : ∀ n, ∑ i ∈ Finset.range n, (RootApproximant l s (i + 1) x - RootApproximant l s i x) =
      RootApproximant l s n x - s x := fun n => by
    rw [Finset.sum_range_sub (fun i => RootApproximant l s i x), rootApproximant_zero]
  simp only [e] at h
  have := h.const_add (s x)
  simp only [add_sub_cancel] at this
  exact this

theorem norm_rootApproximantLimit_sub_le (hN : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {x : B} (hx : ‖x‖ ≤ 1) :
    ‖RootApproximantLimit l s x - s x‖ ≤ ρ := by
  simp only [RootApproximantLimit, add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hρ0 fun k => ?_
  exact (norm_rootApproximant_succ_sub_le hN hρ1.le k hx).trans (pow_le_of_le_one hρ0 hρ1.le (pow_pos (Fact.out : l.Prime).pos k).ne')

theorem tendsto_zero_of_norm_le_pow_prime_pow {f : ℕ → B} (hf : ∀ n, ‖f n‖ ≤ ρ ^ l ^ n) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hf n).trans (pow_prime_pow_le_pow_of_le_one hρ0 hρ1.le n)) ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1

end T
end PadicSections.G.LocalCurveModels
