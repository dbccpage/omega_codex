import Gln.GaussianModel.FiniteCovers.Algebraicity.Chebotarev.ChebotarevConsequences
import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.SquareRules

namespace FiniteCoverTheory.DivisibilityMarkings.ChebotarevSplittingField
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Rules Filter Topology MeasureTheory Set
open Integers (placesOver primesIn mem_primesIn eventually_primesIn weight_pos)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (C : FullCurve D Z) [Fintype Z.ker]

theorem far_strip (S : Finset ℕ) {A : Av.Strip Z.ker} {ε : ℝ} (ok : A.Ok) (one : A.h ≤ 1) (e : 0 < ε) : ∃ δ > 0, ∀ B : Av.Strip Z.ker, B.Ok →
    B.hi - B.lo ≤ δ → B.h ≤ δ → δ⁻¹ ≤ B.lo → B.h * B.lo ≤ δ → ∃ (s : Finset Nat.Primes) (Δ : Nat.Primes → ℝ) (E : Nat.Primes → Set L.Place),
      (A.mass - ε) * Real.exp B.lo ≤ ∑ p ∈ s, Δ p * (placesOver D p).real (E p) ∧ ∀ p ∈ s, p.val ∉ S ∧ 0 < Δ p ∧ MeasurableSet (E p) ∧
        ∀ᵐ v ∂placesOver D p, v ∈ E p →
          ReductionLE v (Δ p * D.ord p v) (C.K 1 (stripOf A.h A.lo (A.hi - A.lo) A.σ)) (C.K 1 (stripOf B.h B.lo (B.hi - B.lo) B.σ)) := by
  by_cases zero : A.mass = 0
  · exact ⟨1, one_pos, fun B _ _ _ _ _ => ⟨∅, 0, ⊥, by simp [zero]; positivity⟩⟩
  have thick : 0 < A.h := ok.nonneg.lt_of_ne' fun h => by simp [Av.Strip.mass, h] at zero
  have long : 0 < A.hi - A.lo := (sub_nonneg.2 ok.le).lt_of_ne' fun h => by simp [Av.Strip.mass, h] at zero
  have lim : Tendsto (fun δ => (A.h - δ) * (A.hi - A.lo - δ) / Fintype.card Z.ker) (𝓝 0) (𝓝 A.mass) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp [Av.Strip.mass])
  obtain ⟨δ, d, big, thick, long⟩ := ((lim.eventually_const_lt (sub_lt_self _ e)).and ((eventually_lt_nhds thick).and (eventually_lt_nhds long))).exists_gt
  rw [← sub_pos] at thick long
  have phase (g : Z.ker) : Z.phase g = g := by simp [Z.phase_apply, Z.mem_ker.1 g.2]
  have index : Z.phase.ker.index = Fintype.card Z.ker := by
    rw [Subgroup.index_ker, ← Nat.card_eq_fintype_card,
      show Z.phase.range = Z.ker from le_antisymm (by rintro _ ⟨z, rfl⟩; simp) fun g m => ⟨g, phase ⟨g, m⟩⟩]
  have sum (g : Z.ker) := le_weight (D := D) (θ := fun ω => g * C.frob ω) (H := Z.phase.ker) (c := (A.mass - ε) / (A.h - δ))
    (fun f c k => by
      simpa only [Function.comp, integral_mul_left_eq_self, ← mul_assoc, Z.real_comm _ g] using
        C.equidistributed (f ∘ (g.1 * ·)) (by fun_prop) (k.comp_homeomorph (.mulLeft g.1)))
    (by simp [Z.mem_ker.1 g.2, C.pos_frob]) (C.measurable_frob.const_mul _) (FullCurveStrips.isClopen_phase 1).2 long.le
    (by rwa [index, div_lt_iff₀' thick, mul_div])
  obtain ⟨ξ, large⟩ := eventually_atTop.1 ((tendsto_atTop_add_const_right _ (δ - A.hi) tendsto_id).eventually
    ((eventually_all.2 sum).and (eventually_primesIn (eventually_notMem C S) (A.hi - A.lo - δ))))
  refine ⟨min δ (max ξ 1)⁻¹, by positivity, fun B ok' short thin high _ => ?_⟩
  rw [le_min_iff] at short thin
  obtain ⟨sum, good⟩ := large B.lo ((le_max_left _ 1).trans ((le_inv_of_le_inv₀ (by positivity) (min_le_right δ _)).trans high))
  refine ⟨primesIn (A.hi - A.lo - δ) (B.lo + (δ - A.hi)), fun p => (A.h - δ) * Real.exp B.lo * Real.log p / p,
    fun p => {v | (B.σ⁻¹ * A.σ).1 * C.frob (p, v) ∈ Z.phase.ker}, ?_, fun p m => ⟨(good p m).2,
      (mul_pos (by positivity) (weight_pos p)).trans_eq (mul_div ..),
      (C.measurable_frob.const_mul _).comp measurable_prodMk_left (FullCurveStrips.isClopen_phase 1).2.measurableSet, ?_⟩⟩
  · grw [(div_le_iff₀' thick).1 (sum (B.σ⁻¹ * A.σ)), Finset.mul_sum, Finset.sum_mul]
    exact (Finset.sum_congr rfl fun _ _ => by ring).le
  filter_upwards [C.crossing_all p (good p m).1] with v cross colour
  refine cross 1 _ _ (FullCurveStrips.isOpen_strip ok.nonneg) (FullCurveStrips.isOpen_strip ok'.nonneg) ?_ _ (by positivity) fun z s => ?_
  · refine (Finset.single_le_sum (f := fun g => mass (stripOf A.h A.lo (A.hi - A.lo) g))
      (fun _ _ => mass_nonneg (FullCurveStrips.isOpen_strip ok.nonneg).profile) (Finset.mem_univ _)).trans_lt ?_
    rw [FullCurveStrips.sum_mass ok.nonneg (sub_nonneg.2 ok.le), Nat.cast_one]
    nlinarith [ok.short]
  obtain ⟨⟨a, b⟩, ph⟩ := FullCurveStrips.strip_pos s
  obtain ⟨lo, hi⟩ := mem_primesIn.1 m
  have : stripOf A.h A.lo (A.hi - A.lo) A.σ (z * (C.frob (p, v))⁻¹) = A.h := by
    rw [MonoidHom.mem_ker, map_mul, phase] at colour
    rw [stripOf, constIndicatorProfile, indicator_of_mem]
    exact ⟨by rw [Z.pos_mul, Z.pos_inv, C.pos_frob]; constructor <;> linarith, by simp [ph, ← eq_inv_of_mul_eq_one_left colour]⟩
  rw [this]
  refine (add_le_add ((indicator_le_self' (fun _ _ => ok'.nonneg) z).trans thin.1) ?_).trans_eq (add_sub_cancel δ A.h)
  rw [div_le_iff₀ (Z.exp_pos z), Flow.exp]; gcongr

end FiniteCoverTheory.DivisibilityMarkings.ChebotarevSplittingField
