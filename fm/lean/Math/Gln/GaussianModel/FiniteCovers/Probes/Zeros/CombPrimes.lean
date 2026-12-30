import Gln.GaussianModel.FiniteCovers.Probes.Zeros.StripPrimes
import Gln.GaussianModel.FiniteCovers.Probes.Zeros.LiouvilleInequality

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {M : Marking P} {w : ℕ} {β : Z → ℝ} {ξ η Q R H : ℝ}

namespace Probes.Zeros

theorem seen_of_marked {θ z : Z} (m : M.Marked (z * θ⁻¹)) : M.seen θ z = M.N (z * θ⁻¹) := ite_eq_right m.1

theorem seen_eq_top {θ z : Z} : M.seen θ z = ⊤ ↔ ¬M.Marked (z * θ⁻¹) := by simp [Marking.seen, Marking.Marked]

theorem inW_seen (M : Marking P) (θ z) : P.IsSubspaceOfW (M.seen θ z) := by unfold Marking.seen; split; exacts [by simp, M.inW _]

theorem stepwise_seen (c : M.SeparatedStripHypotheses β ξ η Q H) (θ) : Stepwise (M.seen θ) := by
  classical
  obtain ⟨ι, s, x, h, ℓ, -, -, -, b, -, e, m, -⟩ := c.strips
  convert (((Stepwise.pi fun i : s => Stepwise.pos_mem (Z := Z) (x i) (x i + ℓ)).comp fun f => ∃ i, f i).ite M.stepwise (.const ⊤)).mul_right θ⁻¹ with z
  split_ifs with k
  · obtain ⟨i, k⟩ := k; exact ite_eq_right ((e i i.2 _ k).trans_ne (b i i.2).1.1.ne')
  · exact seen_eq_top.2 fun a => let ⟨i, j, a⟩ := m _ a; k ⟨⟨i, j⟩, a⟩

theorem of_marked (c : M.SeparatedStripHypotheses β ξ η Q H) {z} (m : M.Marked z) : M.ψ z ≤ H ∧ |Z.pos z| ≤ log Q + 1 := by
  obtain ⟨ι, s, x, h, ℓ, -, -, l, b, -, e, k, -⟩ := c.strips
  obtain ⟨i, m, k⟩ := k z m
  have := abs_le.1 ((le_log_iff_exp_le ((exp_pos _).trans_le (b i m).2)).2 (b i m).2)
  exact ⟨(e i m z k).trans_le (b i m).1.2, abs_le.2 ⟨by linarith [k.1], by linarith [k.2, l.2]⟩⟩

theorem mul_meanOver {θ : Z} {h : ℝ} (e : ∀ z, β z ≠ 0 → M.Marked (z * θ⁻¹) → M.ψ (z * θ⁻¹) = h) (f : Z → L.Sub Unit → ℝ) (t : ∀ z, f z ⊤ = 0) :
    h * meanOver β (fun z => f z (M.seen θ z)) = meanOver β fun z => M.ψ (z * θ⁻¹) * f z (M.N (z * θ⁻¹)) := by
  rw [meanOver, meanOver, ← mul_div_assoc, ← integral_const_mul]
  congr with z
  by_cases n : β z = 0
  · simp [n]
  by_cases a : M.Marked (z * θ⁻¹)
  · rw [seen_of_marked a, e z n a]; ring
  rw [seen_eq_top.2 a]
  obtain a | a := not_and_or.1 a <;> simp [not_not.1 a, t]

theorem meanOver_sub (o : IsOpenProfile β) {f g : Z → ℝ} (a : Stepwise f) (b : Stepwise g) : meanOver β f - meanOver β g = meanOver β fun z => f z - g z := by
  simp only [meanOver, mul_sub]; rw [integral_sub (a.integrable o.profile.integrable) (b.integrable o.profile.integrable), sub_div]

structure Meets (M : Marking P) (w : ℕ) (β : Z → ℝ) (η H : ℝ) (T : Finset Nat.Primes) (h : Nat.Primes → ℝ) (h' : ℝ) : Prop where
  thick : ∀ p ∈ T, h p ∈ Ioc 0 H
  thin (z) : β z ≤ h'
  marked {p : Nat.Primes} {θ z} : Z.pos θ = log p → β z ≠ 0 → M.Marked (z * θ⁻¹) → p ∈ T ∧ M.ψ (z * θ⁻¹) = h p
  sum_thickness_le : ∑ p ∈ T, log p / p * h p ≤ 9 * w
  sum_thin : ∑ p ∈ T, log p / p * h' ≤ 9 * η
  upper : Upper P.D T (fun p v => -(h p * (1 - sh (P.K w β) (cellwise (P.K w) β (M.seen (P.θ (p, v))))))) (M.mean + η)

theorem exists_meets (rate : HasRate P.D P.θ) {G : Nat.Primes → Prop} (most : ∀ᶠ p in cofinite, G p) :
    ∃ C : ℕ, ∀ ⦃M : Marking P⦄ ⦃w β ξ η Q R H⦄, M.Probed w β ξ η Q R → M.SeparatedStripHypotheses β ξ η Q H → Q ^ C ≤ exp ξ → ∃ T h h', (∀ p ∈ T, G p) ∧ Meets M w β η H T h h' := by
  classical
  obtain ⟨C₁, H₁⟩ := sum_near_le rate
  obtain ⟨C₂, H₂⟩ := upper_meanOver rate
  obtain ⟨B, hB⟩ := ((eventually_cofinite.1 most).image fun p : Nat.Primes => log p).bddAbove
  obtain ⟨C₃, H₃⟩ := exists_pow_ge (exp (B + 1))
  refine ⟨C₁ + C₂ + C₃ + 1, fun M w β ξ η Q R H pr c high => ?_⟩
  obtain ⟨ι, s, x, h, ℓ, h', card, l, b, apart, eψ, mk, lβ, acc⟩ := c.strips
  have Q2 := two_le pr
  have Q0 : 0 < Q := by linarith
  have l0 := (inv_pos.2 Q0).trans_le l.1
  have o := pr.probe.profile
  have μ := pr.probe.pos
  have iψ := M.profile.profile.integrable
  have hi {k i} (m : i ∈ s) (l : k ≤ C₁ + C₂ + C₃) : Q ^ k ≤ exp (ξ - x i) := by
    rw [exp_sub, le_div_iff₀ (exp_pos _)]
    refine le_trans ?_ high
    rw [pow_succ]; gcongr; exacts [by linarith, (exp_le_exp.2 (le_abs_self _)).trans (b i m).2]
  have disj : (s : Set ι).PairwiseDisjoint fun i => near (ξ - x i) ℓ := apart.imp fun i j a => Finset.disjoint_left.2 fun p m n => by
    rw [mem_near, abs_lt] at m n
    exact a.not_gt (abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain ⟨t, ht⟩ : ∃ t : Nat.Primes → ℝ, ∀ i ∈ s, ∀ p ∈ near (ξ - x i) ℓ, t p = h i :=
    ⟨fun p => ∑ i ∈ s, if p ∈ near (ξ - x i) ℓ then h i else 0, fun i m p n =>
      (Finset.sum_eq_single_of_mem i m fun j k e => ite_eq_right (Finset.disjoint_right.1 (disj k m e) n)).trans (ite_eq_left n)⟩
  have meet {p : Nat.Primes} {θ z} (e : Z.pos θ = log p) (n : β z ≠ 0) (m : M.Marked (z * θ⁻¹)) :
      (p ∈ s.biUnion fun i => near (ξ - x i) ℓ) ∧ M.ψ (z * θ⁻¹) = t p := by
    obtain ⟨i, m, k⟩ := mk _ m
    have a := (of_le_strip o.nonneg lβ n).1
    have : p ∈ near (ξ - x i) ℓ := by
      rw [Z.pos_mul, Z.pos_inv, e] at k
      exact mem_near.2 (abs_lt.2 ⟨by linarith [k.2, a.1], by linarith [k.1, a.2]⟩)
    exact ⟨Finset.mem_biUnion.2 ⟨i, m, this⟩, (eψ i m _ k).trans (ht i m _ this).symm⟩
  have h0 : 0 ≤ h' := let ⟨z, e⟩ := pr.probe.exists_ne_zero; (o.nonneg z).trans (of_le_strip o.nonneg lβ e).2
  have weight {f : Nat.Primes → ℝ} {g : ι → ℝ} (n : ∀ i ∈ s, 0 ≤ g i) (e : ∀ i ∈ s, ∀ p ∈ near (ξ - x i) ℓ, f p = g i) :
      ∑ p ∈ s.biUnion fun i => near (ξ - x i) ℓ, log p / p * f p ≤ 9 * ∑ i ∈ s, ℓ * g i := by
    rw [Finset.sum_biUnion disj, Finset.mul_sum]
    refine Finset.sum_le_sum fun i m => ?_
    rw [Finset.sum_congr rfl fun p k => by rw [e i m p k], ← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (H₁ Q2 (hi m (by omega)) l) (n i m)
  refine ⟨s.biUnion fun i => near (ξ - x i) ℓ, t, h', fun p m => by_contra fun n => ?_, fun p m => ?_, fun z => (lβ z).trans (indicator_le_self' (fun _ _ => h0) z),
    meet, (weight (fun i m => (b i m).1.1.le) ht).trans ?_, (weight (fun _ _ => h0) fun _ _ _ _ => rfl).trans (by simp; linarith), ?_⟩
  · obtain ⟨i, m, k⟩ := Finset.mem_biUnion.1 m
    linarith [hB (mem_image_of_mem _ n), exp_le_exp.1 ((H₃ Q Q2).trans (hi m (by omega))), neg_lt_of_abs_lt (mem_near.1 k), l.2]
  · obtain ⟨i, m, k⟩ := Finset.mem_biUnion.1 m
    exact ht i m p k ▸ (b i m).1
  · have ms (i) : MeasurableSet (Z.pos ⁻¹' Ioo (x i) (x i + ℓ)) := Z.measurable_pos measurableSet_Ioo
    have := setIntegral_le_integral (s := ⋃ i ∈ s, Z.pos ⁻¹' Ioo (x i) (x i + ℓ)) iψ (.of_forall M.profile.nonneg)
    rw [integral_biUnion_finset s (fun i _ => ms i) (apart.imp fun i j a => disjoint_left.2 fun z m n =>
      a.not_gt (abs_lt.2 ⟨by linarith [m.2, n.1], by linarith [m.1, n.2]⟩)) fun _ _ => iψ.integrableOn,
      Finset.sum_congr (g := fun i => ℓ * h i) rfl fun i m => by
        rw [setIntegral_congr_fun (ms i) (g := fun _ => h i) (eψ i m)]; simp [measureReal_def, Z.volume_preimage_pos, l0.le], ← mass] at this
    linarith [pr.width.1]
  have F := pr.probe.fibred (width_pos pr)
  refine (H₂ Q2 ((pow_le_pow_right₀ (by linarith) (by omega)).trans high) pr.probe pr.le_mass c.variation ((M.stepwise.comp (rk · - 1)).integrable iψ) zero_le_one
    (fun y e => ?_) fun p v z n e => (meet (P.pos_θ (p, v)) n ⟨left_ne_zero_of_mul e, fun k => by simp [k] at e⟩).1).of_le (by rw [one_mul]; rfl) fun p _ v => ?_
  · refine (of_marked c ⟨left_ne_zero_of_mul e, fun k => by simp [k] at e⟩).imp_left fun l => ?_
    replace l := l.trans c.thick.2
    rw [abs_mul, abs_of_nonneg (M.profile.nonneg y)]
    gcongr; exact abs_le.2 ⟨by simp, by linarith [F.rk_top, rk_mono (le_top (a := M.N y))]⟩
  have N := stepwise_seen c (P.θ (p, v))
  rw [← mul_meanOver (fun z n m => (meet (P.pos_θ (p, v)) n m).2) (fun _ X => rk X - 1) (by simp), ← meanOver_sub o (N.comp rk) (.const 1), meanOver_const μ,
    F.sh_cellwise N (inW_seen M _)]
  linarith

end Probes.Zeros
end FiniteCoverTheory
