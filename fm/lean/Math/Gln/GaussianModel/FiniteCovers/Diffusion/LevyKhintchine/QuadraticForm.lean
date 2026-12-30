import Gln.GaussianModel.FiniteCovers.Diffusion.LevyKhintchine.ApproximateIdentity

noncomputable section
namespace FiniteCoverTheory.Diffusion.Levy
open GaussianFoundations GaussianFoundations.Zeros MeasureTheory Set Filter Topology Metric Function
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} {A B C : Z → ℝ}

structure Converges (S : Spectrum Z) (A : Z → ℝ) : Prop where
  bdd : IsBdd A
  summable : Summable (S.terms (normSq · · A))

def weil (S : Spectrum Z) (A : Z → ℝ) : ℝ := mass A + comass A - 2 * S.τ A

@[simp] theorem τ_smul (t : ℝ) : S.τ (t • A) = t * S.τ A := by simp [Spectrum.τ, mul_left_comm _ t, tsum_mul_left, mul_div_assoc]

@[simp] theorem weil_smul (t : ℝ) : weil S (t • A) = t * weil S A := by simp [weil]; ring

@[simp] theorem weil_neg : weil S (-A) = -weil S A := by simpa using weil_smul (S := S) (A := A) (-1)

theorem weil_add (a : A ∈ flowTestFunctions Z) (b : B ∈ flowTestFunctions Z) : weil S (A + B) = weil S A + weil S B := by
  simp only [weil, S.isTrace.add a b, mass_add (flowTestFunctions.isBdd a) (flowTestFunctions.isBdd b), comass_add (flowTestFunctions.isBdd a) (flowTestFunctions.isBdd b)]; ring

theorem weil_sub (a : A ∈ flowTestFunctions Z) (b : B ∈ flowTestFunctions Z) : weil S (A - B) = weil S A - weil S B := by
  simp [sub_eq_add_neg, weil_add a (neg_mem b)]

theorem weil_sum {I : Type*} (s : Finset I) {A : I → Z → ℝ} (a : ∀ i, A i ∈ flowTestFunctions Z) : weil S (∑ i ∈ s, A i) = ∑ i ∈ s, weil S (A i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using weil_smul (S := S) (A := 0) 0
  | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons, weil_add (a i) (sum_mem fun i _ => a i), ih]

theorem hasSum_τ (h : Summable (S.terms fun χ t => (trace χ t A).re)) : HasSum (S.terms fun χ t => (trace χ t A).re) (2 * S.τ A) := by
  rw [S.τ_eq, mul_div_cancel₀ _ two_ne_zero]; exact h.hasSum

theorem terms_nonneg (a : IsBdd A) (π) : 0 ≤ S.terms (normSq · · A) π :=
  (mul_zero _).ge.trans (S.terms_mono (fun _ m t => Irr.normSq_nonneg m t a) π)

namespace Converges

theorem of_test (a : A ∈ flowTestFunctions Z) : Converges S A := ⟨flowTestFunctions.isBdd a, (S.hasSum_traceSq a).summable⟩

theorem of_fin (g : S.Gives 𝓔) (a : 𝓔.Fin A) : Converges S A := ⟨(𝓔.profile a).isBdd, (g.hasSum a).summable⟩

variable (a : Converges S A) (b : Converges S B) (c : Converges S C)
include a

theorem hasSum : HasSum (S.terms (normSq · · A)) (2 * traceSq S.τ A) := hasSum_τ a.2

theorem nonneg : 0 ≤ traceSq S.τ A := by simpa using a.hasSum.nonneg (terms_nonneg a.1)

theorem smul (t : ℝ) : Converges S (t • A) := ⟨a.1.smul t, (a.2.mul_left (t ^ 2)).congr fun _ => by simp [Spectrum.terms]; ring⟩

theorem neg : Converges S (-A) := by simpa using a.smul (-1)

theorem tame (g : S.Gives 𝓔) (c : Continuous A) (p : 0 ≤ A) : 𝓔.Tame A := ⟨g.fin (.of_continuous c a.1.compact p) a.2, c⟩

include b

theorem hasSum_conv : HasSum (S.terms fun χ t => (trace χ t (conv A B)).re) (2 * S.τ (conv A B)) :=
  hasSum_τ <| (a.2.add b.2).of_norm_bounded fun π => (S.norm_terms_le (g := fun χ t => normSq χ t A + normSq χ t B) (fun χ m t => by
    grw [Complex.abs_re_le_norm, Irr.norm_trace_conv_le m t a.1 b.1]
    nlinarith [Real.sq_sqrt (Irr.normSq_nonneg m t a.1), Real.sq_sqrt (Irr.normSq_nonneg m t b.1),
      sq_nonneg (√(normSq χ t A) - √(normSq χ t B))]) π).trans_eq (mul_add ..)

theorem hasSum_add : HasSum (S.terms (normSq · · (A + B))) (2 * traceSq S.τ A + 2 * traceSq S.τ B + 2 * (2 * S.τ (conv (transpose A) B))) := by
  have t : Converges S (transpose A) := ⟨a.1.transpose, S.terms_congr (fun χ m t => Irr.normSq_transpose m t a.1) ▸ a.2⟩
  rw [S.terms_congr fun χ m t => Irr.normSq_add m t a.1 b.1]
  exact ((a.hasSum.add b.hasSum).add ((t.hasSum_conv b).mul_left 2)).congr_fun fun _ => by simp only [Spectrum.terms]; ring

theorem add : Converges S (A + B) := ⟨a.1.add b.1, (a.hasSum_add b).summable⟩

theorem sub : Converges S (A - B) := a.add b.neg

theorem traceSq_add : traceSq S.τ (A + B) = traceSq S.τ A + traceSq S.τ B + 2 * S.τ (conv (transpose A) B) := by
  linarith [(a.hasSum_add b).unique (a.add b).hasSum]

theorem weil_conv : weil S (conv A B) = mass A * mass B + comass A * comass B - 2 * S.τ (conv A B) := by
  rw [weil, mass_conv a.1 b.1, comass_conv a.1 b.1]

theorem sqrt_le : √(traceSq S.τ A) ≤ √(traceSq S.τ (A + B)) + √(traceSq S.τ B) := by
  have h := discrim_le_zero (a := traceSq S.τ B) (b := 2 * S.τ (conv (transpose A) B)) (c := traceSq S.τ A) fun t =>
    (a.add (b.smul t)).nonneg.trans_eq (by rw [a.traceSq_add (b.smul t)]; simp [traceSq]; ring)
  have l := Real.abs_le_sqrt (x := S.τ (conv (transpose A) B)) (y := traceSq S.τ A * traceSq S.τ B) (by rw [discrim] at h; linarith)
  rw [Real.sqrt_mul a.nonneg] at l
  refine sub_le_iff_le_add.1 (Real.le_sqrt_of_sq_le ?_)
  linarith [a.traceSq_add b, Real.sq_sqrt a.nonneg, Real.sq_sqrt b.nonneg, neg_le_of_abs_le l]

include c

theorem weil_add : weil S (conv A (B + C)) = weil S (conv A B) + weil S (conv A C) := by
  have h := a.hasSum_conv (b.add c)
  have p := a.1.conv b.1
  have q := a.1.conv c.1
  rw [conv_add a.1 b.1 c.1] at h ⊢
  rw [S.terms_congr fun χ m t => congrArg Complex.re (Irr.trace_add m t p q)] at h
  simp only [weil, mass_add p q, comass_add p q]
  linarith [h.unique (((a.hasSum_conv b).add (a.hasSum_conv c)).congr_fun fun _ => mul_add ..)]

end Converges

theorem exists_add_nonneg (𝓔 : Energy Z) (a : IsBdd A) {U} (o : IsOpen U) (s : closure {z | A z < 0} ⊆ U) :
    ∃ T, 𝓔.Tame T ∧ tsupport T ⊆ U ∧ 0 ≤ A + T := by
  obtain ⟨T, t, u, l⟩ := 𝓔.exists_one_le (a.compact.of_isClosed_subset isClosed_closure (closure_mono fun _ h => LT.lt.ne h)) o s
  obtain ⟨c, h⟩ := a.bdd
  have p := (abs_nonneg _).trans (h 1)
  refine ⟨c • T, t.smul p, (tsupport_smul_subset_right (fun _ => c) T).trans u, fun z => (le_or_gt 0 (A z)).elim (add_nonneg · ((t.smul p).nonneg z)) fun n => ?_⟩
  change 0 ≤ A z + c * T z
  nlinarith [l z (subset_closure n), neg_le_of_abs_le (h z)]

variable (g : S.Gives 𝓔)
include g

theorem energy_eq (a : 𝓔.Fin A) : 𝓔.E A = traceSq S.τ A := by linarith [(g.hasSum a).unique (Converges.of_fin g a).hasSum]

theorem Converges.posPart (a : Converges S A) (c : Continuous A) : 𝓔.Tame A⁺ := by
  obtain ⟨T, t, -, p⟩ := exists_add_nonneg 𝓔 a.1 isOpen_univ (subset_univ _)
  have h := (of_fin g (((a.add (of_fin g t.1)).tame g (c.add t.2) p).sup t).1).sub (of_fin g t.1)
  rw [sup_sub, add_sub_cancel_right, sub_self] at h
  exact h.tame g (c.sup continuous_const) (posPart_nonneg A)

theorem weil_eq_len (a : 𝓔.Fin A) (b : 𝓔.Fin B) : weil S (conv (transpose A) B) = 𝓔.len 0 A B := by
  rw [Converges.weil_conv (.of_fin g (𝓔.transpose a).1) (.of_fin g b)]
  simp [Energy.len, energy_eq g a, energy_eq g b, energy_eq g (𝓔.add a b).1, Converges.traceSq_add (.of_fin g a) (.of_fin g b)]; ring

theorem weil_nonneg (a : 𝓔.Fin A) (b : 𝓔.Fin B) (d : A ⊓ B = 0) : 0 ≤ weil S (conv (transpose A) B) := by
  have h := (𝓔.lattice a b).2.2
  have p := (𝓔.profile a).isBdd
  have q := (𝓔.profile b).isBdd
  rw [show A ⊔ B = A + B by rw [← inf_add_sup, d, zero_add], d, mass_add p q, comass_add p q] at h
  simp [weil_eq_len g a b, Energy.len] at h ⊢
  linarith

theorem energy_conv_le {β} (h : IsPeak β) (m : β ∈ flowTestFunctions Z) (a : 𝓔.Fin A) : traceSq S.τ (conv β A) ≤ 𝓔.E A := by
  have b := (𝓔.profile a).isBdd
  linarith [hasSum_le (S.terms_mono fun χ m t => by simpa [h.one] using Irr.normSq_conv_le_right m t h.bdd b)
    (S.hasSum_traceSq (flowTestFunctions.conv_bdd m b)) (Converges.of_fin g a).hasSum, energy_eq g a]

open scoped Matrix.Norms.Frobenius in
theorem energy_le_of_conv {c : ℝ} (a : IsOpenProfile A) (h : ∀ β ∈ flowTestFunctions Z, IsPeak β → traceSq S.τ (conv β A) ≤ c) : 𝓔.Fin A ∧ 𝓔.E A ≤ c := by
  have b := a.isBdd
  have t (π) : Tendsto (fun β => S.terms (normSq · · (conv β A)) π) (peak Z) (𝓝 (S.terms (normSq · · A) π)) := by
    by_cases e : S.m π.1 π.2 = 0
    · simp [Spectrum.terms, e, tendsto_const_nhds]
    obtain ⟨σ, -, e⟩ := S.irr e
    refine .const_mul _ ?_
    simp only [← e, σ.normSq_eq _ b]
    exact ((tendsto_hat σ _ b).norm.pow 2).congr' (eventually_peak.mono fun β h => (σ.normSq_eq _ (h.bdd.conv b)).symm)
  have l (s : Finset _) : ∑ π ∈ s, S.terms (normSq · · A) π ≤ 2 * c :=
    le_of_tendsto_of_frequently (tendsto_finsetSum s fun π _ => t π) <| ((frequently_test 𝓔).and_eventually eventually_peak).mono fun β ⟨m, p⟩ => by
      grw [← h β m p]
      exact sum_le_hasSum s (fun π _ => terms_nonneg (p.bdd.conv b) π) (S.hasSum_traceSq (flowTestFunctions.conv_bdd m b))
  have f := g.fin a (summable_of_sum_le (terms_nonneg b) l)
  exact ⟨f, by linarith [hasSum_le_of_sum_le (g.hasSum f) l]⟩

end FiniteCoverTheory.Diffusion.Levy
