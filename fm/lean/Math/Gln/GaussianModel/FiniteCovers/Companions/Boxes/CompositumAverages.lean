import Gln.GaussianModel.FiniteCovers.Companions.Boxes.Basic
import Gln.GaussianModel.FiniteCovers.Averages.OrdinaryMarkings

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Box
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Set Real
open Integers (HoldsForMostPlaces window placesOver PrimePlace)
open SlidingFunctions.Cells (Nearly onBand)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ)

theorem eventually_good : ∀ᶠ p in cofinite, ∀ u ∈ T.inertia p, B.M.ρ u = 1 :=
  (T.eventually_good ⟨Complex.ofRealHom.mapMatrix.toMonoidHom.comp B.M.ρ.toMonoidHom, B.M.ρ.continuous.matrix_map Complex.continuous_ofReal⟩).mono
    fun _ h u m => Matrix.map_injective Complex.ofReal_injective ((h u m).trans (map_one Complex.ofRealHom.mapMatrix).symm)

open scoped Matrix.Norms.Frobenius in
theorem exists_quotient (k) : ∃ (Z' : Flow) (_ : Linear Z') (q : Z.Hom Z'), ∀ u, q u = 1 ↔ Z.pos u = 0 ∧ B.M.ρ u = 1 ∧ T.galois u ∈ B.level k := by
  let K : Subgroup Z.ker := (B.M.ρ.toMonoidHom.ker ⊓ (B.level k).comap T.galois.toMonoidHom).subgroupOf _
  have c : Continuous fun z : Z.ker => B.M.ρ z := by fun_prop
  have c' : Continuous fun z : Z.ker => T.galois z := by fun_prop
  have : IsClosed (K : Set Z.ker) := (isClosed_eq c continuous_const).inter (((B.level k).isClosed_of_isOpen (B.isOpen_level k)).preimage c')
  obtain ⟨n, ρ, co, un, ker⟩ := Galois.exists_rep (G := Z.ker ⧸ K) (QuotientGroup.isOpenMap_coe.image_mem_nhds (x := 1) (inter_mem
    (c.tendsto' 1 1 (map_one B.M.ρ) (Metric.closedBall_mem_nhds 1 (inv_pos.2 two_pos))) (((B.isOpen_level k).preimage c').mem_nhds (by simp))))
  obtain ⟨Z', l, q, h⟩ := FiniteCoverTheory.exists_linear (Z := Z) (n := Fin n) ⟨((ρ.comp (QuotientGroup.mk' K)).comp (Zeros.toKer Z)).codRestrict _ fun z =>
    Matrix.mem_unitaryGroup_iff.2 (by simp [un, ← map_mul]), ((co.comp continuous_quot_mk).comp (Zeros.continuous_toKer Z)).subtype_mk _⟩
      fun t => Subtype.ext (show ρ _ = 1 by simp)
  refine ⟨Z', l, q, fun z => (h z).trans (and_congr_right fun p => Subtype.ext_iff.trans ?_)⟩
  change ρ (Zeros.toKer Z z) = 1 ↔ _
  rw [Zeros.toKer_coe Z ⟨z, p⟩]
  refine ⟨fun e => ?_, fun m => by rw [(QuotientGroup.eq_one_iff (N := K) ⟨z, p⟩).2 m, map_one]⟩
  have near (j : ℕ) : ‖B.M.ρ z ^ j - 1‖ ≤ 2⁻¹ ∧ T.galois (z ^ j) ∈ B.level k := by
    obtain ⟨y, ⟨a, b⟩, d⟩ := ker ↑((⟨z, p⟩ : Z.ker) ^ j) (by rw [QuotientGroup.mk_pow, map_pow, e, one_pow])
    obtain ⟨r : B.M.ρ (y⁻¹ * z ^ j) = 1, s : T.galois (y⁻¹ * z ^ j) ∈ B.level k⟩ := QuotientGroup.eq.1 d
    refine ⟨?_, by simpa using mul_mem (show T.galois y ∈ B.level k from b) s⟩
    rw [← map_pow, ← mul_inv_cancel_left y.1 (z ^ j), map_mul]
    simpa [dist_eq_norm, show B.M.ρ (y.1⁻¹ * z ^ j) = 1 from r, -map_mul] using a
  refine ⟨by_contra fun ne => ?_, by simpa using (near 1).2⟩
  obtain ⟨m, l⟩ := exists_lt_nsmul (norm_sub_pos_iff.2 ne) 1
  exact (nsmul_eq_mul m (_ : ℝ) ▸ l).not_ge (FiniteCoverTheory.Cells.mul_norm_le_of_pow fun k _ => (near k).1)

theorem exists_row_le : ∃ C > 0, ∀ ζ, |Z.pos ζ| ≤ 1 → ‖B.M.row ζ‖ ≤ C := by
  obtain ⟨-, -, -, C, one, -, h, -⟩ := B.M.exists_linear
  have : 0 ≤ B.M.β := by rw [B.β_eq]; positivity
  exact ⟨C * Real.exp (B.M.β * 1), by positivity, fun ζ l => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (h ζ i).trans (by grw [le_of_abs_le l])⟩

theorem exists_lipschitz {Z' : Flow} [Linear Z'] {q : Z.Hom Z'} (k : ∀ z, q z = 1 → B.M.ρ z = 1) :
    ∃ C > 0, ∀ ζ u, |Z.pos ζ| ≤ 1 → |Z.pos u| ≤ 1 → ‖B.M.row (ζ * u) - B.M.row ζ‖ ≤ C * dist (q u) 1 := by
  choose s hs using q.surjective
  have e (z) : B.M.ρ (s (q z)) = B.M.ρ z := by rw [← mul_inv_cancel_left z (s _), map_mul, k (z⁻¹ * _) (by simp [hs]), mul_one]
  obtain ⟨C, one, -, lip⟩ := Linear.lipschitz_entries ⟨⟨fun z => B.M.ρ (s z), by simpa using e 1⟩, q.surjective.forall₂.2 fun _ _ => by
    simp only [← map_mul q, e, map_mul B.M.ρ]⟩ (q.isOpenQuotientMap.continuous_comp_iff.1 ((map_continuous B.M.ρ).congr fun z => (e z).symm))
  obtain ⟨K, p, b⟩ := B.exists_row_le
  refine ⟨(B.M.D + 1) * K * (C * Real.exp C), by positivity, fun ζ u l h => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_⟩
  have : ‖fun i => (B.M.ρ u - 1) i j‖ ≤ C * Real.exp C * dist (q u) 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    have := lip 1 (q u) (q 1) (by simpa) (by simp) i j
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, e] at this
    simpa using this
  rw [show B.M.row (ζ * u) - B.M.row ζ = B.M.row ζ ᵥ* (B.M.ρ u - 1) by rw [vecMul_sub, vecMul_one, B.M.row_mul], mul_assoc _ (C * _)]
  exact (Rigid.abs_dot_le ..).trans (by grw [b ζ l, this]; gcongr; simp)

theorem d2_marks_le {N k n : ℕ} [NeZero N] {u} (m : T.galois u ∈ B.level k) (i ζ) : d2 (B.marks N k n i (ζ * u)) (B.marks N k n i ζ) ≤
    Rigid.perturbationRadius B.c (ℓ ^ N * (B.M.D * ‖B.M.row (ζ * u) - B.M.row ζ‖ * ℓ ^ n)) :=
  Rigid.d2_mark_le _ (B.M.plain (B.isShift ..) ..) (B.M.plain (B.isShift ..) ..) fun x => by
    rw [B.shift_mul m, dist_add_right]
    grw [Rigid.Frame.read, Rigid.Frame.read, Rigid.dist_coe_le, ← sub_dotProduct, Rigid.abs_dot_le, Rigid.norm_part_le]
    simp

theorem exists_fine (k) : ∃ (Z' : Flow) (_ : Linear Z') (q : Onto Z Z'), (∀ u, q u = 1 ↔ Z.pos u = 0 ∧ B.M.ρ u = 1 ∧ T.galois u ∈ B.level k) ∧
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) [NeZero N], N ≤ n → ∀ (j : ℕ) (price : ℝ), n ^ 2 ≤ j → price ≤ j → (unitLoads Z price).Fine q j (B.marks N k n) := by
  obtain ⟨Z', lin, q, ker⟩ := B.exists_quotient k
  obtain ⟨C, pC, lip⟩ := B.exists_lipschitz fun z h => ((ker z).1 h).2.1
  obtain ⟨δ, pδ, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (q.isOpenMap.image_mem_nhds (((B.isOpen_level k).preimage T.galois.continuous).mem_nhds (x := 1) (by simp)))
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have pc := B.c.C_pos
  obtain ⟨J, big⟩ := ((tendsto_exp_neg_atTop_nhds_zero.comp cast).eventually_le_const pδ |>.and
    (tendsto_root.eventually_ge_atTop (18 + (4 + B.c.C)))).exists_forall_of_atTop
  refine ⟨Z', lin, .ofHom q, ker, ?_⟩
  filter_upwards [eventually_ge_atTop J, eventually_ge_atTop 1, cast.eventually_ge_atTop gauss4, cast.eventually_ge_atTop (Real.exp 1),
    cast.eventually_ge_atTop (B.M.D * C), cast.eventually_ge_atTop (4 * ℓ + 2)] with n nJ one n₁ n₂ n₃ n₄ N _ Nn j price nj pj
  have le : n ≤ j := (Nat.le_self_pow two_ne_zero n).trans nj
  obtain ⟨small, root⟩ := big j (nJ.trans le)
  rify at le one nj
  set r := Real.exp (-j)
  set w := Real.exp (-j / 6)
  have pr : 0 < r := exp_pos _
  have pw : 0 < w := exp_pos _
  let e (a b c : ℝ) : Z → ℝ := (Z.pos ⁻¹' Icc a b).indicator fun _ => c
  have meas (a b : ℝ) : MeasurableSet (Z.pos ⁻¹' Icc a b) := measurableSet_Icc.preimage (by fun_prop)
  have int (a b c) : Integrable (e a b c) := (integrable_indicator_iff (meas a b)).2 (integrableOn_const (by simp [Z.volume_preimage_pos]))
  have val {a b} (c) (l : a ≤ b) : ∫ ζ, e a b c ζ = (b - a) * c := by
    simp [e, integral_indicator_const _ (meas a b), Measure.real, Z.volume_preimage_pos, l]
  have m := B.constantMarks (N := N) (k := k) (n := n) (τ := 0)
  refine ⟨⟨m.1, m.2, m.3, fun i ζ => (m.4 i ζ).mono (n₁.trans le)⟩, by simpa using one.trans le, by simp [pj, one.trans le, -Nat.one_le_cast],
    fun _ h => (abs_pos_le (mem_of_indicator_ne_zero (s := unitBand Z 0) (f := fun _ => (1 : ℝ)) h)).trans ((le_log_iff_exp_le (by linarith)).2 (n₂.trans le)),
    fun ζ => e (-r) r 1 ζ + e (1 - r) (1 + r) 1 ζ + e 0 1 (B.c.C * w) ζ, ((int ..).add (int ..)).add (int ..), ?_, fun i _ ζ u (d : dist (q u) 1 ≤ r) => ?_⟩
  · rw [integral_add (by exact (int ..).add (int ..)) (int ..), integral_add (int ..) (int ..), val _ (by linarith), val _ (by linarith), val _ zero_le_one]
    have : r ≤ w := exp_le_exp.2 (by linarith)
    calc _ ≤ (4 + B.c.C) * w := by linarith
      _ ≤ Real.exp √j * w := by gcongr; linarith [add_one_le_exp √j]
      _ ≤ _ := by rw [← Real.exp_add]; exact exp_le_exp.2 (by nlinarith [mul_self_sqrt j.cast_nonneg])
  have pos : |Z.pos u| ≤ r := le_trans (by simpa using Z'.abs_pos_sub_le (q u) 1) d
  have near (h : ζ ∈ unitBand Z 0) : d2 (B.marks N k n i (ζ * u)) (B.marks N k n i ζ) ≤ B.c.C * w := by
    obtain ⟨y, a, b⟩ := ball (a := q u) (by simpa using d.trans small)
    have l : (ℓ : ℝ) ^ n ≤ Real.exp (n * ℓ) := by rw [Real.exp_nat_mul]; gcongr; linarith [add_one_le_exp (ℓ : ℝ)]
    refine (B.d2_marks_le (by simpa using mul_mem (show T.galois y ∈ B.level k from a) ((ker (y⁻¹ * u)).1 (by simp [b])).2.2) i ζ).trans
      ((Rigid.perturbationRadius_mono _ (ε' := Real.exp (-j / 2)) (by positivity) ?_).trans_eq (by rw [Rigid.perturbationRadius, ← exp_mul]; congr 2; ring))
    grw [lip ζ u (abs_pos_le h) (pos.trans (exp_le_one_iff.2 (by simp))), d, pow_le_pow_right₀ (one_le_two.trans Rigid.two_le_base) Nn, l, l,
      ← mul_assoc _ C, n₃.trans (show (n : ℝ) ≤ Real.exp n by linarith [add_one_le_exp (n : ℝ)])]
    simp only [r, ← Real.exp_add]; exact exp_le_exp.2 (by nlinarith)
  classical
  have := mul_pos pc pw
  simp only [e, unitLoads_κ, indicator_apply, unitBand, mem_preimage, mem_Icc, mem_Ico, Z.pos_mul] at near ⊢
  obtain ⟨a, b⟩ := abs_le.1 pos
  clear * - near a b this
  refine add_le_add ?_ ?_ <;> split_ifs <;> norm_num <;> grind

theorem fineOn {Z' : Flow} {q : Onto Z Z'} {j N k n : ℕ} [NeZero N] (f : (unitLoads Z 1).Fine q j (B.marks N k n)) :
    FineOn q j ((unitBand Z 0).indicator (B.marks N k n ())) := by
  obtain ⟨e, i, s, l⟩ := f.steady
  refine ⟨Loads.Picks.isMarking (W := unitLoads Z 1) ⟨(f.measurable ()).indicator (band_measurableSet ..), fun ζ => by
    by_cases h : ζ ∈ unitBand Z 0 <;> simp [h]⟩ f.1 fun _ m _ => f.support m, e, i, s.trans (exp_le_exp.2 (by linarith [sqrt_nonneg j])),
    fun ζ u d => le_trans ?_ (l () (by simp) ζ u d)⟩
  by_cases a : ζ ∈ unitBand Z 0 <;> by_cases b : ζ * u ∈ unitBand Z 0 <;> simp [a, b, d2_zero, d2_comm 0, B.norm_marks_le]
  exact le_add_of_le_of_nonneg (B.norm_marks_le ..) (d2_nonneg ..)

end FiniteCoverTheory.FrobeniusIntegralMatrices.Box
