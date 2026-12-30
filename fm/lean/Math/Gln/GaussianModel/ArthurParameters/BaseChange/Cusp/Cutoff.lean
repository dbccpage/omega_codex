import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.IwasawaHeight

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArthurParameters.Change.Cusp
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place arch cube Idele)
open scoped AdeleRing Pointwise MatrixGroups ENNReal
variable {ι ι' n R S E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
theorem row_le {A : Type} [CommRing A] [LinearOrder A] [IsStrictOrderedRing A] {x : ι → A} (pos : ∀ j, 0 ≤ x j) (i) : ∑ j, C.A i j * x j ≤ 2 * x i := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simpa using Finset.sum_nonpos fun (j : {j // j ≠ i}) _ => mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 (C.finite.offDiag_nonpos i j j.2.symm)) (pos j)

theorem reg_pos (i) : 0 < C.reg i := by
  suffices 0 ≤ C.reg from pos_of_mul_pos_right ((C.A_reg_pos i).trans_le (row_le (C := C) this i)) zero_le_two
  refine negPart_eq_zero.1 (by_contra fun ne => ?_)
  obtain ⟨j, p, q⟩ := exists_apply_pos (C := C.dual) (negPart_nonneg _) ne
  have r : C.A j ⬝ᵥ C.reg⁺ ≤ _ := row_le (C := C) (posPart_nonneg C.reg) j
  have s := C.A_reg_pos j
  rw [← posPart_sub_negPart C.reg, dotProduct_sub] at s
  rw [show C.reg⁺ j = 0 from posPart_eq_zero.2 (negPart_pos_iff.1 p).le] at r
  linarith [q.trans_eq (dotProduct_comm _ (C.A j))]

variable (C) in
theorem exists_cutoff : ∃ τ : (ι → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ ∧ HasCompactSupport τ ∧ τ 0 = 1 ∧ ∀ T > 0, ∀ x x' : Bool → ι → ℝ,
    (∀ b i, |x' b i - x b i| ≤ T / 2) → (∀ b i, -T ≤ pair (x b) (C.A i)) → (∀ b c i, T < pair (x b) (C.A i) → x b i ≤ x c i) →
      (∀ i, (∀ b, T < pair (x b) (C.A i)) → x' true i = x' false i) → τ (T⁻¹ • x' true) = τ (T⁻¹ • x' false) := by
  obtain ⟨ρ, pos, one⟩ : ∃ ρ : ι → ℝ, (∀ i, 0 < ρ i) ∧ ∀ i, pair ρ (C.A i) = 1 :=
    ⟨(C.A.det : ℝ)⁻¹ • (fun i => (C.reg i : ℝ)), fun i => mul_pos (inv_pos.2 (Int.cast_pos.2 C.finite.det_pos)) (Int.cast_pos.2 (reg_pos i)),
      fun i => by rw [pair_smul, pair_cast, A_reg, inv_mul_cancel₀ (Int.cast_ne_zero.2 C.finite.det_pos.ne')]⟩
  have half (i) : 1 ≤ 2 * ρ i := (one i).ge.trans (row_le (C := C) (pos · |>.le) i)
  have edge {x : ι → ℝ} {a} (le : ∀ j, x j ≤ a * ρ j) (i) : a - pair x (C.A i) ≤ 2 * (a * ρ i - x i) :=
    le_of_eq_of_le (b := pair (a • ρ - x) (C.A i)) (by rw [pair_sub, pair_smul, one, mul_one]) (row_le (C := C) (fun j => sub_nonneg.2 (le j)) i)
  have max {x : ι → ℝ} {a} (h : ∀ i, a < pair x (C.A i) → x i ≤ a * ρ i) (i) : x i ≤ a * ρ i := by
    obtain ⟨j, le⟩ := @Finite.exists_max _ _ _ ⟨i⟩ _ fun j => x j / ρ j
    have := edge (fun k => (div_le_iff₀ (pos k)).1 (le k)) j
    rw [div_mul_cancel₀ _ (pos j).ne'] at this
    exact (div_le_iff₀ (pos i)).1 ((le i).trans (le_of_not_gt fun lt => lt.not_ge ((div_le_iff₀ (pos j)).2 (h j (by linarith)))))
  obtain ⟨M, two, big⟩ := (Set.finite_range (6 * ρ ·)).bddAbove.exists_ge 2
  let φ : ContDiffBump (0 : ℝ) := ⟨M, M + 1, by linarith, by linarith⟩
  have supp {x : ι → ℝ} (ne : ∏ i, φ (x i / ρ i) ≠ 0) (i) : |x i| ≤ (M + 1) * ρ i := by
    have := φ.support_eq.le (Finset.prod_ne_zero_iff.1 ne i (by simp))
    exact le_of_lt (by simpa [abs_of_pos (pos i), div_lt_iff₀ (pos i)] using this)
  refine ⟨fun x => ∏ i, φ (x i / ρ i), contDiff_prod fun i _ => φ.contDiff.comp (by fun_prop),
    .of_support_subset_isCompact (isCompact_pi_infinite fun _ => isCompact_Icc) fun x ne i => abs_le.1 (supp ne i),
    by simp [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)], fun T pT x x' near low le eq => ?_⟩
  replace near (b i) := abs_le.1 ((near b i).trans (show _ ≤ T * ρ i by nlinarith [half i]))
  by_cases! h : ∀ b, ∏ i, φ ((T⁻¹ • x' b) i / ρ i) = 0
  · exact (h _).trans (h _).symm
  obtain ⟨c, ne⟩ := h
  have box (b) : ∀ i, x b i ≤ (M + 2) * T * ρ i := max fun i lt => by
    linarith [le b c i (by nlinarith), near c i, (inv_mul_le_iff₀ pT).1 (abs_le.1 (supp ne i)).2]
  refine Finset.prod_congr rfl fun i _ => ?_
  have deep (b) (l : (M - 1) * T * ρ i ≤ x b i) : T < pair (x b) (C.A i) := by linarith [edge (box b) i, mul_le_mul_of_nonneg_left (big _ ⟨i, rfl⟩) pT.le]
  by_cases! h : ∃ b, (M - 1) * T * ρ i ≤ x b i
  · obtain ⟨b, l⟩ := h
    simp only [Pi.smul_apply, eq i fun c => deep c (l.trans (le b c i (deep b l)))]
  suffices ∀ b, φ ((T⁻¹ • x' b) i / ρ i) = 1 by rw [this, this]
  refine fun b => φ.one_of_mem_closedBall ?_
  have : -x b i ≤ T * ρ i := max (x := -x b) (fun i lt => (low b i).not_gt (by simpa [pair_apply, lt_neg] using lt) |>.elim) i
  have : |x' b i| ≤ T * (M * ρ i) := abs_le.2 ⟨by nlinarith [near b i, mul_pos pT (pos i)], by linarith [near b i, h b]⟩
  simpa [abs_of_pos (pos i), abs_of_pos pT, div_le_iff₀ (pos i), inv_mul_le_iff₀ pT]

end ArthurParameters.Change.Cusp
