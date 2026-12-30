import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.UnipotentBoxIntegrals
set_option autoImplicit false
set_option linter.all false
open MeasureTheory Matrix Filter Metric
open scoped Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitInversionFormula
open ArtinGalois.EllipticWhittakerLocal.QL (Tri)
variable {x : LocalCorrespondence.LF}
local instance instBorelSpaceK_artinConjecture_2 : BorelSpace x.K := ⟨rfl⟩
variable {χ : AddChar x.K Circle}
theorem superdiagonalSum_one₆ {n : ℕ} : su (1 : Matrix (Fin n) (Fin n) x.K) = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact one_apply_ne (Fin.ne_of_lt (Fin.lt_def.2 (by omega)))
  · rfl
theorem su_B4_eq_add_last_localField {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) x.K} {c r : Fin (n + 1) → x.K} {d : x.K} :
    su (B4 A c r d) = su A + c (Fin.last n) := su_B4_eq_add_last
theorem box_borderedMatrix_iff {t : ℕ → x.K} {n : ℕ} {A : Matrix (Fin n) (Fin n) x.K} {c r : Fin n → x.K} {d : x.K} :
    Q0 χ t (B4 A c r d) ↔ Q0 χ t A ∧ c = 0 ∧ (∀ j, r j ∈ Ann χ (t (n + 1))) ∧ d - 1 ∈ Ann χ (t (n + 1)) := by
  constructor
  · refine fun h => ⟨fun i j => ?_, funext fun i => ?_, fun j => ?_, ?_⟩
    · simpa [Matrix.one_apply] using h i.castSucc j.castSucc
    · simpa [Fin.castSucc_lt_last] using h i.castSucc (Fin.last n)
    · simpa [Matrix.one_apply, not_lt.2 (Fin.le_last _), (Fin.castSucc_lt_last j).ne'] using h (Fin.last n) j.castSucc
    · simpa using h (Fin.last n) (Fin.last n)
  · rintro ⟨h, rfl, hr, hd⟩ i j
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => simpa using hd
      | cast j => simpa [Matrix.one_apply, not_lt.2 (Fin.le_last _), (Fin.castSucc_lt_last j).ne'] using hr j
    | cast i =>
      cases j using Fin.lastCases with
      | last => simp [Fin.castSucc_lt_last]
      | cast j => simpa [Matrix.one_apply] using h i j
theorem inv_k {n : ℕ} {r : Fin n → x.K} {d : x.K} (hd : d ≠ 0) :
    B4 (1 : Matrix (Fin n) (Fin n) x.K) 0 (-(d⁻¹ • r)) d⁻¹ * B4 1 0 r d = 1 := by
  rw [borderedMatrix_mul, ← borderedMatrix_one]
  congr 1
  · refine Matrix.ext fun i j => ?_
    simp
  · simp
  · funext j; simp
  · simp [inv_mul_cancel₀ hd]
theorem UQ_B4_mul_B4_iff {t : ℕ → x.K} {n : ℕ} {r : Fin n → x.K} {d : x.K} (hd : d ≠ 0) (hr : ∀ j, r j ∈ Ann χ (t (n + 1)))
    (hd' : d - 1 ∈ Ann χ (t (n + 1))) (h : Matrix (Fin n) (Fin n) x.K) (c : Fin n → x.K) :
    MemUnipotentMulBox χ t (B4 h c 0 1 * B4 1 0 r d) ↔ MemUnipotentMulBox χ t h := by
  constructor
  · rintro ⟨u, q, hu, hq, e⟩
    obtain ⟨u', y, ru, du, rfl⟩ := exists_eq_borderedMatrix u
    obtain ⟨q', cq, rq, dq, rfl⟩ := exists_eq_borderedMatrix q
    obtain ⟨hu', rfl, rfl⟩ := UT_B4_iff.1 hu
    obtain ⟨hq', rfl, -, -⟩ := box_borderedMatrix_iff.1 hq
    refine ⟨u', q', hu', hq', ?_⟩
    rw [← d1_k q', ← Matrix.mul_assoc, borderedMatrix_mul_blockDiagonal, Matrix.zero_vecMul] at e
    have er : r = rq ∧ d = dq := by
      constructor
      · funext j; simpa [borderedMatrix_mul] using congrFun (congrFun e (Fin.last n)) j.castSucc
      · simpa [borderedMatrix_mul] using congrFun (congrFun e (Fin.last n)) (Fin.last n)
    obtain ⟨rfl, rfl⟩ := er
    have e2 := congrArg (· * B4 1 0 (-(d⁻¹ • r)) d⁻¹) e
    simp only [Matrix.mul_assoc, mul_eq_one_comm.1 (inv_k (r := r) hd), Matrix.mul_one] at e2
    refine Matrix.ext fun i j => ?_
    simpa using congrFun (congrFun e2 i.castSucc) j.castSucc
  · rintro ⟨u, q, hu, hq, rfl⟩
    refine ⟨B4 u c 0 1, B4 q 0 r d, UT_B4_iff.2 ⟨hu, rfl, rfl⟩, box_borderedMatrix_iff.2 ⟨hq, rfl, hr, hd'⟩, ?_⟩
    rw [← d1_k q, ← Matrix.mul_assoc, borderedMatrix_mul_blockDiagonal, Matrix.zero_vecMul]
theorem last_row_mem_Ann_of_UQ_B4 {t : ℕ → x.K} {n : ℕ} {A : Matrix (Fin n) (Fin n) x.K} {c r : Fin n → x.K} {d : x.K}
    (h : MemUnipotentMulBox χ t (B4 A c r d)) : (∀ j, r j ∈ Ann χ (t (n + 1))) ∧ d - 1 ∈ Ann χ (t (n + 1)) := by
  obtain ⟨u, q, hu, hq, e⟩ := h
  obtain ⟨u', y, ru, du, rfl⟩ := exists_eq_borderedMatrix u
  obtain ⟨q', cq, rq, dq, rfl⟩ := exists_eq_borderedMatrix q
  obtain ⟨hu', rfl, rfl⟩ := UT_B4_iff.1 hu
  obtain ⟨-, -, h1, h2⟩ := box_borderedMatrix_iff.1 hq
  have e1 : r = rq := funext fun j => by simpa [borderedMatrix_mul] using congrFun (congrFun e (Fin.last n)) j.castSucc
  have e2 : d = dq := by simpa [borderedMatrix_mul] using congrFun (congrFun e (Fin.last n)) (Fin.last n)
  subst e1 e2; exact ⟨h1, h2⟩
theorem J_congr {ν : Measure x.K} {t t' : ℕ → x.K} {n : ℕ} (e : ∀ j < n, t j = t' j) :
    Box t n = Box t' n ∧ vol ν t n = vol ν t' n := by
  simp only [Box, vol, fun p : Tri n => e p.1.2 p.1.2.isLt, and_self]
theorem UQ_congr_of_eq_on_le {t t' : ℕ → x.K} {n : ℕ} (e : ∀ j ≤ n, t j = t' j) (h : Matrix (Fin n) (Fin n) x.K) :
    MemUnipotentMulBox χ t h ↔ MemUnipotentMulBox χ t' h := by
  simp only [MemUnipotentMulBox, Q0, fun i : Fin n => e (i + 1) i.isLt]
theorem vol_succ (ν : Measure x.K) (t : ℕ → x.K) (n : ℕ) :
    vol ν t (n + 1) = vol ν t n * (ν.real (closedBall (0 : x.K) ‖t n‖) : ℂ) ^ n := by
  rw [vol, ← Fintype.prod_equiv (strictTriangleSuccEquiv n) _ _ (fun _ => rfl), Fintype.prod_sum_type]
  simp [strictTriangleSuccEquiv, vol]
theorem conj_chi (a : x.K) : conj (χ a : ℂ) = (χ (-a) : ℂ) := by
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
theorem chi_sum {ι : Type} [Fintype ι] (f : ι → x.K) : (χ (∑ i, f i) : ℂ) = ∏ i, (χ (f i) : ℂ) := by
  classical
  refine Finset.induction_on (motive := fun s => (χ (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (χ (f i) : ℂ)) Finset.univ ?_ ?_
  · simp
  · intro a s ha h; rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, Circle.coe_mul, h]
theorem chi_add (a b : x.K) : (χ (a + b) : ℂ) = (χ a : ℂ) * (χ b : ℂ) := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]
theorem exists_big (R : ℝ) : ∃ s : x.K, R ≤ ‖s‖ := by
  obtain ⟨s, hs⟩ := NormedField.exists_lt_norm x.K R; exact ⟨s, hs.le⟩
open Classical in
theorem main (hc : Continuous χ) (hne : χ ≠ 1) (ν : Measure x.K) [ν.IsAddHaarMeasure] : ∀ (n : ℕ)
    (W : Matrix (Fin (n + 1)) (Fin (n + 1)) x.K → ℂ), IsSmoothWhittakerOnMatrices χ W → ∀ R : ℝ, ∃ t : ℕ → x.K, (∀ j, R ≤ ‖t j‖) ∧
      Monotone (fun j => ‖t j‖) ∧ ∀ h : Matrix (Fin n) (Fin n) x.K, J χ ν t W (B4 h 0 0 1) =
        if MemUnipotentMulBox χ t h then vol ν t (n + 1) * W (B4 h 0 0 1) else 0 := by
  intro n
  induction n with
  | zero =>
    intro W hW R
    obtain ⟨s, hs⟩ := exists_big (x := x) R
    refine ⟨fun _ => s, fun _ => hs, monotone_const, fun h => ?_⟩
    have : IsEmpty (Tri 1) := ⟨fun p => absurd p.2 (by simp [Subsingleton.elim p.1.1 p.1.2])⟩
    have hb : ∀ b : Tri 1 → x.K, U b = 1 := fun b => Matrix.ext fun i j => by
      obtain rfl := Subsingleton.elim i j; simp [U]
    rw [if_pos ⟨1, 1, IsUpperUnitriangularMatrix₄.one, fun i => i.elim0, Subsingleton.elim _ _⟩]
    simp [J, vol, Box, hb, superdiagonalSum_one₆, Measure.pi_of_empty, measureReal_def]
  | succ n ih =>
    intro W hW R
    have hW' := hW.d1
    obtain ⟨t', ht', mt', hJ⟩ := ih _ hW' R
    obtain ⟨V, hV, hVk⟩ := hW'.sm
    have hev : ∀ᶠ k in 𝓝 (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) x.K),
        ∀ b ∈ Box t' (n + 1), (U b).adjugate * k * U b ∈ V := by
      refine (Box_cpt t' (n + 1)).eventually_forall_of_forall_eventually fun b _ => ?_
      have hcont : Continuous fun z : Matrix (Fin (n + 1)) (Fin (n + 1)) x.K × (Tri (n + 1) → x.K) =>
          (U z.2).adjugate * z.1 * U z.2 :=
        (((U_cont.comp continuous_snd).matrix_adjugate).mul continuous_fst).mul (U_cont.comp continuous_snd)
      refine hcont.continuousAt.eventually_mem ?_
      simpa [adjugate_mul, U_det] using hV
    have hnear : ∀ᶠ p in 𝓝 ((0, 1) : (Fin n → x.K) × x.K),
        (∀ b ∈ Box t' (n + 1), (U b).adjugate * B4 1 0 p.1 p.2 * U b ∈ V) ∧ p.2 ≠ 0 := by
      refine Eventually.and ?_ (continuous_snd.continuousAt.eventually_ne one_ne_zero)
      refine ((continuous_borderedMatrix continuous_const continuous_const continuous_fst continuous_snd).tendsto' _ _ ?_).eventually hev
      exact borderedMatrix_one
    obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 hnear
    obtain ⟨R', hR'⟩ := Ann_small hne (Metric.ball_mem_nhds (0 : x.K) ε0)
    obtain ⟨s, hs⟩ := exists_big (x := x) (max (max R R') ‖t' n‖)
    simp only [max_le_iff] at hs
    obtain ⟨⟨hsR, hsR'⟩, hsn⟩ := hs
    set t : ℕ → x.K := fun j => if j ≤ n then t' j else s
    have et : ∀ j ≤ n, t j = t' j := fun j h => if_pos h
    have es : t (n + 1) = s := if_neg (by omega)
    refine ⟨t, fun j => by simp only [t]; split_ifs <;> [exact ht' j; exact hsR], fun i j hij => ?_, fun h => ?_⟩
    · show ‖t i‖ ≤ ‖t j‖
      simp only [t]; split_ifs
      · exact mt' hij
      · exact (mt' (by assumption : i ≤ n)).trans hsn
      · omega
      · rfl
    obtain ⟨eB, ev⟩ := J_congr (ν := ν) fun j (hj : j < n + 1) => et j (by omega)
    have key : ∀ b : Tri (n + 2) → x.K, conj (χ (su (U b)) : ℂ) * W (B4 h 0 0 1 * U b) =
        (conj (χ (su (U fun p => b (strictTriangleSuccEquiv _ (.inl p)))) : ℂ) * W (B4 (h * U fun p => b (strictTriangleSuccEquiv _ (.inl p))) 0 0 1)) *
          ∏ i, (χ ((h (Fin.last n) i - (Pi.single (Fin.last n) 1 : Fin (n + 1) → x.K) i) * b (strictTriangleSuccEquiv _ (.inr i))) : ℂ) := by
      intro b
      rw [U_split b, d1_mul, su_B4_eq_add_last_localField, borderedMatrix_eq_column_mul_blockDiagonal, hW.wl _ _ (UT_B4_iff.2 ⟨IsUpperUnitriangularMatrix₄.one, rfl, rfl⟩), su_B4_eq_add_last_localField, superdiagonalSum_one₆, zero_add,
        conj_chi, conj_chi]
      rw [← chi_sum]
      simp only [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [neg_add, sub_eq_add_neg (G := x.K), chi_add, chi_add]
      ring
    have hJ' : J χ ν t W (B4 h 0 0 1) = J χ ν t (fun M => W (B4 M 0 0 1)) h *
        ∏ i, ∫ c in closedBall (0 : x.K) ‖t (n + 1)‖,
          (χ ((h (Fin.last n) i - (Pi.single (Fin.last n) 1 : Fin (n + 1) → x.K) i) * c) : ℂ) ∂ν := by
      rw [J, setIntegral_congr_fun (Box_cpt t _).isClosed.measurableSet fun b _ => key b]
      exact J_split ν t (fun b => conj (χ (su (U b)) : ℂ) * W (B4 (h * U b) 0 0 1)) (fun i c => (χ ((h (Fin.last n) i - (Pi.single (Fin.last n) 1 : Fin (n + 1) → x.K) i) * c) : ℂ))
    rw [hJ', es]
    simp only [ball_int hc]
    obtain ⟨A, c, r, d, rfl⟩ := exists_eq_borderedMatrix h
    by_cases hv : (∀ j, r j ∈ Ann χ s) ∧ d - 1 ∈ Ann χ s
    swap
    · rw [if_neg fun k => hv (es ▸ last_row_mem_Ann_of_UQ_B4 k)]
      apply mul_eq_zero_of_right
      rw [Finset.prod_eq_zero_iff]
      by_contra hn; simp only [Finset.mem_univ, true_and, not_exists] at hn
      refine hv ⟨fun j => ?_, ?_⟩
      · simpa [Pi.single_apply, (Fin.castSucc_lt_last j).ne] using Set.mem_of_indicator_ne_zero (hn j.castSucc)
      · simpa using Set.mem_of_indicator_ne_zero (hn (Fin.last n))
    have hvs : ∀ i, B4 A c r d (Fin.last n) i - (Pi.single (Fin.last n) 1 : Fin (n + 1) → x.K) i ∈ Ann χ s := by
      intro i
      cases i using Fin.lastCases with
      | last => simpa using hv.2
      | cast j => simpa [Pi.single_apply, (Fin.castSucc_lt_last j).ne] using hv.1 j
    simp only [Set.indicator_of_mem (hvs _), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hp : (r, d) ∈ ball ((0, 1) : (Fin n → x.K) × x.K) ε := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff ε0, dist_eq_norm]
      exact ⟨fun j => hR' s hsR' (hv.1 j), by simpa using hR' s hsR' hv.2⟩
    obtain ⟨hk, hd⟩ := hε _ hp
    obtain ⟨A', c', eA⟩ : ∃ A' c', B4 A c r d = B4 A' c' 0 1 * B4 1 0 r d := by
      refine ⟨A - of (fun i j => c i * (d⁻¹ * r j)), d⁻¹ • c, ?_⟩
      rw [borderedMatrix_mul]; congr 1
      · refine Matrix.ext fun i j => ?_
        simp; field_simp; ring
      · funext i; simp [hd]
      · funext j; simp
      · simp
    rw [eA, show MemUnipotentMulBox χ t (B4 A' c' 0 1 * B4 1 0 r d) ↔ MemUnipotentMulBox χ t' A' from (UQ_B4_mul_B4_iff hd (es ▸ hv.1) (es ▸ hv.2) A' c').trans
      (UQ_congr_of_eq_on_le et A')]
    have hk' : ∀ M, ∀ b ∈ Box t' (n + 1), W (B4 (M * B4 1 0 r d * U b) 0 0 1) = W (B4 (M * U b) 0 0 1) := by
      intro M b hb
      have := hVk (M * U b) _ (hk b hb)
      rwa [Matrix.mul_assoc M (U b), ← Matrix.mul_assoc (U b), ← Matrix.mul_assoc (U b), mul_adjugate, U_det, one_smul,
        Matrix.one_mul, ← Matrix.mul_assoc] at this
    have h0 : ∀ M, W (B4 (M * B4 1 0 r d) 0 0 1) = W (B4 M 0 0 1) := fun M => by
      have := hk' M 0 fun p _ => by simp
      rwa [show U (0 : Tri (n + 1) → x.K) = 1 by ext i j; simp [U, Matrix.one_apply], Matrix.mul_one, Matrix.mul_one] at this
    have hl : ∀ M, W (B4 (B4 A' c' 0 1 * M) 0 0 1) =
        (χ (su (B4 (1 : Matrix (Fin n) (Fin n) x.K) c' 0 1)) : ℂ) * W (B4 (B4 A' 0 0 1 * M) 0 0 1) := fun M => by
      rw [borderedMatrix_eq_column_mul_blockDiagonal (A := A'), Matrix.mul_assoc]; exact hW'.wl _ _ (UT_B4_iff.2 ⟨IsUpperUnitriangularMatrix₄.one, rfl, rfl⟩)
    have : J χ ν t (fun M => W (B4 M 0 0 1)) (B4 A' c' 0 1 * B4 1 0 r d) =
        (χ (su (B4 (1 : Matrix (Fin n) (Fin n) x.K) c' 0 1)) : ℂ) * J χ ν t' (fun M => W (B4 M 0 0 1)) (B4 A' 0 0 1) := by
      simp only [J, eB, ← integral_const_mul]
      refine setIntegral_congr_fun (Box_cpt t' _).isClosed.measurableSet fun b hb => ?_
      simp only [hk' _ b hb, hl]; ring
    rw [this, hJ A', vol_succ ν t (n + 1), ev, es, h0]
    conv_rhs => rw [← Matrix.mul_one (B4 A' c' 0 1), hl, Matrix.mul_one]
    split_ifs <;> ring
end ArtinGaloisProofs.SplitInversionFormula
