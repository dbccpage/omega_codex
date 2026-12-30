import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.InvariantSums
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Tameness

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc MumfordTateTateForms.LU
open MumfordTateTateForms (slotwiseTensorAction ee)
open MvPowerSeries (coeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
variable [NumberField K] {A : Arith} {k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {z : Φ.T}
open Cx
namespace DegreeOnePointIndex
theorem exists_matrix_map_eq_transpose_mul_diagonal_mul (hz : z ∈ c.Z) (j) (a : (c.X j).G → PS n K) (i : IsInvariantOnSheets (c.X j) z a) : ∃ Q : Matrix (c.Gx.ι j) (c.Gx.ι j) (PS n K),
    Q.map toC = (c.SheetFrameMatrix z j)ᵀ * (diagonal (fun σ => toC (a (c.eG j σ))) * c.SheetFrameMatrix z j) := by
  choose Q h using fun y x => inv_K (c.X j) z c.st (c.Z_finite_nonempty_le.2.2 z hz) a i ((c.fr j).b (c.eG j y) * (c.fr j).b (c.eG j x))
  refine ⟨.of Q, Matrix.ext fun y x => (h y x).trans ?_⟩
  rw [← (c.eG j).sum_comp, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [diagonal_mul, map_mul, Subring.coe_mul, chartSeries_extendZero_mul c.std.2.1 z ((c.X j).an _ (Subtype.prop _)) ((c.X j).an _ (Subtype.prop _)), mul_left_comm]; rfl
theorem isUnit_sheet_basis_matrix (hz : z ∈ c.Z) (j) : IsUnit (c.SheetFrameMatrix z j) := let ⟨_, h⟩ := isUnit_branchMatrix_and_growth hz; (h j 0 _ le_rfl).1
theorem unit_K {ι : Type} [Fintype ι] [DecidableEq ι] {t : Matrix ι ι K} (h : IsUnit (t.map (algebraMap K ℂ))) : IsUnit t := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h ⊢
  exact fun e => h (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, e, map_zero])
theorem hurwitz_series_base_case (Hu : NodeJetsHurwitzStatement) {M N : ℕ} (p : N ≠ 0) (s) : Hur (n := n) M N s 0 := by
  simpa using (Hu n M N p).2.2.2.2.2.1 Unit ∅ 0 0 s 0 (by simp) (by simp)
variable {o : BoxSides c.b (Fin n)} {ι : ExponentialSizeIndexSets c.b}
theorem shM_one (j) (t) (e : ∀ σ, t j σ = 1) : shM (ι := ι) (κ := ι) o t j = 1 := by
  ext ⟨y, σ, q⟩ ⟨y', σ', q'⟩
  rw [shM, e, one_apply, apply_ite (jm _), show jm (o.e j) (1 : PS n ℂ) = 1 from (jH _).map_one, show jm (o.e j) (0 : PS n ℂ) = 0 from (jH _).map_zero]
  by_cases a : y = y' <;> by_cases b : σ = σ' <;> simp [one_apply, a, b]
theorem lift (Hu : NodeJetsHurwitzStatement) (hz : z ∈ c.Z) (j) (τ : ∀ j, (c.X j).G → Matrix (ι.ι j) (ι.ι j) (PS n K)) {m N s s' t S : ℕ} {H : ℝ} (p : N ≠ 0) (om : ∀ i, o.e j i ≤ m)
    (i : IsInvariantOnSheets (c.X j) z (τ j)) (a : ∀ σ y x, Hur (n * m) N s (toC (τ j σ y x))) (b : ∀ σ x, Hur (n * m) N s' (c.SheetFrameMatrix z j σ x)) (cd : card (c.X j).G ≤ N ^ t)
    (e : S = s' + (s + s') + t) (bd : ((S + 1) * ((n * m : ℕ) + 1) * N : ℝ) ^ (2 * (n * m + S)) ≤ Real.exp H) :
    ∃ Q : Matrix ((ι.mul (c.Gx.mul o.ix)).ι j) ((ι.mul (c.Gx.mul o.ix)).ι j) (𝓞 K), HasEntriesOfHouseLe H Q ∧ (up Q).map (algebraMap K ℂ) = ((N ^ (n * m + S) * (n * m).factorial : ℕ) : ℂ) •
      ((1 : Matrix (ι.ι j) (ι.ι j) ℂ) ⊗ₖ via (jH (o.e j)) (c.SheetFrameMatrix z j)ᵀ * (shM o (fun j σ => (τ j (c.eG j σ)).map toC) j * S₁ ι z o j)) := by
  obtain ⟨-, -, -, h₁, -, h₂, h₃⟩ := Hu n (n * m) N p
  choose u hu using fun y x => exists_matrix_map_eq_transpose_mul_diagonal_mul hz j (τ j · y x) fun s q σ => by simp only [i s q σ]
  have hH : ∀ y x q q', Hur (n * m) N S (toC (u y x q q')) := fun y x q q' => by
    have := h₂ _ Finset.univ (fun _ => 1) _ _ t (fun σ _ => h₁ _ _ _ _ (b σ q) (h₁ _ _ _ _ (a (c.eG j σ) y x) (b σ q'))) (by
      simpa [card_congr (c.eG j)] using (Nat.cast_le (α := ℤ)).2 cd)
    rw [e, show toC (u y x q q') = _ from congrFun₂ (hu y x) q q', Matrix.mul_apply]
    simpa only [diagonal_mul, one_smul, transpose_apply] using this
  have : ∀ y x : (ι.mul (c.Gx.mul o.ix)).ι j, ∃ w : 𝓞 K, (w : K) = (N ^ (n * m + S) * (n * m).factorial : ℕ) * via (jH (o.e j)) (u y.1 x.1) y.2 x.2 ∧
      ∀ σ : K →+* ℂ, ‖σ w‖ ≤ Real.exp H := fun y x => by
    change ∃ w : 𝓞 K, (w : K) = _ * coeff _ (_ * _) ∧ _
    rw [MvPowerSeries.coeff_mul_monomial]
    split_ifs
    · exact (h₃ K S _ _ (hH _ _ _ _) (deg_mon om _ _)).imp fun w h => ⟨by rw [mul_one]; exact h.1, fun σ => (h.2 σ).trans bd⟩
    · exact ⟨0, by simp, fun σ => by simpa using (Real.exp_pos H).le⟩
  choose Q h h' using this
  refine ⟨.of Q, h', Matrix.ext fun y x => ?_⟩
  rw [Matrix.smul_apply, one_kronecker_mul_apply]
  simp only [mul_one_kronecker_apply_of_blocks (fun a i => via (jH (o.e j)) (diagonal fun σ => (τ j (c.eG j σ)).map toC a i)) (shM_eq (o := o) (fun j σ => (τ j (c.eG j σ)).map toC) j), sh_one]
  refine (congrArg (algebraMap K ℂ) (h y x)).trans ((map_mul ..).trans (congrArg₂ _ (map_natCast ..) ?_))
  refine (congrFun₂ (via_map (o.e j) (u y.1 x.1)) y.2 x.2).trans ?_
  rw [hu, via_mul, via_mul]; rfl
theorem num {τ X n m s s' t S N E : ℕ} {H : ℝ} (e : S = s' + (s + s') + t) (p : 8 * E ^ 2 ≤ τ) (q : 2 ≤ E) (a : n ≤ E) (b : 2 * s' + t ≤ E * τ ^ 2) (x : X = m + s + τ ^ 2)
    (d : n * m + 1 ≤ 2 ^ (E * τ ^ 2)) (f : s ≤ 2 ^ (E * τ ^ 2)) (u : N ≤ 2 ^ (E * τ ^ 2)) (h : (X * τ ^ 3 : ℕ) ≤ H) :
    ((S + 1) * ((n * m : ℕ) + 1) * N : ℝ) ^ (2 * (n * m + S)) ≤ Real.exp H := by
  have t1 : 1 ≤ τ := by nlinarith
  have y : 2 ≤ E * τ ^ 2 := by nlinarith
  have s1 : S + 1 ≤ 2 ^ (E * τ ^ 2) * 2 ^ (E * τ ^ 2) := by
    have := Nat.lt_two_pow_self (n := E * τ ^ 2)
    nlinarith
  have s2 : n * m + S ≤ E * X := by
    have := Nat.mul_le_mul_right m a
    have := Nat.mul_le_mul_right s (show 1 ≤ E by omega)
    rw [x, mul_add, mul_add]; omega
  have : ((S + 1) * (n * m + 1) * N) ^ (2 * (n * m + S)) ≤ 2 ^ (X * τ ^ 3) := by
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul s1 d) u) _).trans ?_
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_mul]
    refine Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 s2)).trans ?_)
    calc _ = X * τ ^ 2 * (8 * E ^ 2) := by ring
      _ ≤ X * τ ^ 2 * τ := Nat.mul_le_mul_left _ p
      _ = _ := by ring
  exact le_trans (by exact_mod_cast this) ((two_exp _).trans (Real.exp_le_exp.2 h))
theorem invariantSheetMapsLow_of_node_jets (Hu : NodeJetsHurwitzStatement) (H₀ : NodeJetsExist) : c.InvariantSheetMapsLow := fun z hz o ι τ m s N H N0 O L h => by
  have := Fact.mk c.std.1
  obtain ⟨D⟩ := H₀ K₀ n g l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 z (c.Z_finite_nonempty_le.2.2 z hz)
  suffices ∀ᶠ j in c.UU, ∃ (t : Matrix _ _ K) (P Q : Matrix _ _ (𝓞 K)), IsUnit t ∧ IsUnit (up P) ∧ up P * t = up Q ∧ HasEntriesOfHouseLe (H j) P ∧ HasEntriesOfHouseLe (H j) Q ∧
      S₁ ι z o j * t.map (algebraMap K ℂ) = shM o (fun j σ => (τ j (c.eG j σ)).map toC) j * S₁ ι z o j by
    obtain ⟨U, hU, e⟩ := this.exists_mem
    choose! t P Q e using e
    exact ⟨t, P, Q, mem_of_superset hU e⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 4 * (3 * c.lam) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = n + 2 + 4 * c.lam := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 2 + b + (2 * (c.C₀ * a ^ 2) + c.C₀ * a) + (N + D.N * ((c.C₀ * a + 1) * b)) := ⟨_, rfl⟩
  filter_upwards [h, O, O.log, L, c.N_two, c.Q_two c.lam, c.τ_top.eventually_ge_atTop (8 * E ^ 2), c.τ_pos] with j ⟨h₁, h₂, h₃⟩ O lg L ⟨n₁, n₂⟩ q τ₁ τ₀
  rw [← ha] at n₁ n₂
  rw [← hb] at lg
  have D2 := D.two
  have l1 : 1 ≤ lb (n * m j) := Nat.le_log_of_pow_le one_lt_two (by omega)
  obtain ⟨w, hw⟩ : ∃ w, w = (c.C₀ * c.ν j + 1) * lb (n * m j) := ⟨_, rfl⟩
  have w2 : 2 ≤ N ^ c.τ j * D.N ^ w := le_mul_of_one_le_of_le (Nat.pos_of_ne_zero (pow_ne_zero _ N0)) (D2.trans (Nat.le_self_pow (by rw [hw]; positivity) _))
  have p : N ^ c.τ j * D.N ^ w ≠ 0 := by omega
  have tt : c.τ j ≤ c.τ j ^ 2 := Nat.le_self_pow two_ne_zero _
  have le : ∀ {x y}, x ≤ y * c.τ j → y ≤ E → 2 ^ x ≤ 2 ^ (E * c.τ j ^ 2) := fun u v => Nat.pow_le_pow_right two_pos (u.trans (Nat.mul_le_mul v tt))
  have bd := num (H := H j) (n := n) (m := m j) (s := s j) (s' := c.C₀ * c.ν j ^ 2 + 1) (t := c.C₀ * a * c.τ j) (N := N ^ c.τ j * D.N ^ w) rfl τ₁ (by omega) (by omega) (by
      exact ((add_le_add (Nat.mul_le_mul_left 2 (add_le_add (Nat.mul_le_mul_left c.C₀ (Nat.pow_le_pow_left n₂ 2)) (τ₀.trans_le tt))) (Nat.mul_le_mul_left (c.C₀ * a) tt)).trans_eq
        (by ring)).trans (Nat.mul_le_mul_right (c.τ j ^ 2) (show 2 + (2 * (c.C₀ * a ^ 2) + c.C₀ * a) ≤ E by omega))) rfl
    (le_trans (by have := Nat.lt_pow_succ_log_self one_lt_two (n * m j + 2); omega) (le (x := Nat.log 2 (n * m j + 2) + 1) (y := b + 1) ((add_le_add lg τ₀).trans_eq (by ring)) (by omega)))
    ((h₁.trans q).trans (le le_rfl (by omega))) (by
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)).trans ?_
      rw [← pow_mul, ← pow_mul, ← pow_add]
      refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.mul_le_mul_right _ (show N + D.N * ((c.C₀ * a + 1) * b) ≤ E by omega)))
      have : w ≤ (c.C₀ * a + 1) * c.τ j * (b * c.τ j) := hw.trans_le (Nat.mul_le_mul ((add_le_add (Nat.mul_le_mul_left c.C₀ n₂) τ₀).trans_eq (by ring)) lg)
      exact (add_le_add (Nat.mul_le_mul_left N tt) (Nat.mul_le_mul_left D.N this)).trans_eq (by ring)) (by rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_pow]; exact L)
  have hB : ∀ σ x, Hur (n * m j) (N ^ c.τ j * D.N ^ w) (c.C₀ * c.ν j ^ 2 + 1) (c.SheetFrameMatrix z j σ x) := fun σ x => (Hu n _ _ (pow_ne_zero w (by omega))).2.2.2.2.1 _ _ _ _
    (by rw [hw]; exact D.nice _ _ _ _ _ _ (((c.fr j).nice.1 _).smul c.st _)) le_rfl (dvd_mul_left _ _) p
  have cd : card (c.X j).G ≤ (N ^ c.τ j * D.N ^ w) ^ (c.C₀ * a * c.τ j) := (c.nice j).2.1.trans (by
    rw [mul_comm c.C₀, pow_mul]
    exact (Nat.pow_le_pow_left n₁ _).trans ((by rw [← pow_mul]; congr 1; ring : _ = _).trans_le (Nat.pow_le_pow_left w2 _)))
  obtain ⟨Q, q₁, q₂⟩ := lift Hu hz j τ p O.2.2 h₂ (fun σ y x => (Hu n _ _ (pow_ne_zero _ N0)).2.2.2.2.1 _ _ _ _ ((h₃ σ).2 y x) le_rfl (dvd_mul_right _ _) p) hB cd rfl bd
  obtain ⟨P, p₁, p₂⟩ := lift (ι := ι) Hu hz j (fun _ _ => 1) p O.2.2 (fun _ _ _ => rfl) (fun σ y x => by
    rw [one_apply]; split_ifs
    · exact map_one (toC (K := K)) ▸ (Hu n _ _ p).2.2.2.2.1 _ _ _ _ (Hu n _ _ p).1 (Nat.zero_le _) dvd_rfl p
    · exact map_zero (toC (K := K)) ▸ hurwitz_series_base_case Hu p _) hB cd rfl bd
  rw [shM_one j _ fun _ => Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul] at p₂
  rw [← Matrix.smul_mul] at p₂ q₂
  have ko : ∀ t, IsUnit t → IsUnit ((1 : Matrix (ι.ι j) (ι.ι j) ℂ) ⊗ₖ via (jH (o.e j)) (ι := c.Gx.ι j) t) := fun t u => by
    obtain ⟨t', e⟩ := (via_unit (jH (o.e j)) u).exists_right_inv
    exact .of_mul_eq_one ((1 : Matrix (ι.ι j) (ι.ι j) ℂ) ⊗ₖ t') (by rw [← mul_kronecker_mul, e, Matrix.one_mul, one_kronecker_one])
  have u₁ := (ko _ ((isUnit_transpose _).2 (isUnit_sheet_basis_matrix hz j))).smul (Units.mk0 (((N ^ c.τ j * D.N ^ w) ^ (n * m j + (c.C₀ * c.ν j ^ 2 + 1 + (s j + (c.C₀ * c.ν j ^ 2 + 1)) +
    c.C₀ * a * c.τ j)) * (n * m j).factorial : ℕ) : ℂ) (Nat.cast_ne_zero.2 (by positivity)))
  have u₂ : IsUnit (S₁ ι z o j) := by rw [S₁, sh_one]; exact ko _ (isUnit_sheet_basis_matrix hz j)
  have u₃ : IsUnit (shM (ι := ι) (κ := ι) o (fun j σ => (τ j (c.eG j σ)).map toC) j) := .of_mul_eq_one (shM o (fun j σ => (τ j (c.eG j σ))⁻¹.map toC) j) (by
    rw [← shM_mul]; exact shM_one j _ fun σ => by
      rw [← Matrix.map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (h₃ _).1), Matrix.map_one _ (map_zero _) (map_one _)])
  have uP : IsUnit (up P) := unit_K (p₂ ▸ u₁.mul u₂)
  have e : up P * ((up P)⁻¹ * up Q) = up Q := mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 uP)
  refine ⟨_, P, Q, (isUnit_nonsing_inv_iff.2 uP).mul (unit_K (q₂ ▸ u₁.mul (u₃.mul u₂))), uP, e, p₁, q₁, u₁.mul_left_cancel ?_⟩
  rw [← Matrix.mul_assoc]
  exact (congrArg (· * _) p₂.symm).trans (Matrix.map_mul.symm.trans (e.symm ▸ q₂))
end DegreeOnePointIndex
theorem invariant_sheet_maps_of_hurwitz_node (Hu : NodeJetsHurwitzStatement) (H : NodeJetsExist) : InvariantSheetMapsStatement := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => DegreeOnePointIndex.invariantSheetMapsLow_of_node_jets Hu H

end TranscendenceDegreeOne.E
