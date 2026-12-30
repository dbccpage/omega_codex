import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.TilesAndValues
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.FramesAndShears
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.DigitMatrices
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.CoefficientNorm

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms.LU UltrafilterModuleSystem MumfordTateTateForms.AW
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ : ExponentialSizeIndexSets c.b}
namespace Cx
variable {z : Φ.T} {o : BoxSides c.b (Fin n)} {m : ℕ → ℕ} {et : ℕ → ℝ} {v : Win c.F}
theorem Q_two (c : Cx A Φ K l k δ Ax) (i : ℕ) : ∀ᶠ j in c.UU, c.Q j ^ i ≤ 2 ^ (4 * i * c.τ j) := (c.two_pow.and c.τ_pos).mono fun j a => by
  rw [mul_right_comm, pow_mul]
  exact Nat.pow_le_pow_left (a.1.2.trans ((Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) _).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)))) _
theorem N_two (c : Cx A Φ K l k δ Ax) : ∀ᶠ j in c.UU, l ^ c.ν j ≤ 2 ^ (4 * (3 * c.lam) * c.τ j) ∧ c.ν j ≤ 4 * (3 * c.lam) * c.τ j := (c.ν_eq.and (c.Q_two _)).mono fun _ a =>
  ⟨a.1.2.1.trans a.2, (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left c.std.1.two_le _).trans (a.1.2.1.trans a.2))⟩
theorem Ord.log (h : Ord o m) : ∀ᶠ j in c.UU, Nat.log 2 (n * m j + 2) ≤ (n + 2 + 4 * c.lam) * c.τ j := (h.and ((c.Q_two c.lam).and c.τ_pos)).mono fun j a => by
  have p : n + 2 ≤ 2 ^ ((n + 2) * c.τ j) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ a.2.2))
  refine (Nat.log_mono_right ?_).trans_eq (Nat.log_pow one_lt_two _)
  rw [add_mul, pow_add]
  exact le_trans (by nlinarith [a.1.1]) (Nat.mul_le_mul p (a.1.2.1.trans a.2.1))
theorem two_exp (i : ℕ) : (2 : ℝ) ^ i ≤ Real.exp i := by
  simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ two_pos.le (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) i
theorem deg_mon {e : Fin n → ℕ} {m : ℕ} (h : ∀ i, e i ≤ m) (y : ExponentBox₅ e) (x) : (JetModuleSystems.mon y - x).degree ≤ n * m := by
  rw [Finsupp.degree_eq_sum]
  exact (Finset.sum_le_card_nsmul Finset.univ (JetModuleSystems.mon y - x) m fun i _ => (Nat.sub_le _ _).trans ((y i).2.le.trans (h i))).trans_eq (by simp)
theorem norm_jetMatrix_le_exp {e : Fin n → ℕ} {m : ℕ} (h : ∀ i, e i ≤ m) {F : PS n ℂ} {B : ℝ} (b : ∀ β : Fin n →₀ ℕ, β.degree ≤ n * m → ‖MvPowerSeries.coeff β F‖ ≤ Real.exp B) (y x) :
    ‖jm e F y x‖ ≤ Real.exp B := by
  rw [jm, MvPowerSeries.coeff_mul_monomial]
  split_ifs
  · simpa using b _ (deg_mon h y _)
  · simpa using (Real.exp_pos B).le
theorem gr_le {W : ℕ} {F : PS n ℂ} {B : ℝ} (g : JGr (Real.exp B) W F) (p : 0 ≤ B) (β : Fin n →₀ ℕ) (h : β.degree ≤ W) : ‖MvPowerSeries.coeff β F‖ ≤ Real.exp ((W + 1 : ℕ) * B) :=
  (g β h).trans ((pow_le_pow_right₀ (Real.one_le_exp p) (by omega)).trans_eq (Real.exp_nat_mul _ _).symm)
theorem tw_S (hz : z ∈ c.Z) (O : Ord o m) (L : Le' (c := c) 3 (m ·) et) (B : Bud c.b et) (ι) : IsInvertibleWithSmallEntries et (S₁ ι z o) := by
  obtain ⟨C, h⟩ := isUnit_branchMatrix_and_growth hz
  obtain ⟨a, ha⟩ : ∃ a, a = 4 * (3 * c.lam) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = C * (a ^ 2 + a * (n + 2 + 4 * c.lam)) := ⟨_, rfl⟩
  refine tw_ent (C := ((n + 1) * (4 * (n + 3 + c.C₀ * a + E)) : ℕ)) (t' := fun j => (1 : Matrix (ι.ι j) (ι.ι j) ℂ) ⊗ₖ via (jH (o.e j)) (c.SheetFrameMatrix z j)⁻¹) B ?_
  filter_upwards [O, O.log, L, c.N_two, c.τ_pos] with j O g L N p
  rw [← ha] at N
  obtain ⟨u, h⟩ := h j (n * m j) (Real.exp (E * c.τ j ^ 2 : ℕ)) (Real.exp_le_exp.2 (by
    exact_mod_cast (Nat.mul_le_mul_left C (add_le_add (Nat.pow_le_pow_left N.2 2) (Nat.mul_le_mul N.2 g))).trans_eq (show _ = E * c.τ j ^ 2 by rw [hE]; ring)))
  have t : c.τ j ≤ c.τ j ^ 2 ∧ c.τ j ^ 2 ≤ c.τ j ^ 3 := ⟨Nat.le_self_pow two_ne_zero _, Nat.pow_le_pow_right p (by omega)⟩
  have G : card (c.Gx.ι j) + 1 ≤ 2 ^ (a * c.τ j * c.C₀ + 1) := by
    have := (c.nice j).2.1.trans ((pow_mul' ..).trans_le ((Nat.pow_le_pow_left N.1 _).trans_eq (pow_mul ..).symm))
    rw [card_congr (c.eG j), pow_succ]; linarith [Nat.one_le_two_pow (n := a * c.τ j * c.C₀)]
  have G' : (2 ^ (n + 2) * (card (c.Gx.ι j) + 1) * Real.exp (E * c.τ j ^ 2 : ℕ) : ℝ) ^ 4 ≤ Real.exp (4 * (n + 3 + c.C₀ * a + E) * c.τ j ^ 2 : ℕ) := by
    rw [mul_assoc 4, Nat.cast_mul 4, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right (mul_le_mul (two_exp _) (le_trans (by exact_mod_cast G) (two_exp _)) (by positivity)
      (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_) _
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    exact_mod_cast (by nlinarith [Nat.mul_le_mul_left (c.C₀ * a) t.1, Nat.mul_le_mul_left (n + 3) (p.trans_le t.1)])
  have f : ∀ T : Matrix (c.Gx.ι j) (c.Gx.ι j) (PS n ℂ), (∀ σ x, JGr (Real.exp (4 * (n + 3 + c.C₀ * a + E) * c.τ j ^ 2 : ℕ)) (n * m j) (T σ x)) → ∀ x y,
      ‖((1 : Matrix (ι.ι j) (ι.ι j) ℂ) ⊗ₖ via (jH (o.e j)) T) x y‖ ≤ Real.exp (((n + 1) * (4 * (n + 3 + c.C₀ * a + E)) : ℕ) * et j) := fun T h x y => by
    rw [kroneckerMap_apply, one_apply]
    split_ifs
    · rw [one_mul]
      refine (norm_jetMatrix_le_exp O.2.2 (gr_le (h _ _) (Nat.cast_nonneg _)) _ _).trans (Real.exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_left L (Nat.cast_nonneg _))))
      exact_mod_cast (Nat.mul_le_mul (show n * m j + 1 ≤ (n + 1) * m j by nlinarith [O.1]) (Nat.mul_le_mul_left (4 * (n + 3 + c.C₀ * a + E)) t.2)).trans_eq
        (show _ = (n + 1) * (4 * (n + 3 + c.C₀ * a + E)) * (m j * c.τ j ^ 3) by ring)
    · simpa using (Real.exp_pos _).le
  refine ⟨by rw [S₁, sh_one, ← mul_kronecker_mul, ← via_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u), one_mul, ← one_kronecker_one]; exact congrArg _ (via_one _),
    fun x y => ⟨?_, f _ (fun σ x => (h σ x).2.mono G') x y⟩⟩
  rw [S₁, sh_one]
  exact f _ (fun σ x => (h σ x).1.mono (Real.exp_le_exp.2 (Nat.cast_le.2 (Nat.mul_le_mul_right _ (by omega))))) x y
theorem seminorm_affineActionMatrix_le {j} {R : Type} [CommRing R] (N : RingSeminorm R) (h₁ : N 1 ≤ 1) {h : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) R} {B L : ℝ} (p : 0 ≤ B) (b : ∀ x y, N (h x y) ≤ B)
    (q : card (c.LevelEntryIndex j) * B ≤ L) (q' : 1 ≤ L) (x y) : N (tq v j (.lin h) x y) ≤ L ^ c.wt (Rc.pw v 1) j := by
  have f : ∀ (P : Pu (2 * k) (c.LevelEntryIndex j) R) d, N (P.coeff d) ≤ coeffL1Seminorm _ N P := fun P d => (Finset.single_le_sum (fun _ _ => apply_nonneg N _)
    (Finset.mem_insert_self d _)).trans_eq (n1_eq N P (Finset.subset_insert d _)).symm
  refine (f _ _).trans ?_
  rw [aff, MvPolynomial.aeval_monomial, map_one, one_mul]
  refine (sn_mono _ ((coeffL1Seminorm_one N).trans_le h₁) _ (wt (v j).p.1 (2 * k)) L (fun x => le_trans ?_ (q.trans (le_self_pow₀ q' (pow_pos (v j).p.2.pos _).ne'))) _).trans
    (pow_le_pow_right₀ q' ((weight_monomialIndex_le y).trans_eq (by simp [Rc.wt])))
  change coeffL1Seminorm _ N (_ + MvPolynomial.C 0) ≤ _
  rw [map_zero, add_zero]
  refine (coeffNorm_sum_le₂ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (B * 1) fun e _ => coeffNorm_mul_le₂ _ ?_ ((coeffL1Seminorm_X N _).trans_le h₁)).trans_eq (by simp))
  rw [coeffL1Seminorm_C, big, kroneckerMap_apply, one_apply]
  split_ifs
  · exact (mul_one (h _ _)).symm ▸ b _ _
  · rwa [mul_zero, map_zero]
theorem eventually_card_entries_mul_le_exp (c : Cx A Φ K l k δ Ax) (B : ℝ) : ∀ᶠ j in c.UU, card (c.LevelEntryIndex j) * B ≤ Real.exp (c.τ j) := (c.registerCount_ll_tau ⌈B⌉₊).mono fun j a => by
  have : card (c.LevelEntryIndex j) * ⌈B⌉₊ ≤ c.τ j := le_trans (by nlinarith [Nat.mul_le_mul_left (⌈B⌉₊ * card (c.LevelEntryIndex j)) (show 1 ≤ 2 * k by linarith [c.pos])]) a
  exact (mul_le_mul_of_nonneg_left (Nat.le_ceil B) (Nat.cast_nonneg _)).trans (le_trans (b := (c.τ j : ℝ)) (by exact_mod_cast this) (by linarith [Real.add_one_le_exp (c.τ j : ℝ)]))
theorem permutationMatrix_inv_mul (R : Type) [CommRing R] {j} (h : c.AffineMapsAtLevel j) : c.pm R (PeriodBoundGradedLattices.unitOrOne₂ h)⁻¹.1 * c.pm R h = 1 := by
  rw [permutationMatrix_mul_eq, show PeriodBoundGradedLattices.unitOrOne₂ (PeriodBoundGradedLattices.unitOrOne₂ h)⁻¹.1 = (PeriodBoundGradedLattices.unitOrOne₂ h)⁻¹ from Units.ext (coe_toUnit_of_isUnit (Units.isUnit _))]; simp only [mul_inv_cancel, mul_one, Equiv.symm_apply_apply]; exact MumfordTateTateForms.N.functionMatrix_id
theorem shM_one (j) : shM (ι := ι) (κ := ι) o (fun _ _ => 1) j = 1 := by
  ext y x; rw [shM_eq]
  by_cases h : y.1 = x.1
  · rw [h]; simp only [one_apply_eq, diagonal_one]; exact (congrFun₂ (via_one _) _ _).trans (by simp [one_apply, Prod.ext_iff (x := y), h])
  · simp [via, h, one_apply, Prod.ext_iff (x := y)]
theorem sheetMatrix_congr {t t' : ∀ j, c.Gx.ι j → Matrix (κ.ι j) (ι.ι j) (PS n ℂ)} {j} (h : ∀ σ, t j σ = t' j σ) : shM o t j = shM o t' j := by
  ext y x; rw [shM, shM, h]
theorem tameness_of_order (O : Ord o m) (L : Le' (c := c) 3 (m ·) et) (L' : Le' (c := c) 1 (c.wt (Rc.pw v 1) ·) et) (Bd : Bud c.b et) (hn : ∀ j, c.Gx.ι j → c.AffineMapsAtLevel j) {B : ℝ} (p : 1 ≤ B)
    {H H' : ∀ j, Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (PS n ℂ)} (h : ∀ᶠ j in c.UU, H j * H' j = 1 ∧ ∀ W r r', JGr B W (H j r r') ∧ JGr B W (H' j r r')) :
    IsInvertibleWithSmallEntries et (shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o fun j σ => c.pm _ (hn j σ) ⊗ₖ tq v j (.lin (H j))) := by
  refine tw_ent (C := 1 + n * (2 * B)) (t' := shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o fun j σ => c.pm _ (PeriodBoundGradedLattices.unitOrOne₂ (hn j σ))⁻¹.1 ⊗ₖ tq v j (.lin (H' j))) Bd ?_
  filter_upwards [O, L, L', h, c.eventually_card_entries_mul_le_exp (2 ^ n * B), c.τ_pos] with j O L L' h E t
  obtain ⟨N, N₁, N₂, N₃⟩ := exists_ringSeminorm_mvPowerSeries_growth n (n * m j) (L := 2 * B) (by linarith)
  have f : ∀ (a : c.AffineMapsAtLevel j) (T : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (PS n ℂ)), (∀ r r', JGr B (n * m j) (T r r')) → ∀ (q : Prop) [Decidable q] x y x' y',
      ‖if q then jm (o.e j) ((c.pm _ a ⊗ₖ tq v j (.lin T)) x y) x' y' else 0‖ ≤ Real.exp ((1 + n * (2 * B)) * et j) := fun a T g q _ x y x' y' => by
    split_ifs
    · refine norm_jetMatrix_le_exp O.2.2 (fun β d => ?_) _ _
      rw [kroneckerMap_apply, pm, mx]
      split_ifs
      · have m₁ : (m j : ℝ) ≤ et j := (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (Nat.one_le_cast.2 t))).trans L
        rw [one_mul, add_mul, Real.exp_add]
        refine (N₂ _ β d).trans (mul_le_mul ((seminorm_affineActionMatrix_le N (by simpa using (N₁ 1).le) (by positivity) (fun r r' => (N₃ _ B (by linarith) le_rfl (g r r')).1) E
          (Real.one_le_exp (Nat.cast_nonneg _)) _ _).trans ?_) ((pow_le_pow_left₀ (by positivity) (show 2 * B ≤ Real.exp (2 * B) by linarith [Real.add_one_le_exp (2 * B)]) _).trans ?_)
          (by positivity) (Real.exp_pos _).le) <;> rw [← Real.exp_nat_mul, Real.exp_le_exp]
        · simpa using L'
        · rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast d) (mul_le_mul_of_nonneg_left m₁ n.cast_nonneg)) (by positivity)
      · simpa using (Real.exp_pos _).le
    · simpa using (Real.exp_pos _).le
  refine ⟨?_, fun x y => ⟨f _ _ (fun r r' => (h.2 _ r r').1) _ _ _ _ _, f _ _ (fun r r' => (h.2 _ r r').2) _ _ _ _ _⟩⟩
  refine (shM_mul ..).symm.trans ((sheetMatrix_congr fun σ => ?_).trans (shM_one j))
  rw [← mul_kronecker_mul, permutationMatrix_inv_mul, ← affineActionMatrix_mul, ← map_mul, h.1, map_one, affineActionMatrix_one, one_kronecker_one]
theorem tens_gr {J : ℕ} [NeZero J] {C : Type} {t : Mx g (PS n ℂ)} {u : ℂ} {H : ℝ} (p : 1 ≤ H) (b : ‖u‖ ≤ H) (h : ∀ W a a', JGr H W (t a a')) (W) (r r' : LetterRow g δ × Fin J) :
    JGr ((2 ^ n * H) ^ (2 * δ + (2 * δ + 1)) * (2 * H)) W ((tens (C := C) t (.C u)).a r r') := fun β d => by
  obtain ⟨N, N₁, N₂, N₃⟩ := exists_ringSeminorm_mvPowerSeries_growth n W (L := 2 * H) (by linarith)
  have o : N 1 ≤ 1 := by simpa using (N₁ 1).le
  have q : H ≤ 2 ^ n * H := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
  have q' := p.trans q
  rw [mul_pow]
  refine (N₂ _ β d).trans (mul_le_mul (le_trans ?_ (le_self_pow₀ (one_le_pow₀ q') β.degree.succ_ne_zero)) (pow_le_pow_right₀ (by linarith) β.degree.le_succ) (by positivity) (by positivity))
  change N (ite _ _ _) ≤ _
  split_ifs
  · rw [pow_add]
    refine coeffNorm_mul_le₂ N ((coeffNorm_pow_le₂ N o ((N₁ u).trans_le (b.trans q)) _).trans (pow_le_pow_right₀ q' (Nat.lt_succ_iff.1 r.1.2.2)))
      ((seminorm_prod_le_prod N o _ (a := fun _ => 2 ^ n * H) fun s _ => ?_).trans_eq (by simp))
    cases r.1.1 s <;> cases r'.1.1 s
    exacts [o.trans q', (map_zero N).trans_le (by positivity), (map_zero N).trans_le (by positivity), (N₃ _ H (by linarith) le_rfl (h _ _ _)).1]
  · exact (map_zero N).trans_le (by positivity)
theorem Ω_gr (c : Cx A Φ K l k δ Ax) (z : Φ.T) : IsUnit (Ωs z) ∧ ∃ B, 1 ≤ B ∧ ∀ j, ∃ a' : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (PS n ℂ),
    (tens (C := c.Co j) (Ωs z) (.C (2 * Real.pi * Complex.I)⁻¹)).a * a' = 1 ∧
      ∀ W r r', JGr B W ((tens (C := c.Co j) (Ωs z) (.C (2 * Real.pi * Complex.I)⁻¹)).a r r') ∧ JGr B W (a' r r') := by
  obtain ⟨u, H, p, h⟩ := per_gr c.std.2.1 z (Ωs z) fun _ _ => rfl
  obtain ⟨H', a, b, d⟩ : ∃ H', H ≤ H' ∧ ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ ≤ H' ∧ ‖(2 * Real.pi * Complex.I : ℂ)‖ ≤ H' :=
    ⟨max H (max _ _), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
  have p' := p.trans a
  refine ⟨u, _, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) p')) (by linarith), fun j => ⟨_, ?_,
    fun W r r' => ⟨tens_gr p' b (fun W x y => (h W x y).1.mono a) W r r', tens_gr (C := c.Co j) p' d (fun W x y => (h W x y).2.mono a) W r r'⟩⟩⟩
  rw [← Aff.mul_a, ← tens_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), ← map_mul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, map_one, tens_one]; rfl
theorem tame' (hz : z ∈ c.Z) (O : Ord o m) (L : Le' (c := c) 3 (m ·) et) (L' : Le' (c := c) 1 (c.wt (Rc.pw v 1) ·) et) (Bd : Bud c.b et) :
    (∀ ι, IsInvertibleWithSmallEntries et (S₁ ι z o)) ∧ IsInvertibleWithSmallEntries et (shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o (fl v z)) ∧ IsInvertibleWithSmallEntries et (rd v z o) := by
  obtain ⟨-, B, p, h⟩ := c.Ω_gr z
  choose a h using h
  have := tameness_of_order O L L' Bd θ p (.of_forall h)
  exact ⟨tw_S hz O L Bd, this, funext (readingMatrix_eq_sheet v z o) ▸ IsInvertibleWithSmallEntries.mul this (tw_S hz O L Bd _)⟩
end Cx

end TranscendenceDegreeOne.E
