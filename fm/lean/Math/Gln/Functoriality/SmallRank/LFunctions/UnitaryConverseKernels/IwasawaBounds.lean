import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Hypotheses
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Minors
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
import Gln.Functoriality.SmallRank.LFunctions.LocalSections.ZetaIntegralUntwisting
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace LocalIwasawaBounds
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (qv unif tμ δnh IntegralGLSubgroup UniT)
open UnitaryLift (GG OddUnitaryIndex ixE mat mG OddUnitaryBorelRadical V Ov SemilocalCompletion evO cO cP SemilocalIntegralGL LocalSiegelLevi LocalCocharacter tA tU gw semilocalGLOfComponents placeComponent_mkGL SemilocalWhittakerBound FnL)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

theorem exists_iwasawa_generalLinear (a : LocalSiegelLevi n v) : ∃ u μ, ∃ k ∈ SemilocalIntegralGL (Fin n) v, UniT u ∧ a = u * tA μ * k := by
  choose u μ k hk hu e using fun w : Ov v => SymplecticTransfer.iwasawa_GL (gw w a)
  refine ⟨semilocalGLOfComponents u, μ, semilocalGLOfComponents k, UnitaryLift.mem_semilocalIntegralGL_iff.2 fun w => ?_, UnitaryLift.unitriangular_iff_components.2 fun w => ?_, UnitaryLift.semilocalGL_ext fun w => ?_⟩
  · rw [placeComponent_mkGL]; exact hk w
  · rw [placeComponent_mkGL]; exact hu w
  · rw [map_mul, map_mul, placeComponent_mkGL, placeComponent_mkGL, UnitaryLift.placeComponent_tA]; exact e w
theorem leviEmbedding_mem_unipotent_of_unitriangular {A : Type} [CommRing A] [StarRing A] {u : GL (Fin n) A} (hu : UniT u) : mG u ∈ OddUnitaryBorelRadical n A := by
  refine mem_NG_iff_unitriangular_reindex.2 fun i j h => ?_
  obtain ⟨i, rfl⟩ := (ixE n).surjective i
  obtain ⟨j, rfl⟩ := (ixE n).surjective j
  rw [reindexGL_val_index, mat_leviElement]
  have e : (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) A) (ixE n i) (ixE n j) = if i = j then 1 else 0 := by
    simp [one_apply]
  rw [e]
  rw [Fin.le_def] at h
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp at h ⊢
  · have := hu i j (Fin.le_def.2 h)
    rw [this, one_apply]
  · have h' : i ≤ j := by have := i.2; have := j.2; exact Fin.le_def.2 (by omega)
    have := hu.inv j i h'
    rw [← coe_units_inv, this, one_apply]
    by_cases e : i = j
    · simp [e]
    · simp [e, Ne.symm e]
theorem norm_mat_mG_le_one {k : LocalSiegelLevi n v} (hk : k ∈ SemilocalIntegralGL (Fin n) v) (a b) : ‖mat (mG k) a b‖ ≤ 1 := by
  rw [UnitaryLift.semilocalCompletion_norm_le_iff]
  intro w
  have h := UnitaryLift.mem_KA'.1 hk
  rw [mat_leviElement]
  rcases a with (i | i) | i <;> rcases b with (j | j) | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, map_zero,
      norm_zero, zero_le_one, conjTranspose_apply]
  · exact (UnitaryLift.semilocalCompletion_norm_le_iff.1 (h.1 i j)) w
  · rw [UnitaryConverseTheorem.norm_evO_star]; exact (UnitaryLift.semilocalCompletion_norm_le_iff.1 (h.2 j i)) _
  · rw [show i = j from rfl, one_apply_eq, map_one, norm_one]
theorem intG_mG_of_mem_KA {k : LocalSiegelLevi n v} (hk : k ∈ SemilocalIntegralGL (Fin n) v) : UnitaryConverseTheorem.IsIntegralWithInverse (mG k) := fun a b =>
  ⟨norm_mat_mG_le_one hk a b, by rw [← map_inv, ← map_inv]; exact norm_mat_mG_le_one (inv_mem hk) a b⟩
theorem max_zpow {q : ℝ} (hq : 1 < q) (m : ℤ) : max (q ^ (-m)) (q ^ (-m))⁻¹ = q ^ |(m : ℝ)| := by
  rw [← _root_.zpow_neg, neg_neg, ← Real.rpow_intCast, ← Real.rpow_intCast, abs_eq_max_neg, max_comm]
  push_cast
  exact ((Real.strictMono_rpow_of_base_gt_one hq).monotone.map_max).symm
theorem norm_uniformizerTorus_entry (μ : LocalCocharacter n v) (w i) : ‖evO w (tU μ i).val‖ = qv w.1 ^ (-μ w i) := by
  rw [UnitaryLift.semilocalEval_cocharacterUnit, SymplecticTransfer.norm_unif_zpow]
theorem prod_max (μ : LocalCocharacter n v) (w : Ov v) :
    ∏ i, max ‖evO w (tU μ i).val‖ ‖evO w (tU μ i).val‖⁻¹ = qv w.1 ^ (∑ i, |(μ w i : ℝ)|) := by
  simp only [norm_uniformizerTorus_entry, max_zpow (SymplecticTransfer.one_lt_residueCard₇ w.1)]
  rw [← Real.rpow_sum_of_pos (SymplecticTransfer.residueCard_pos₃ w.1)]
theorem delta_le (u : Pl E) (μ : Fin n → ℤ) : δnh u μ ≤ qv u ^ (((n : ℝ) - 1) / 2 * ∑ i, |(μ i : ℝ)|) := by
  have q1 := SymplecticTransfer.one_lt_residueCard₇ u
  have q0 := SymplecticTransfer.residueCard_pos₃ u
  rw [δnh, ← Real.rpow_sum_of_pos q0, Finset.mul_sum]
  refine Real.rpow_le_rpow_of_exponent_le q1.le (Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ?_) (abs_nonneg _)
  have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  constructor <;> linarith
def ex (n : ℕ) : ℝ := (n : ℝ) ^ 2 - (n - 1) / 2
theorem one_le_ex (hn : 1 ≤ n) : 1 ≤ ex n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold ex; nlinarith
theorem slack_good (hn : 1 ≤ n) (m : ℕ) : |(1 : ℝ)| * (1 + m : ℝ) ^ (n * (n - 1)) ≤ 1 * 2 ^ (ex n * m) := by
  have h1 : (1 + m : ℝ) ≤ 2 ^ m := by
    have : 1 + m ≤ 2 ^ m := by rw [add_comm]; exact Nat.lt_two_pow_self
    exact_mod_cast this
  rw [abs_one, one_mul, one_mul]
  refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
  rw [← pow_mul, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  rw [Nat.cast_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ m.cast_nonneg
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast [Nat.cast_sub hn]
  unfold ex; nlinarith
theorem slack_bad (hn : 1 ≤ n) (C : ℝ) (D : ℕ) : ∃ C', 1 ≤ C' ∧ ∀ m : ℕ, |C| * (1 + m : ℝ) ^ D ≤ C' * 2 ^ (ex n * m) := by
  obtain ⟨B, hB⟩ := (tendsto_pow_const_div_const_pow_of_one_lt D (one_lt_two (α := ℝ))).bddAbove_range
  refine ⟨max 1 (|C| * (B * 2)), le_max_left _ _, fun m => ?_⟩
  have h := hB ⟨m + 1, rfl⟩
  have B0 : 0 ≤ B := le_trans (by positivity) h
  simp only [] at h
  rw [div_le_iff₀ (by positivity), pow_succ (2 : ℝ)] at h
  push_cast at h
  have h2 : (2 : ℝ) ^ m ≤ 2 ^ (ex n * m) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (le_mul_of_one_le_left m.cast_nonneg (one_le_ex hn))
  have h3 : (1 + m : ℝ) ^ D ≤ B * 2 * 2 ^ (ex n * m) := by
    rw [add_comm]
    calc _ ≤ B * (2 ^ m * 2) := h
      _ = B * 2 * 2 ^ m := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ |C| * (B * 2 * 2 ^ (ex n * m)) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = |C| * (B * 2) * 2 ^ (ex n * m) := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _
variable {b0 C C' : ℝ} {c : ℤ} {D : ℕ} {W : FnL n v}
theorem loc_sup (hB : SemilocalWhittakerBound b0 C c D W) (hW : ∀ u, UniT u → ∀ a, ‖W (u * a)‖ = ‖W a‖) {u k : LocalSiegelLevi n v} {μ : LocalCocharacter n v}
    (hu : UniT u) (hk : k ∈ SemilocalIntegralGL (Fin n) v) (h : W (u * tA μ * k) ≠ 0) (w : Ov v) (i j : Fin n) (hij : (j : ℕ) = i + 1) :
    μ w j - c ≤ μ w i := by
  rw [mul_assoc] at h
  have : W (tA μ * k) ≠ 0 := by
    rw [← norm_ne_zero_iff, ← hW u hu]; exact norm_ne_zero_iff.2 h
  exact (hB μ k hk).1 this w i j hij
theorem loc_norm (hn : 1 ≤ n) (hB : SemilocalWhittakerBound b0 C c D W) (hW : ∀ u, UniT u → ∀ a, ‖W (u * a)‖ = ‖W a‖)
    (hC : ∀ m : ℕ, |C| * (1 + m : ℝ) ^ D ≤ C' * 2 ^ (ex n * m)) {u k : LocalSiegelLevi n v} {μ : LocalCocharacter n v}
    (hu : UniT u) (hk : k ∈ SemilocalIntegralGL (Fin n) v) :
    ‖W (u * tA μ * k)‖ ≤ C' * (∏ w : Ov v, qv w.1 ^ (∑ i, |(μ w i : ℝ)|)) ^ (b0 + n ^ 2) := by
  rw [mul_assoc, hW u hu]
  refine (hB μ k hk).2.trans ?_
  have q0 : ∀ w : Ov v, 0 < qv w.1 := fun w => SymplecticTransfer.residueCard_pos₃ w.1
  have ex0 : 0 ≤ ex n := zero_le_one.trans (one_le_ex hn)
  have hC0 : 0 ≤ C' := (abs_nonneg C).trans (by simpa using hC 0)
  obtain ⟨m, hm⟩ : ∃ m : Ov v → ℝ, m = fun w => ∑ i, |(μ w i : ℝ)| := ⟨_, rfl⟩
  have m0 : ∀ w, 0 ≤ m w := fun w => by rw [hm]; positivity
  have e0 : ∀ w, ∑ i, |(μ w i : ℝ)| = m w := fun w => by rw [hm]
  simp only [e0]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℝ) = ∑ w, m w := ⟨∑ w, ∑ i, (μ w i).natAbs, by rw [hm]; push_cast; simp⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = ∏ w : Ov v, (qv w.1 ^ (((n : ℝ) - 1) / 2 * m w) * qv w.1 ^ (b0 * m w)) := ⟨_, rfl⟩
  have e1 : (∏ w : Ov v, qv w.1 ^ m w) ^ (b0 + n ^ 2) = (∏ w : Ov v, qv w.1 ^ (ex n * m w)) * B := by
    rw [hBd, ← Real.finsetProd_rpow _ _ (fun w _ => (Real.rpow_pos_of_pos (q0 w) _).le), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.rpow_mul (q0 w).le, ← Real.rpow_add (q0 w), ← Real.rpow_add (q0 w)]
    congr 1; unfold ex; ring
  have e2 : (2 : ℝ) ^ (ex n * M) ≤ ∏ w : Ov v, qv w.1 ^ (ex n * m w) := by
    rw [hM, Finset.mul_sum, Real.rpow_sum_of_pos two_pos]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
      Real.rpow_le_rpow (by norm_num) (SymplecticTransfer.two_le_residueCard₃ w.1) (mul_nonneg ex0 (m0 w))
  have d0 : ∀ w : Ov v, 0 ≤ δnh w.1 (μ w) := fun w => Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q0 w) _).le
  have e3 : ∏ w : Ov v, δnh w.1 (μ w) * qv w.1 ^ (b0 * m w) ≤ B := by
    rw [hBd]
    refine Finset.prod_le_prod₀ (fun w _ => mul_nonneg (d0 w) (Real.rpow_pos_of_pos (q0 w) _).le) fun w _ =>
      mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos (q0 w) _).le
    rw [hm]; exact delta_le _ _
  have e4 : 0 ≤ ∏ w : Ov v, δnh w.1 (μ w) * qv w.1 ^ (b0 * m w) :=
    Finset.prod_nonneg fun w _ => mul_nonneg (d0 w) (Real.rpow_pos_of_pos (q0 w) _).le
  have h4 := hC M
  rw [e1, ← hM]
  have p1 : (0 : ℝ) ≤ (1 + M) ^ D := by positivity
  calc _ ≤ |C| * (∏ w : Ov v, δnh w.1 (μ w) * qv w.1 ^ (b0 * m w)) * (1 + M) ^ D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) e4) p1
    _ = |C| * (1 + M) ^ D * ∏ w : Ov v, δnh w.1 (μ w) * qv w.1 ^ (b0 * m w) := by ring
    _ ≤ C' * 2 ^ (ex n * M) * B := mul_le_mul h4 e3 e4 (le_trans (by positivity) h4)
    _ ≤ _ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 (e4.trans e3)) hC0
theorem last_zero {u : Pl E} {g a k : GL (Fin n) (Fv E u)} {μ : Fin n → ℤ}
    (hg : SymplecticTransfer.eA n (Fv E u) ᵥ* g.val = SymplecticTransfer.eA n _) (ha : UniT a) (hk : k ∈ IntegralGLSubgroup u (Fin n))
    (e : g = a * tμ n u μ * k) (i : Fin n) (hi : (i : ℕ) + 1 = n) : μ i = 0 := by
  have hE : SymplecticTransfer.eA n (Fv E u) = Pi.single i 1 := funext fun j => by
    have : (j : ℕ) + 1 = n ↔ j = i := by rw [Fin.ext_iff]; omega
    simp [SymplecticTransfer.eA, Pi.single_apply, this]
  have sv : ∀ M : Matrix (Fin n) (Fin n) (Fv E u), (Pi.single i 1 : Fin n → Fv E u) ᵥ* M = M i := fun M => by
    ext j; simp [vecMul, dotProduct, Pi.single_apply]
  have e1 : (Pi.single i 1 : Fin n → Fv E u) ᵥ* a.val = Pi.single i 1 := by
    rw [sv]; ext j
    have h : j ≤ i := Fin.le_def.2 (by have := j.2; omega)
    rw [ha i j h, one_apply, Pi.single_apply]; simp [eq_comm]
  have hd : (tμ n u μ).val = diagonal (fun l => (unif u ^ μ l).val) := rfl
  obtain ⟨T, hT⟩ : ∃ T, T = (unif u ^ μ i).val := ⟨_, rfl⟩
  have e0 : (Pi.single i 1 : Fin n → Fv E u) ᵥ* (tμ n u μ).val = T • Pi.single i 1 := by
    rw [hd, sv]; ext j
    by_cases h : j = i
    · subst h; simp [hT]
    · simp [diagonal_apply, Pi.single_apply, h, Ne.symm h]
  rw [hE, e, Units.val_mul, Units.val_mul, ← vecMul_vecMul, ← vecMul_vecMul, e1, e0] at hg
  have e3 : T • (Pi.single i 1 : Fin n → Fv E u) = Pi.single i 1 ᵥ* (k⁻¹).val := by
    have := congrArg (· ᵥ* (k⁻¹).val) hg
    simpa only [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one] using this
  have f1 : T * k.val i i = 1 := by
    have := congrFun hg i
    rw [smul_vecMul, sv] at this
    simpa using this
  have f2 : T = (k⁻¹).val i i := by
    have := congrFun e3 i
    rw [sv] at this
    simpa using this
  have hk' := SymplecticTransfer.mem_integralGLSubgroup.1 hk
  have g1 : ‖T‖ ≤ 1 := f2 ▸ hk'.2 i i
  have g2 : 1 ≤ ‖T‖ := by
    have : ‖T‖ * ‖k.val i i‖ = 1 := by rw [← norm_mul, f1, norm_one]
    nlinarith [hk'.1 i i, norm_nonneg T, norm_nonneg (k.val i i)]
  have g3 : qv u ^ (-μ i) = qv u ^ (0 : ℤ) := by
    rw [← SymplecticTransfer.norm_unif_zpow, ← hT, zpow_zero]; exact le_antisymm g1 g2
  have := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ u) (SymplecticTransfer.one_lt_residueCard₇ u).ne' g3
  omega
theorem neg_mu_le {μ : Fin n → ℤ} {c : ℤ} (hc : 0 ≤ c) (hl : ∀ i : Fin n, (i : ℕ) + 1 = n → μ i = 0)
    (h : ∀ i j : Fin n, (j : ℕ) = i + 1 → μ j - c ≤ μ i) (i : Fin n) : -μ i ≤ c * n := by
  have key : ∀ d : ℕ, ∀ i : Fin n, (i : ℕ) + d + 1 = n → -μ i ≤ c * d := by
    intro d
    induction d with
    | zero => intro i hi; rw [hl i hi]; simp
    | succ d ih =>
      intro i hi
      have := h i ⟨i + 1, by omega⟩ rfl
      have := ih ⟨i + 1, by omega⟩ (by simp; omega)
      push_cast; linarith
  have := key (n - 1 - i) i (by have := i.2; omega)
  refine this.trans (mul_le_mul_of_nonneg_left ?_ hc)
  exact_mod_cast (by omega : n - 1 - (i : ℕ) ≤ n)
theorem minorNorm_succ_le_mul_iwasawa {ν k : GG n (SemilocalCompletion v)} (hν : ν ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (hk : UnitaryConverseTheorem.IsIntegralWithInverse k) (t : Fin n → (SemilocalCompletion v)ˣ) (w : Ov v) {B : ℝ}
    (hB : ∀ i, ‖evO (cO w) (t i).val‖ ≤ B) (j : ℕ) (h1 : n < j) (h2 : j ≤ 2 * n) :
    rh ((rG (ν * mG (SymplecticTransfer.dg t) * k)).val.map (evO w)) (j + 1) ≤ B * rh ((rG (ν * mG (SymplecticTransfer.dg t) * k)).val.map (evO w)) j := by
  have := minorSup_iwasawa_step hν hk t w ⟨2 * n - j, by omega⟩
  simp only [show 2 * n - (2 * n - j) = j by omega] at this
  have T0 : 0 < ‖evO (cO w) (t ⟨2 * n - j, by omega⟩).val‖ := norm_pos_iff.2 (evO_unit_ne_zero _ _)
  have p : 0 ≤ rh ((rG (ν * mG (SymplecticTransfer.dg t) * k)).val.map (evO w)) j := minorSup_nonneg _ _
  have e := (eq_mul_inv_iff_mul_eq₀ T0.ne').1 this
  refine e.symm.le.trans ?_
  rw [mul_comm (rh _ _)]
  exact mul_le_mul_of_nonneg_right (hB _) p
end LocalIwasawaBounds
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace LocalIwasawaBounds
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (qv UniT)
open LocalHarmonicAnalysis.FlathNumberField (φK)
open UnitaryLift (GG mG OddUnitaryBorelRadical oddUnitaryMap V Ov SemilocalCompletion evO cO cP SemilocalIntegralGL LocalSiegelLevi LocalCocharacter tA tU gw SemilocalWhittakerBound FnL prA RealSubfieldPlacesOutside UnramifiedTraceCharacter BorelRadicalQuotientMeasure Sigma0 LT LocalPack orb)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def LocalComponentOfRational (v : V E) (a : GL (Fin n) E) : LocalSiegelLevi n v := GeneralLinearGroup.map (prA v) (GeneralLinearGroup.map (φK E) a)
theorem gw_Aa_eq_map_toV (w : Ov v) (a : GL (Fin n) E) : gw w (LocalComponentOfRational v a) = GeneralLinearGroup.map (toV w.1) a := rfl
theorem localMatrix_leviEmbedding (w : Ov v) (a : GL (Fin n) E) :
    mv w.1 (eQ.symm (mG a) : RationalUnitaryGroup E n) = (rG (mG (LocalComponentOfRational v a))).val.map (evO w) := by
  rw [rationalLocalMatrix_placeOver, MulEquiv.apply_symm_apply, mapG_leviElement, mapG_leviElement]; rfl
theorem basisVector_vecMul_map_of_fixed (u : Pl E) {a : GL (Fin n) E} (hA : SymplecticTransfer.eA n E ᵥ* a.val = SymplecticTransfer.eA n E) :
    SymplecticTransfer.eA n (Fv E u) ᵥ* (GeneralLinearGroup.map (toV u) a).val = SymplecticTransfer.eA n _ := funext fun j => by
  have := congrArg (toV u) (congrFun hA j)
  simp only [vecMul, dotProduct, map_sum, map_mul, SymplecticTransfer.eA, apply_ite (toV u), map_one, map_zero] at this
  simp only [vecMul, dotProduct, SymplecticTransfer.eA]
  exact this
theorem leviEmbedding_mul₂ {A : Type} [CommRing A] [StarRing A] (a b : GL (Fin n) A) : mG (a * b) = mG a * mG b := by
  show UnitaryLift.emb (UnitaryLift.mH (a * b)) = _
  rw [map_mul, map_mul]
variable {b0 C C' : ℝ} {c : ℤ} {D : ℕ} {W : FnL n v}
theorem at_v (hn : 1 ≤ n) (hB : SemilocalWhittakerBound b0 C c D W) (hW : ∀ u, UniT u → ∀ a, ‖W (u * a)‖ = ‖W a‖)
    (hC : ∀ m : ℕ, |C| * (1 + m : ℝ) ^ D ≤ C' * 2 ^ (ex n * m)) (a : GL (Fin n) E)
    (hA : SymplecticTransfer.eA n E ᵥ* a.val = SymplecticTransfer.eA n E) (hne : W (LocalComponentOfRational v a) ≠ 0) :
    (∀ (w : Ov v) j, n < j → j ≤ 2 * n → rh (mv w.1 (eQ.symm (mG a) : RationalUnitaryGroup E n)) (j + 1) ≤
      qv w.1 ^ (max c 0 * n) * rh (mv w.1 (eQ.symm (mG a) : RationalUnitaryGroup E n)) j) ∧
    ‖W (LocalComponentOfRational v a)‖ ≤ C' * (∏ w : Ov v, tau n (mv w.1 (eQ.symm (mG a) : RationalUnitaryGroup E n))) ^ (b0 + n ^ 2) := by
  obtain ⟨u, μ, k, hk, hu, e⟩ := exists_iwasawa_generalLinear (LocalComponentOfRational v a)
  have hmG : mG (LocalComponentOfRational v a) = mG u * mG (SymplecticTransfer.dg (tU μ)) * mG k := by
    rw [e, leviEmbedding_mul₂, leviEmbedding_mul₂]; rfl
  have hν := leviEmbedding_mem_unipotent_of_unitriangular hu
  have hK := intG_mG_of_mem_KA hk
  have hm : ∀ w : Ov v, mv w.1 (eQ.symm (mG a) : RationalUnitaryGroup E n) = (rG (mG u * mG (SymplecticTransfer.dg (tU μ)) * mG k)).val.map (evO w) :=
    fun w => by rw [localMatrix_leviEmbedding, hmG]
  simp only [hm]
  refine ⟨fun w j h1 h2 => minorNorm_succ_le_mul_iwasawa hν hK (tU μ) w (fun i => ?_) j h1 h2, ?_⟩
  · rw [norm_uniformizerTorus_entry]
    have hsup := loc_sup hB hW hu hk (e ▸ hne) (cO w)
    have hl : ∀ i : Fin n, (i : ℕ) + 1 = n → μ (cO w) i = 0 := fun i hi =>
      last_zero (g := gw (cO w) (LocalComponentOfRational v a)) (basisVector_vecMul_map_of_fixed _ hA) (UnitaryLift.unitriangular_iff_components.1 hu _) (UnitaryLift.mem_semilocalIntegralGL_iff.1 hk _)
        (by rw [e, map_mul, map_mul, UnitaryLift.placeComponent_tA]) i hi
    have h3 := neg_mu_le (le_max_right c 0) hl
      (fun i j hij => (sub_le_sub_left (le_max_left c 0) _).trans (hsup i j hij)) i
    rw [show qv (cO w).1 = qv w.1 from qv_conjPlace₂ _]
    exact zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ w.1).le h3
  · rw [prod_tau_fin hν hK]
    simp only [prod_max]
    rw [e]
    exact loc_norm hn hB hW hC hu hk
theorem whittakerBound_smul {z : ℂ} (h : SemilocalWhittakerBound b0 C c D W) : SemilocalWhittakerBound b0 (‖z‖ * C) c D (z • W) := fun μ k hk => by
  obtain ⟨h1, h2⟩ := h μ k hk
  refine ⟨fun e => h1 (right_ne_zero_of_mul e), ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rwa [← mul_assoc]
theorem ex_ne {q : ℝ} (hq : 1 < q) {r : ℂ → ℂ} (h : LocalFactorsTheory.IsLaurentPolynomialInPower q r) (hr : r ≠ 0) (X : ℝ) :
    ∃ s : ℂ, X < s.re ∧ r s ≠ 0 := by
  by_contra hc
  push Not at hc
  have hd : Differentiable ℂ r := (LocalFactorsTheory.laurentEntire q r hq h).1
  have : r = 0 := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hd.analyticAt z) analyticOnNhd_const (z₀ := ((X + 1 : ℝ) : ℂ)) (by
    have : {s : ℂ | X < s.re} ∈ nhds ((X + 1 : ℝ) : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    exact Filter.eventually_of_mem this fun s hs => hc s hs)
  exact hr this
variable {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}
theorem exBd {pk : LocalPack m σ0 φ} {ξ} (d : pk.AdmissibleSectionData ℒ ξ) (v : RealSubfieldPlacesOutside σ0.S) : ∃ (C : ℝ) (c : ℤ) (D : ℕ),
    SemilocalWhittakerBound b0 C c D (UnitaryLift.tensorOverPlaces fun w => ξ (v.pf w)) ∧ (v ∉ d.T' → C = 1 ∧ c = 0 ∧ D = n * (n - 1)) := by
  by_cases hv : v ∈ d.T'
  · obtain ⟨hl, h0, -⟩ := pk.hp v
    obtain ⟨s, hs, hps⟩ := ex_ne (SymplecticTransfer.one_lt_residueCard₇ _) hl h0 (b0 + 1)
    obtain ⟨C, c, D, h⟩ := (d.hol v).1.2.2.2 s.re hs
    have h1 := h s (by simp) 1 (one_mem _)
    rw [d.one v s hs] at h1
    have hz : pk.p v s * ((d.A v : ℂ) ^ s) ≠ 0 := mul_ne_zero hps (by
      rw [Ne, Complex.cpow_eq_zero_iff]; simp [(d.pos v).ne'])
    refine ⟨‖(pk.p v s * ((d.A v : ℂ) ^ s))⁻¹‖ * C, c, D, ?_, fun h' => absurd hv h'⟩
    have := whittakerBound_smul (z := (pk.p v s * ((d.A v : ℂ) ^ s))⁻¹) h1
    rwa [smul_smul, inv_mul_cancel₀ hz, one_smul] at this
  · obtain ⟨hA, -, ⟨W, -, -, hWb, hf⟩, -⟩ := d.sph v hv
    have hs : b0 + 1 < ((b0 + 2 : ℝ) : ℂ).re := by simp
    have h1 := hf ((b0 + 2 : ℝ) : ℂ) (by simp) 1 (one_mem _)
    rw [d.one v _ hs, (pk.hp v).2.2 fun h => hv (d.le h), hA] at h1
    simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, Pi.one_apply, one_smul] at h1
    exact ⟨1, 0, _, h1 ▸ hWb, fun _ => ⟨rfl, rfl, rfl⟩⟩
theorem norm_tensorOverPlaces_unipotent_mul {S : Finset (Pl E)} {φ : UnitaryLift.Datum S n b0} {ξ : UnitaryLift.LocalFunctionFamilies S n} (hp : Pure (φ.P ψ) ξ) (v : RealSubfieldPlacesOutside S) (u)
    (hu : UniT u) (a) : ‖UnitaryLift.tensorOverPlaces (fun w => ξ (v.pf w)) (u * a)‖ = ‖UnitaryLift.tensorOverPlaces (fun w => ξ (v.pf w)) a‖ := by
  simp only [UnitaryLift.tensorOverPlaces, norm_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h : SymplecticTransfer.IsWhittakerFunctionGL (ψ.loc w.1) (ξ (v.pf w)) := SymplecticTransfer.Fam.isWhittakerFunctionGL_of_mem_WM (hp.1 (v.pf w))
  rw [map_mul, h _ (UnitaryLift.unitriangular_iff_components.1 hu w), norm_mul, Circle.norm_coe, one_mul]
theorem orb_eq (w : Ov v) : orb w.1 = v := by
  classical
  obtain ⟨O, u, rfl⟩ := v
  obtain ⟨w, hw⟩ := w
  refine Subtype.ext ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · rfl
  · show ({AutomorphyLiftingStatement.conjPlace E u, AutomorphyLiftingStatement.conjPlace E (AutomorphyLiftingStatement.conjPlace E u)} : Finset _) = _
    rw [AutomorphyLiftingStatement.cPl_cPl, Finset.pair_comm]
variable {S : Finset (Pl E)}
def oV (hS : ∀ w ∈ S, cP w ∈ S) (w : SymplecticTransfer.Pf E S) : RealSubfieldPlacesOutside S := ⟨orb w.1, fun u hu => by
  classical
  have : u = w.1 ∨ u = cP w.1 := by simpa [orb] using hu
  rcases this with rfl | rfl
  · exact w.2
  · exact fun h => w.2 (AutomorphyLiftingStatement.cPl_cPl w.1 ▸ hS _ h)⟩
theorem mem_placeBelow₂ (hS : ∀ w ∈ S, cP w ∈ S) (w : SymplecticTransfer.Pf E S) : w.1 ∈ (oV hS w).1.1 := (UnitaryLift.atO w.1).2
theorem oV_placeAbove (hS : ∀ w ∈ S, cP w ∈ S) (v : RealSubfieldPlacesOutside S) (w : Ov v.1) : oV hS (v.pf w) = v := Subtype.ext (orb_eq w)
theorem placeAbove_oV (hS : ∀ w ∈ S, cP w ∈ S) (w : SymplecticTransfer.Pf E S) : (oV hS w).pf ⟨w.1, mem_placeBelow₂ hS w⟩ = w := rfl
theorem finite_mulSupport_and_finprod_placesAbove {M : Type} [CommMonoid M] (hS : ∀ w ∈ S, cP w ∈ S) (f : SymplecticTransfer.Pf E S → M)
    (hf : (Function.mulSupport f).Finite) :
    (Function.mulSupport fun v : RealSubfieldPlacesOutside S => ∏ w : Ov v.1, f (v.pf w)).Finite ∧
    ∏ᶠ v : RealSubfieldPlacesOutside S, ∏ w : Ov v.1, f (v.pf w) = ∏ᶠ w, f w := by
  classical
  have hsub : Function.mulSupport (fun v : RealSubfieldPlacesOutside S => ∏ w : Ov v.1, f (v.pf w)) ⊆ ↑(hf.toFinset.image (oV hS)) := fun v hv => by
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_one_of_prod_ne_one hv
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨v.pf w, hf.mem_toFinset.2 hw, oV_placeAbove hS v w⟩)
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  have hs2 : Function.mulSupport f ⊆ ↑((hf.toFinset.image (oV hS)).biUnion fun v => Finset.univ.image v.pf) := fun w hw => by
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨oV hS w, Finset.mem_image.2 ⟨w, hf.mem_toFinset.2 hw, rfl⟩, ?_⟩)
    exact Finset.mem_image.2 ⟨⟨w.1, mem_placeBelow₂ hS w⟩, Finset.mem_univ _, rfl⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub, finprod_eq_prod_of_mulSupport_subset f hs2, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun v _ => ?_
    refine (Finset.prod_image (s := Finset.univ) (g := v.pf) (f := f) fun x _ y _ e => ?_).symm
    exact Subtype.ext (congrArg (fun z : SymplecticTransfer.Pf E S => z.1) e)
  · intro v _ v' _ hne
    refine Finset.disjoint_left.2 fun w h1 h2 => hne ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨y, -, e⟩ := Finset.mem_image.1 h2
    rw [← oV_placeAbove hS v x, ← e, oV_placeAbove hS v' y]
end LocalIwasawaBounds
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace LocalIwasawaBounds
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (qv UniT)
open UnitaryLift (mG cP Ov RealSubfieldPlacesOutside UnramifiedTraceCharacter BorelRadicalQuotientMeasure Sigma0 LT LocalPack)
open AutomorphicRepresentationsGL.Loc (cp)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}
theorem placeSet_conj_stable (σ0 : Sigma0 ψ n κ) : ∀ w ∈ σ0.S, cP w ∈ σ0.S := by
  classical
  intro w hw
  simp only [Sigma0.S, Finset.mem_union, Finset.mem_image] at hw ⊢
  rcases hw with h | ⟨u, hu, rfl⟩
  · exact Or.inr ⟨w, h, rfl⟩
  · left; rwa [show cP (cP u) = u from AutomorphyLiftingStatement.cPl_cPl u]
theorem tau_sup (S : Finset (Pl E)) (γ : RationalUnitaryGroup E n) :
    (Function.mulSupport fun v : SymplecticTransfer.Pf E S => tau n (mv v.1 γ)).Finite := by
  refine ((Finset.Ioo n (2 * n + 1)).finite_toSet.biUnion fun k _ =>
    Set.Finite.union (fin_sub S (minorSup_mv_hasFiniteMulSupport γ k)) (fin_sub S (minorSup_mv_hasFiniteMulSupport γ (k + 1)))).subset fun v hv => ?_
  by_contra hc
  refine hv (Finset.prod_eq_one fun k hk => ?_)
  simp only [Set.mem_iUnion, not_exists] at hc
  have h := hc k hk
  simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at h
  rw [h.1, h.2]; simp
theorem w1' (hS : ∀ w ∈ σ0.S, cP w ∈ σ0.S) {pk : LocalPack m σ0 φ} {ξ} (hp : Pure (φ.P ψ) ξ) (d : pk.AdmissibleSectionData ℒ ξ) :
    W1 (grU σ0.S hS n) (b0 + n ^ 2) fun a => productOutside ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => 1, ‖productOutside ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ 1).2‖, by simp, fun _ => le_rfl, fun a _ _ =>
      ⟨fun v k h1 h2 => by omega, ?_⟩⟩
    have : a = 1 := Units.ext (Subsingleton.elim _ _)
    subst this
    simp [tau, show Finset.Ioo 0 1 = (∅ : Finset ℕ) from rfl]
  have hn : 1 ≤ n := hn
  choose Cb c D hB hg using exBd d
  have hCp : ∀ v, ∃ C' : ℝ, 1 ≤ C' ∧ (∀ k : ℕ, |Cb v| * (1 + k : ℝ) ^ (D v) ≤ C' * 2 ^ (ex n * k)) ∧
      (v ∉ d.T' → C' = 1) := fun v => by
    by_cases h : v ∈ d.T'
    · obtain ⟨C', h1, h2⟩ := slack_bad hn (Cb v) (D v)
      exact ⟨C', h1, h2, fun h' => absurd h h'⟩
    · obtain ⟨e1, -, e3⟩ := hg v h
      refine ⟨1, le_rfl, fun k => ?_, fun _ => rfl⟩
      rw [e1, e3]; exact slack_good hn k
  choose Cp hp1 hp2 hp3 using hCp
  refine ⟨fun w => qv w.1 ^ (max (c (oV hS w)) 0 * n), ∏ v ∈ d.T', Cp v, ?_, fun w => ?_, fun a hA hW => ?_⟩
  · refine (d.T'.finite_toSet.biUnion fun v _ => Set.finite_range v.pf).subset fun w hw => ?_
    have : oV hS w ∈ d.T' := by
      by_contra h
      apply hw
      simp [(hg _ h).2.1]
    exact Set.mem_biUnion this ⟨⟨w.1, mem_placeBelow₂ hS w⟩, rfl⟩
  · exact one_le_zpow₀ (SymplecticTransfer.one_lt_residueCard₇ w.1).le (mul_nonneg (le_max_right _ _) (Int.natCast_nonneg _))
  have fin := finite_mulSupport_local_factors hp.2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2
  obtain ⟨fin2, eq2⟩ := finite_mulSupport_and_finprod_placesAbove hS _ fin
  have ne : ∀ w : SymplecticTransfer.Pf E σ0.S, ξ w (cp w.1 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2) ≠ 0 := fun w h => hW (finprod_eq_zero _ w h fin)
  have hv : ∀ v : RealSubfieldPlacesOutside σ0.S, ∏ w : Ov v.1, ξ (v.pf w) (cp (v.pf w).1 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2) =
      UnitaryLift.tensorOverPlaces (fun w => ξ (v.pf w)) (LocalComponentOfRational v.1 a) := fun v => rfl
  have loc := fun v => at_v hn (hB v) (norm_tensorOverPlaces_unipotent_mul hp v) (hp2 v) a hA (by
    rw [← hv]; exact Finset.prod_ne_zero_iff.2 fun w _ => ne _)
  refine ⟨fun w k h1 h2 => (loc (oV hS w)).1 ⟨w.1, mem_placeBelow₂ hS w⟩ k h1 h2, ?_⟩
  obtain ⟨fin3, eq3⟩ := finite_mulSupport_and_finprod_placesAbove hS (fun w : SymplecticTransfer.Pf E σ0.S => tau n (mv w.1 ((grU σ0.S hS n).mm a)))
    (tau_sup _ _)
  have tp : ∀ v : RealSubfieldPlacesOutside σ0.S, 0 ≤ ∏ w : Ov v.1, tau n (mv (v.pf w).1 ((grU σ0.S hS n).mm a)) := fun v =>
    Finset.prod_nonneg fun w _ => zero_le_one.trans (one_le_tau (mv_det _ _))
  simp only [productOutside_def]
  rw [← eq2, ← eq3]
  have s1 : d.T' ⊆ d.T' ∪ fin2.toFinset ∪ fin3.toFinset := fun v h => by simp [h]
  rw [finprod_eq_prod_of_mulSupport_subset (s := d.T' ∪ fin2.toFinset ∪ fin3.toFinset) _ (fun v h => by
      simp only [Finset.coe_union, Set.Finite.coe_toFinset]; exact .inl (.inr h)),
    finprod_eq_prod_of_mulSupport_subset (s := d.T' ∪ fin2.toFinset ∪ fin3.toFinset) _ (fun v h => by
      simp only [Finset.coe_union, Set.Finite.coe_toFinset]; exact .inr h),
    norm_prod, ← Real.finsetProd_rpow _ _ fun v _ => tp v,
    Finset.prod_subset s1 fun v _ h => hp3 v h, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => (loc v).2
theorem w1 {pk : LocalPack m σ0 φ} {ξ} (hp : Pure (φ.P ψ) ξ) (d : pk.AdmissibleSectionData ℒ ξ) :
    W1 (grU σ0.S (placeSet_conj_stable σ0) n) (b0 + n ^ 2) fun a => productOutside ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2 := w1' _ hp d
end LocalIwasawaBounds
end UnitaryConverseTheorem
end
end
