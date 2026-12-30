import Gln.Functoriality.SmallRank.LFunctions.ExteriorSquare.LittlewoodCombinatorics
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Gln.Functoriality.SmallRank.LFunctions.Asai.Holomorphy
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
section
open Matrix Finset Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.LittlewoodOddColumns
open SymplecticTransfer WhittakerFunctionals RankinSelbergTheory CMBaseChange
open LocalHarmonicAnalysis.MirabolicRankinSelberg (ext)
variable {n : ℕ}
theorem exists_summable_bound_jacobiTrudi₂ {t : ℂ} (t0 : t ≠ 0) {y : Fin n → ℂ} (h1 : ‖y‖ < 1) (h2 : ‖t‖ * ‖y‖ < 1) :
    ∃ (d : ℝ) (b : Dom n → ℝ), 0 < d ∧ ‖y‖ + d < 1 ∧ ‖t‖ * (‖y‖ + d) < 1 ∧ Summable b ∧
    ∀ (μ : Dom n) (z : Fin n → ℂ), ‖z‖ ≤ ‖y‖ + d → ‖JT μ.1 z * t ^ cc μ.1‖ ≤ b μ := by
  have tp : 0 < ‖t‖ := norm_pos_iff.2 t0
  obtain ⟨q, q1, q2⟩ := exists_between (lt_min h1 ((lt_div_iff₀' tp).2 h2))
  have q3 : q < 1 := q2.trans_le (min_le_left _ _)
  have q4 : ‖t‖ * q < 1 := (lt_div_iff₀' tp).1 (q2.trans_le (min_le_right _ _))
  have qp : 0 < q := (norm_nonneg y).trans_lt q1
  obtain ⟨d, hd⟩ : ∃ d, d = (q - ‖y‖) / 2 := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; linarith
  have e2 : ‖y‖ + 2 * d = q := by rw [hd]; ring
  obtain ⟨C, C0, hC⟩ := norm_JT_le_mul_prod_pow n n (r := ‖y‖ + d) (r' := q) (by positivity) (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = max q (‖t‖ * q) := ⟨_, rfl⟩
  have r1 : r < 1 := hr ▸ max_lt q3 q4
  have r0 : 0 ≤ r := qp.le.trans (hr ▸ le_max_left _ _)
  obtain ⟨B, -, sB⟩ := dom_geo (n := n) r0 r1
  refine ⟨d, fun μ => C * r ^ ∑ i, μ.1 i, d0, by linarith,
    (mul_le_mul_of_nonneg_left (by linarith) tp.le).trans_lt q4, sB.summable.mul_left C, fun μ z hz => ?_⟩
  rw [norm_mul, norm_zpow]
  refine (mul_le_mul_of_nonneg_right (hC μ z hz) (zpow_pos tp _).le).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C0
  have p := pw (A := ‖t‖ * q) (B := q) (r := r) (by positivity) qp (hr ▸ le_max_right _ _) (hr ▸ le_max_left _ _) μ
  have e : (q ^ ∑ i, μ.1 i) * ‖t‖ ^ cc μ.1 = (‖t‖ * q) ^ cc μ.1 * q ^ (2 * ev2 μ.1) := by
    rw [sum_eq, zpow_add₀ qp.ne', mul_zpow]; ring
  rw [← zpow_sum_eq_prod_pow_toNat, e]
  exact p
theorem ext_cc (ν : Fin n → ℤ) : cc (ext (n + 1) ν) = cc ν := by
  rw [cc_step]
  simp [ext_last, ext_cast]
theorem hasSum_schur_littlewood {t : ℂ} (t0 : t ≠ 0) : ∀ (n : ℕ) (y : Fin n → ℂ), Function.Injective y → (∀ i, y i ≠ 0) → (∀ i, ‖y i‖ < 1) →
    (∀ i, ‖t * y i‖ < 1) → HasSum (fun μ : Dom n => schur μ.1 y * t ^ cc μ.1) (LittlewoodDenominator₂ t y)⁻¹ := by
  intro n
  induction n with
  | zero =>
    intro y _ _ _ _
    let u : Dom 0 := ⟨fun _ => 0, antitone_const, by simp [lastZ, dotProduct]⟩
    have hu : ∀ μ : Dom 0, μ = u := fun μ => Subtype.ext (funext fun i => i.elim0)
    have := hasSum_single (f := fun μ : Dom 0 => schur μ.1 y * t ^ cc μ.1) u (fun b hb => absurd (hu b) hb)
    simpa [LittlewoodDenominator₂, PairDenominator, u, schur_zero, cc, ev2] using this
  | succ n ih =>
    intro y hi h0 h1 h2
    have tp : 0 < ‖t‖ := norm_pos_iff.2 t0
    have n1 : ‖y‖ < 1 := (pi_norm_lt_iff one_pos).2 h1
    have n2 : ‖t‖ * ‖y‖ < 1 := by
      have : ‖t • y‖ < 1 := (pi_norm_lt_iff one_pos).2 h2
      rwa [norm_smul] at this
    obtain ⟨d, b, _, _, _, su, bd⟩ := exists_summable_bound_jacobiTrudi₂ t0 n1 n2
    have hf : Summable fun μ : Dom (n + 1) => schur μ.1 y * t ^ cc μ.1 := .of_norm_bounded su fun μ => by
      rw [schur_eq_jacobiTrudi μ.2.1 (Dom.nonneg μ) h0]; exact bd μ y (by linarith)
    obtain ⟨T, hT⟩ := hf
    obtain ⟨P, hP⟩ : ∃ P, P = (∏ i, y i) * t ^ ((n + 1) % 2) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : Fin (n + 1) → ℂ, w = fun k => (-1) ^ n * (∏ l, y (k.succAbove l)) / PP y k := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = ∑ k, w k * (LittlewoodDenominator₂ t fun l => y (k.succAbove l))⁻¹ := ⟨_, rfl⟩
    have ha : HasSum ((fun μ : Dom (n + 1) => schur μ.1 y * t ^ cc μ.1) ∘ shiftD) (P * T) :=
      hs_congr (hT.mul_left P) (fun μ => by
        simp only [Function.comp, shiftD]
        rw [schur_add_one hi h0 μ.2.1, cc_add, zpow_add₀ t0, hP, zpow_natCast]; ring) rfl
    have hb : HasSum ((fun μ : Dom (n + 1) => schur μ.1 y * t ^ cc μ.1) ∘ dominantExtendZero) B :=
      hs_congr (hasSum_sum fun k _ => (ih (fun l => y (k.succAbove l)) (fun a b e => Fin.succAbove_right_injective (hi e)) (fun _ => h0 _)
        (fun _ => h1 _) (fun _ => h2 _)).mul_left (w k)) (fun ν => by
          simp only [Function.comp, dominantExtendZero]
          rw [hw, schur_branch hi h0 ν, ext_cc, sum_mul]
          exact sum_congr rfl fun k _ => by ring) hB
    have e1 : T = P * T + B := hT.unique (split_sum _ ha hb)
    have d0 := DT_ne_zero_of_norm_lt_one h1 h2
    have e2 : B * LittlewoodDenominator₂ t y = 1 - P := by
      rw [hP, ← lagrange_identity_parameter t hi h0 (fun i e => by have := h1 i; simp [e] at this) (fun i e => by have := h1 i; simp [e] at this),
        hB, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      have d1 : (LittlewoodDenominator₂ t fun l => y (k.succAbove l)) ≠ 0 := DT_ne_zero_of_norm_lt_one (fun _ => h1 _) fun _ => h2 _
      rw [DT_eq_mul_DT_succAbove t y k, hw]; field_simp
    have p1 : 1 - P ≠ 0 := one_sub_ne (by
      have a : ∀ i, ‖y i‖ ≤ 1 := fun i => (h1 i).le
      have c : ‖∏ i : Fin n, y i.succ‖ ≤ 1 := by
        rw [norm_prod]; exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => a _
      rw [hP, Fin.prod_univ_succ]
      rcases Nat.mod_two_eq_zero_or_one (n + 1) with m | m
      · rw [m, pow_zero, mul_one, norm_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h1 0) c
      · rw [m, pow_one, mul_comm, ← mul_assoc, norm_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h2 0) c)
    have e3 : T = (LittlewoodDenominator₂ t y)⁻¹ := by
      have : (1 - P) * (T * LittlewoodDenominator₂ t y - 1) = 0 := by linear_combination (LittlewoodDenominator₂ t y) * e1 + e2
      have := (mul_eq_zero.1 this).resolve_left p1
      field_simp
      linear_combination this
    rwa [← e3]
theorem hasSum_jacobiTrudi_littlewood {t : ℂ} (t0 : t ≠ 0) {y : Fin n → ℂ} (h0 : ∀ i, y i ≠ 0) (h1 : ∀ i, ‖y i‖ < 1) (h2 : ∀ i, ‖t * y i‖ < 1) :
    HasSum (fun μ : Dom n => JT μ.1 y * t ^ cc μ.1) (LittlewoodDenominator₂ t y)⁻¹ := by
  have hy : ‖y‖ < 1 := (pi_norm_lt_iff one_pos).2 h1
  have n2 : ‖t‖ * ‖y‖ < 1 := by
    have : ‖t • y‖ < 1 := (pi_norm_lt_iff one_pos).2 h2
    rwa [norm_smul] at this
  obtain ⟨d, b, d0, d1, d2, su, bd⟩ := exists_summable_bound_jacobiTrudi₂ t0 hy n2
  have nb : {z : Fin n → ℂ | ‖z‖ ≤ ‖y‖ + d} ∈ 𝓝 y :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_add_of_pos_right _ d0))
  have c1 := (continuousOn_tsum (s := {z | ‖z‖ ≤ ‖y‖ + d})
    (fun μ : Dom n => ((continuous_JT μ.1).mul continuous_const).continuousOn) su (fun μ z hz => bd μ z hz)).continuousAt nb
  have sm : Summable fun μ : Dom n => JT μ.1 y * t ^ cc μ.1 := .of_norm_bounded su fun μ => bd μ y (by linarith)
  have c2 : ContinuousAt (fun y : Fin n → ℂ => (LittlewoodDenominator₂ t y)⁻¹) y :=
    ContinuousAt.inv₀ (Continuous.continuousAt (by unfold LittlewoodDenominator₂ PairDenominator; fun_prop)) (DT_ne_zero_of_norm_lt_one h1 h2)
  obtain ⟨u, tt, g⟩ := generic h0
  rw [← tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.comp tt) (c2.tendsto.comp tt) ?_]
  · exact sm.hasSum
  filter_upwards [tt.eventually nb, g] with x u1 u2
  have v : ∀ i, ‖u x i‖ ≤ ‖y‖ + d := fun i => (norm_le_pi_norm _ i).trans u1
  refine (hs_congr (hasSum_schur_littlewood t0 n _ u2.1 u2.2 (fun i => (v i).trans_lt d1) fun i => ?_)
    (fun μ => by rw [schur_eq_jacobiTrudi μ.2.1 (Dom.nonneg μ) u2.2]; rfl) rfl).tsum_eq
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (v i) (norm_nonneg _)).trans_lt d2
end CyclicBaseChange.BumpFriedbergIntegral.LittlewoodOddColumns
end
end
section
open Matrix Finset Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral
open SymplecticTransfer WhittakerFunctionals RankinSelbergTheory CMBaseChange LittlewoodOddColumns
theorem lp : LittlewoodOddColumnsIdentity := by
  intro n α x z R ρ ha x0 z0 ρ0 ρ1 hx hz
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
  have s0 : s ≠ 0 := by
    rintro rfl
    exact z0 (by simpa using hs.symm)
  have sn : ‖z‖ = ‖s‖ ^ 2 := by rw [← hs, norm_pow]
  have sp : 0 < ‖s‖ := norm_pos_iff.2 s0
  have xp : 0 < ‖x‖ := norm_pos_iff.2 x0
  have a0 : ∀ i, α i ≠ 0 := fun i => (ha i).1
  obtain ⟨R₁, p0, p1, p2, p3⟩ : ∃ R₁ : ℝ, 0 < R₁ ∧ (∀ i, ‖α i‖ ≤ R₁) ∧ R₁ * ‖x‖ ≤ ρ ∧ R₁ * ‖s‖ ≤ ρ := by
    by_cases c : 0 < R
    · refine ⟨R, c, fun i => (ha i).2, hx, ?_⟩
      have : (R * ‖s‖) ^ 2 ≤ ρ ^ 2 := by rw [mul_pow, ← sn]; exact hz
      exact (pow_le_pow_iff_left₀ (by positivity) ρ0.le two_ne_zero).1 this
    · refine ⟨ρ / (‖x‖ + ‖s‖), by positivity, fun i => absurd ((norm_pos_iff.2 (ha i).1).trans_le (ha i).2) c, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  constructor
  · have t0 : x / s ≠ 0 := div_ne_zero x0 s0
    have y0 : ∀ i, s * α i ≠ 0 := fun i => mul_ne_zero s0 (a0 i)
    have y1 : ∀ i, ‖s * α i‖ < 1 := fun i => by
      rw [norm_mul, mul_comm]
      exact ((mul_le_mul_of_nonneg_right (p1 i) sp.le).trans p3).trans_lt ρ1
    have y2 : ∀ i, ‖x / s * (s * α i)‖ < 1 := fun i => by
      rw [show x / s * (s * α i) = α i * x by field_simp, norm_mul]
      exact ((mul_le_mul_of_nonneg_right (p1 i) xp.le).trans p2).trans_lt ρ1
    refine hs_congr (hasSum_jacobiTrudi_littlewood t0 y0 y1 y2) (fun μ => ?_) ?_
    · show schur μ.1 α * (x ^ cc μ.1 * z ^ ev2 μ.1) = _
      have e : z ^ ev2 μ.1 = s ^ (2 * ev2 μ.1) := by rw [← hs, _root_.zpow_mul, zpow_ofNat]
      have c0 : s ^ cc μ.1 ≠ 0 := zpow_ne_zero _ s0
      rw [← schur_eq_jacobiTrudi μ.2.1 (Dom.nonneg μ) y0, (inSchurDual n μ.1 α μ.2.1 a0).2 s s0, div_zpow, sum_eq μ.1,
        zpow_add₀ s0, e]
      field_simp
    · rw [LittlewoodDenominator₂, PairDenominator, lam]
      congr 2
      · exact prod_congr rfl fun i _ => by field_simp
      · exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by rw [← hs]; ring
  · obtain ⟨β, hβ⟩ : ∃ β : Fin n → ℂ, β = fun i => (R₁ : ℂ)⁻¹ * α i := ⟨_, rfl⟩
    have r0 : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p0.ne'
    have b0 : ∀ i, β i ≠ 0 := fun i => by rw [hβ]; exact mul_ne_zero (inv_ne_zero r0) (a0 i)
    have b1 : ∀ i, ‖β i‖ ≤ 1 := fun i => by
      rw [hβ]
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg p0.le]
      rw [inv_mul_le_iff₀ p0, mul_one]; exact p1 i
    obtain ⟨S', s1, s2⟩ := CMBaseChange.littlewood_hasSum_norm_schur_le (α := β) (R := 1) (r := ρ) b0 b1 le_rfl ρ0 (by simpa using ρ1)
    have term : ∀ μ : Dom n, ‖schur μ.1 α‖ * (‖x‖ ^ (∑ i, μ.1 i - 2 * ev2 μ.1) * ‖z‖ ^ ev2 μ.1) ≤
        ‖schur μ.1 β‖ * ρ ^ ∑ i, μ.1 i := fun μ => by
      have hα : schur μ.1 α = (R₁ : ℂ) ^ (∑ i, μ.1 i) * schur μ.1 β := by
        rw [← (inSchurDual n μ.1 β μ.2.1 b0).2 _ r0]
        congr 1
        funext i
        rw [hβ]; field_simp
      have p := pw (A := R₁ * ‖x‖) (B := R₁ * ‖s‖) (r := ρ) (by positivity) (by positivity) p2 p3 μ
      have e : ‖z‖ ^ ev2 μ.1 = ‖s‖ ^ (2 * ev2 μ.1) := by rw [sn, _root_.zpow_mul, zpow_ofNat]
      have e2 : (R₁ ^ ∑ i, μ.1 i) * (‖x‖ ^ cc μ.1 * ‖z‖ ^ ev2 μ.1) =
          (R₁ * ‖x‖) ^ cc μ.1 * (R₁ * ‖s‖) ^ (2 * ev2 μ.1) := by
        rw [sum_eq, zpow_add₀ p0.ne', mul_zpow, mul_zpow, e]; ring
      change ‖schur μ.1 α‖ * (‖x‖ ^ cc μ.1 * ‖z‖ ^ ev2 μ.1) ≤ _
      rw [hα, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg p0.le, mul_comm (R₁ ^ _), mul_assoc, e2]
      exact mul_le_mul_of_nonneg_left p (norm_nonneg _)
    have sm := s2.summable.of_nonneg_of_le (fun μ => mul_nonneg (norm_nonneg _)
      (mul_nonneg (zpow_nonneg (norm_nonneg _) _) (zpow_nonneg (norm_nonneg _) _))) term
    refine ⟨_, ?_, sm.hasSum⟩
    have c1 : 1 ≤ (1 - ρ)⁻¹ := (one_le_inv₀ (sub_pos.2 ρ1)).2 (sub_le_self _ ρ0.le)
    have s1' : S' ≤ (1 - ρ)⁻¹ ^ (n * n) := by simpa using s1
    exact (hasSum_le term sm.hasSum s2).trans (s1'.trans (pow_le_pow_right₀ c1 (Nat.le_add_right _ _)))
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergParityCases
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsArchimedeanUnitriangular psi GG)
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main
theorem glue {ι : Type} {Z : ℂ → ι → ℂ} {x₀ : ℝ} {Q : ℂ → ℂ}
    (h : ∀ s₀ : ℂ, ∃ I Ψ : ℂ → ℂ, Differentiable ℂ I ∧
      Differentiable ℂ Ψ ∧ Ψ s₀ ≠ 0 ∧ ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (Z s) a ∧ I s = Q s * Ψ s * a) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (Z s) a ∧ f s = Q s * a := by
  choose I Ψ dI dΨ n0 e using h
  have k : ∀ a b s, I a s * Ψ b s = I b s * Ψ a s := fun a b s => by
    have A : AnalyticOnNhd ℂ (fun s => I a s * Ψ b s) univ := ((dI a).mul (dΨ b)).differentiableOn.analyticOnNhd isOpen_univ
    have B : AnalyticOnNhd ℂ (fun s => I b s * Ψ a s) univ := ((dI b).mul (dΨ a)).differentiableOn.analyticOnNhd isOpen_univ
    refine A.eqOn_of_preconnected_of_eventuallyEq B isPreconnected_univ (z₀ := ((x₀ + 1 : ℝ) : ℂ)) (mem_univ _) ?_ (mem_univ s)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show ((x₀ + 1 : ℝ) : ℂ) ∈ {s : ℂ | x₀ < s.re} by simp)] with s hs
    obtain ⟨p, p1, p2⟩ := e a s hs
    obtain ⟨q, q1, q2⟩ := e b s hs
    simp only [p2, q2, p1.unique q1]; ring
  refine ⟨fun s => I s s / Ψ s s, fun s => ?_, fun s hs => ?_⟩
  · refine (((dI s s).div (dΨ s s) (n0 s)).congr_of_eventuallyEq ?_)
    filter_upwards [(dΨ s).continuous.continuousAt.eventually_ne (n0 s)] with t b
    show I t t / Ψ t t = I s t / Ψ s t
    rw [div_eq_div_iff (n0 t) b]; exact k t s t
  · obtain ⟨p, p1, p2⟩ := e s s hs
    refine ⟨p, p1, ?_⟩
    show I s s / Ψ s s = _
    rw [p2]; field_simp [n0 s]
theorem hp_inv {ι : Type} {p : ι → ℂ} {P : ℂ} (hp : HasProd p P) (P0 : P ≠ 0) : HasProd (fun i => (p i)⁻¹) P⁻¹ := by
  unfold HasProd at hp ⊢
  simpa [Finset.prod_inv_distrib] using hp.inv₀ P0
theorem hp_quot {ι : Type} {p q r : ι → ℂ} {P E : ℂ} (hp : HasProd p P) (hq : HasProd q E) (P0 : P ≠ 0)
    (e : ∀ i, r i = (p i)⁻¹ * q i) : HasProd r (P⁻¹ * E) := by
  rw [funext e]; exact (hp_inv hp P0).mul hq
theorem sub_ne {y : ℂ} (h : ‖y‖ ≤ 1 / 2) : 1 - y ≠ 0 := fun e => by
  have : y = 1 := (sub_eq_zero.1 e).symm
  rw [this] at h; norm_num at h
theorem prod_ne {m : ℕ} {y : Fin m → ℂ} (h : ∀ j, ‖y j‖ ≤ 1 / 2) : ∏ j, (1 - y j) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => sub_ne (h j)
theorem inv_sub_bd {y : ℂ} (h : ‖y‖ ≤ 1 / 2) : ‖y * (1 - y)⁻¹‖ ≤ 2 * ‖y‖ := by
  have a : 1 / 2 ≤ ‖1 - y‖ := by
    have := norm_sub_norm_le (1 : ℂ) y
    simp only [norm_one] at this; linarith
  rw [norm_mul, norm_inv, mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [inv_le_comm₀ (by linarith) two_pos]; linarith
theorem exists_ne_zero_hasProd_one_sub_inv {ι : Type} {y : ι → ℂ} {r : ι → ℝ} (h : ∀ i, ‖y i‖ ≤ r i) (h2 : ∀ i, r i ≤ 1 / 2) (hs : Summable r) :
    ∃ P : ℂ, P ≠ 0 ∧ HasProd (fun i => (1 - y i)⁻¹) P := by
  have s1 : Summable fun i => ‖-y i‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by simpa using h i) hs
  have s2 : Summable fun i => ‖y i * (1 - y i)⁻¹‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => (inv_sub_bd ((h i).trans (h2 i))).trans (mul_le_mul_of_nonneg_left (h i) two_pos.le)) (hs.mul_left 2)
  obtain ⟨A, hA⟩ := (multipliable_one_add_of_summable s1)
  obtain ⟨B, hB⟩ := (multipliable_one_add_of_summable s2)
  have eB : (fun i => 1 + y i * (1 - y i)⁻¹) = fun i => (1 - y i)⁻¹ := funext fun i => by
    have := sub_ne ((h i).trans (h2 i))
    field_simp; ring
  rw [eB] at hB
  have m := hA.mul hB
  have e1 : (fun i => (1 + -y i) * (1 - y i)⁻¹) = fun _ => 1 := funext fun i => by
    have := sub_ne ((h i).trans (h2 i))
    rw [← sub_eq_add_neg]; field_simp
  rw [e1] at m
  have := m.unique hasProd_one
  exact ⟨B, right_ne_zero_of_mul_eq_one this, hB⟩
theorem conv {ι : Type} {m : ℕ} {y : ι → Fin m → ℂ} {r : ι → ℝ} (h : ∀ i j, ‖y i j‖ ≤ r i) (h2 : ∀ i, r i ≤ 1 / 2) (hs : Summable r) :
    ∃ P : ℂ, P ≠ 0 ∧ HasProd (fun i => (∏ j, (1 - y i j))⁻¹) P := by
  choose P p0 hP using fun j => exists_ne_zero_hasProd_one_sub_inv (y := fun i => y i j) (fun i => h i j) h2 hs
  refine ⟨∏ j, P j, Finset.prod_ne_zero_iff.2 fun j _ => p0 j, ?_⟩
  simp only [← Finset.prod_inv_distrib]
  exact hasProd_prod fun j _ => hP j
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergParityCases
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergParityCases
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsArchimedeanUnitriangular psi GG)
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ}
theorem nq (v : Pl K) (w : ℂ) : ‖(SymplecticTransfer.qv v : ℂ) ^ w‖ = SymplecticTransfer.qv v ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v) w
theorem cL_mul' (χ : Hecke K) (v : Pl K) (x y) : cL χ v (x * y) = cL χ v x * cL χ v y := by simp [cL, AutomorphicRepresentationsGL.localIdeleInclusion_mul]
theorem cL_one' (χ : Hecke K) (v : Pl K) : cL χ v 1 = 1 := by
  show ((χ.χ (AutomorphicRepresentationsGL.jIH v 1) : ℂˣ) : ℂ) = 1
  simp
def xv (χ : Hecke K) (a b : ℕ) (v : Pl K) (s : ℂ) (β : ℝ) : ℂ :=
  if a + 1 = b then cL χ v (SymplecticTransfer.unif v) * (SymplecticTransfer.qv v : ℂ) ^ (-((β : ℂ) + 1 / 2)) else (SymplecticTransfer.qv v : ℂ) ^ (-s)
theorem J_cont {v : Pl K} (σ : Fin a ⊕ Fin b ≃ Fin k) :
    Continuous fun p : GLv (Fin a) v × GLv (Fin b) v => BlockEmbedding σ p.1 p.2 := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun p : GLv (Fin a) v × GLv (Fin b) v => reindex σ σ (fromBlocks p.1.val 0 0 p.2.val)
    exact Continuous.matrix_reindex ((Units.continuous_val.comp continuous_fst).matrix_fromBlocks continuous_const
      continuous_const (Units.continuous_val.comp continuous_snd)) _ _
  · show Continuous fun p : GLv (Fin a) v × GLv (Fin b) v => reindex σ σ (fromBlocks (p.1⁻¹).val 0 0 (p.2⁻¹).val)
    exact Continuous.matrix_reindex ((Units.continuous_coe_inv.comp continuous_fst).matrix_fromBlocks continuous_const
      continuous_const (Units.continuous_coe_inv.comp continuous_snd)) _ _
theorem continuous_bumpFriedbergLocalIntegrand {v : Pl K} {σ : Fin a ⊕ Fin b ≃ Fin k} {W : GLv (Fin k) v → ℂ} {Φ : (Fin a → Fv K v) → ℂ} {c : (Fv K v)ˣ → ℂ}
    (s t : ℂ) (hW : Continuous W) (hΦ : Continuous Φ) (hc : Continuous c) : Continuous (Fl σ W Φ c s t) := by
  show Continuous fun p : GLv (Fin a) v × GLv (Fin b) v => _
  exact (((hW.comp (J_cont σ)).mul (hΦ.comp (Continuous.matrix_vecMul continuous_const
    (Units.continuous_val.comp continuous_fst)))).mul ((RankinSelbergTheory.LocalIntegrandEulerProduct.pow_cont v s).comp continuous_fst)).mul
    ((hc.comp (AutomorphicRepresentationsGL.det_cont.comp continuous_snd)).mul ((RankinSelbergTheory.LocalIntegrandEulerProduct.pow_cont v t).comp continuous_snd))
theorem Fl_mul_left_invariant_of_UniT (hM : CmM) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (a0 : 0 < a) {v : Pl K} {ρ : AutomorphicComparison.Rp (GLv (Fin k) v)}
    {W : GLv (Fin k) v → ℂ} (hW : W ∈ Wh ρ (psi v)) (Φ : (Fin a → Fv K v) → ℂ) {c : (Fv K v)ˣ → ℂ}
    (hc : ∀ y y', c (y * y') = c y * c y') (c1 : c 1 = 1) (s t : ℂ) (u : GLv (Fin a) v) (u' : GLv (Fin b) v)
    (hu : SymplecticTransfer.UniT u) (hu' : SymplecticTransfer.UniT u') (p) : Fl σ W Φ c s t ((u, u') * p) = Fl σ W Φ c s t p := by
  obtain ⟨m, -, -, n⟩ := hM (Fv K v) a b k σ hσ
  obtain ⟨n1, n2⟩ := n u u' hu hu'
  have e1 : W (BlockEmbedding σ (u * p.1) (u' * p.2)) = W (BlockEmbedding σ p.1 p.2) := by
    rw [m, whittaker_unipotent_mul₅ hW n1, n2]; simp
  have e2 : SymplecticTransfer.eA a _ ᵥ* (u * p.1).val = SymplecticTransfer.eA a _ ᵥ* p.1.val := by
    rw [Units.val_mul, ← vecMul_vecMul, lastBasisVector_vecMul_unitriangular a0 hu]
  have d1 : (u * p.1).val.det = p.1.val.det := by rw [Units.val_mul, det_mul, hu.det, one_mul]
  have d2 : (u' * p.2).val.det = p.2.val.det := by rw [Units.val_mul, det_mul, hu'.det, one_mul]
  have d3 : GeneralLinearGroup.det (u' * p.2) = GeneralLinearGroup.det p.2 := by
    rw [map_mul, show GeneralLinearGroup.det u' = 1 from Units.ext hu'.det, one_mul]
  simp only [Fl, Prod.fst_mul, Prod.snd_mul, e1, e2, d1, d2, d3]
theorem continuous_fI {σ : Fin a ⊕ Fin b ≃ Fin k} {f : ArchimedeanGL₃ K k → ℂ} {χ : Hecke K} (s t : ℂ) (hJ : Continuous fun p : G K a × G K b => AdelicBlockEmbedding σ p.1 p.2)
    (hc : Continuous (cD χ : G K b → ℂ)) (hf : Continuous f) : Continuous (fI σ f χ s t) := by
  have e2 : Continuous fun p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => ((p.1, 1) : G K a) := continuous_fst.prodMk continuous_const
  have e3 : Continuous fun p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => ((p.2, 1) : G K b) := continuous_snd.prodMk continuous_const
  have h2 : Continuous fun p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => AdelicBlockEmbedding σ ((p.1, 1) : G K a) ((p.2, 1) : G K b) :=
    hJ.comp (f := fun p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => (((p.1, 1) : G K a), ((p.2, 1) : G K b))) (e2.prodMk e3)
  have hI : Continuous fun p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => InfiniteBlockEmbedding σ p.1 p.2 := continuous_fst.comp h2
  show Continuous fun p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => _
  exact ((hf.comp hI).mul ((ad_cpow_cont s).comp e2)).mul ((hc.comp e3).mul ((ad_cpow_cont t).comp e3))
theorem fI_mul_left_invariant_of_InN (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) {Ω} {f : ArchimedeanGL₃ K k → ℂ} (kf : IsKirillovTestFunction Ω f) (χ : Hecke K) (s t : ℂ)
    (u : ArchimedeanGL₃ K a) (u' : ArchimedeanGL₃ K b) (hu : IsArchimedeanUnitriangular u) (hu' : IsArchimedeanUnitriangular u') (p) : fI σ f χ s t ((u, u') * p) = fI σ f χ s t p := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hG K a b k σ hσ
  have J : InfiniteBlockEmbedding σ (u * p.1) (u' * p.2) = InfiniteBlockEmbedding σ u u' * InfiniteBlockEmbedding σ p.1 p.2 := by
    rw [InfiniteBlockEmbedding, show ((u * p.1, 1) : G K a) = (u, 1) * (p.1, 1) by simp, show ((u' * p.2, 1) : G K b) = (u', 1) * (p.2, 1) by simp, c2]
    rfl
  have A : ∀ {m} (w h : ArchimedeanGL₃ K m), IsArchimedeanUnitriangular w → adI (w * h) = adI h := fun w h hw => by
    rw [adI, show ((w * h, 1) : G K _) = (w, 1) * (h, 1) by simp]
    exact ad_N _ (unitriangular_of_archimedean_unipotent hw) _
  have D : cD χ ((u' * p.2, 1) : G K b) = cD χ ((p.2, 1) : G K b) := by
    rw [show ((u' * p.2, 1) : G K b) = (u', 1) * (p.2, 1) by simp, (c9 χ).2.1, (c9 χ).2.2.2.1 _ (unitriangular_of_archimedean_unipotent hu'), one_mul]
  obtain ⟨n1, n2⟩ := c8 u u' hu hu'
  show f (InfiniteBlockEmbedding σ (u * p.1) (u' * p.2)) * (adI (u * p.1) : ℂ) ^ s * (cD χ ((u' * p.2, 1) : G K b) * (adI (u' * p.2) : ℂ) ^ t) = _
  rw [J, kf.2.2.1 _ n1, n2, one_mul, A _ _ hu, A _ _ hu', D]; rfl
theorem good (hU : UnramifiedLocalIntegral) {σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)} (hσ : IsInterleaving σ) {v : Pl K} (un : SymplecticTransfer.Unram v (psi v)) {W : GLv (Fin (k + 1)) v → ℂ}
    {α : Fin (k + 1) → ℂ} {χ : Hecke K} (hχ : IsUnitaryHeckeCharacter₃ χ) (cs : SymplecticTransfer.IsCasselmanShalika (psi v) α W) (h0 : ∀ i, α i ≠ 0) {C : ℝ} (hC : ∀ i, ‖α i‖ ≤ SymplecticTransfer.qv v ^ C)
    (hur : ∀ x : (Fv K v)ˣ, ‖(x : Fv K v)‖ = 1 → cL χ v x = 1) (s : ℂ) (β : ℝ) (hx : C + 2 ≤ if a + 1 = b then β + 1 / 2 else s.re)
    (hs : 2 * C + 4 ≤ (s + β).re) : ‖xv χ a b v s β‖ ≤ SymplecticTransfer.qv v ^ (-(C + 2)) ∧ Sp2 (Fl σ W (SymplecticTransfer.integralVectorIndicator (a + 1) v) (cL χ v) s β) ∧
      Integrable (Fl σ W (SymplecticTransfer.integralVectorIndicator (a + 1) v) (cL χ v) s β) (localPairMeasure (a + 1) b v) ∧
      ∫ p, Fl σ W (SymplecticTransfer.integralVectorIndicator (a + 1) v) (cL χ v) s β p ∂localPairMeasure (a + 1) b v =
        ((∏ i, (1 - α i * xv χ a b v s β)) * lam α (cL χ v (SymplecticTransfer.unif v) * (SymplecticTransfer.qv v : ℂ) ^ (-(s + β))))⁻¹ ∧
      1 ≤ ∫ p, ‖Fl σ W (SymplecticTransfer.integralVectorIndicator (a + 1) v) (cL χ v) s β p‖ ∂localPairMeasure (a + 1) b v ∧
      ∫ p, ‖Fl σ W (SymplecticTransfer.integralVectorIndicator (a + 1) v) (cL χ v) s β p‖ ∂localPairMeasure (a + 1) b v - 1 ≤
        2 * ((k + 1) * (k + 1) + (k + 1) : ℕ) * 2 ^ ((k + 1) * (k + 1) + (k + 1)) * SymplecticTransfer.qv v ^ (-2 : ℝ) := by
  have q := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have q2 := SymplecticTransfer.two_le_residueCard₃ v
  have l2 : SymplecticTransfer.qv v ^ (-2 : ℝ) ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le q.le (show (-2 : ℝ) ≤ -1 by norm_num)).trans ?_
    rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos q2
  have l0 : 0 < SymplecticTransfer.qv v ^ (-2 : ℝ) := Real.rpow_pos_of_pos q0 _
  have hxn : ‖xv χ a b v s β‖ ≤ SymplecticTransfer.qv v ^ (-(C + 2)) := by
    unfold xv
    split_ifs with e
    · rw [if_pos e] at hx
      rw [norm_mul, show ‖cL χ v (SymplecticTransfer.unif v)‖ = 1 from hχ _, one_mul, nq]
      refine Real.rpow_le_rpow_of_exponent_le q.le ?_
      simp; linarith
    · rw [if_neg e] at hx
      rw [nq]
      refine Real.rpow_le_rpow_of_exponent_le q.le ?_
      simp; linarith
  have hRx : SymplecticTransfer.qv v ^ C * ‖xv χ a b v s β‖ ≤ SymplecticTransfer.qv v ^ (-2 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hxn (by positivity)).trans_eq ?_
    rw [← Real.rpow_add q0]; congr 1; ring
  have hRR : (SymplecticTransfer.qv v ^ C) ^ 2 * SymplecticTransfer.qv v ^ (-(s + β).re) ≤ (SymplecticTransfer.qv v ^ (-2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_mul q0.le, ← Real.rpow_add q0]
    refine Real.rpow_le_rpow_of_exponent_le q.le ?_
    push_cast; linarith
  obtain ⟨sp, H⟩ := hU K (a + 1) b (k + 1) σ hσ v W α (cL χ v) (SymplecticTransfer.qv v ^ C) (SymplecticTransfer.qv v ^ (-2 : ℝ)) s β (xv χ a b v s β) a.succ_pos un cs
    (fun i => ⟨h0 i, hC i⟩) (cL_mul' χ v) (fun y => hχ _) hur
  obtain ⟨i1, i2, i3, i4⟩ := H rfl l0 (by linarith) hRx hRR
  exact ⟨hxn, sp, i1, i2, i3, (sub_le_sub_right i4 1).trans (CMBaseChange.AsaiHolomorphy.pow_bd _ l0.le l2)⟩
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergParityCases
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergParityCases
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsArchimedeanUnitriangular psi GG)
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ}
set_option maxHeartbeats 800000 in
theorem core (hM : CmM) (hG : CmG) (hl : Glob) (hU : UnramifiedLocalIntegral) (hB : FinitePlaceLocalIntegral) (hA : Arch) (hu : EulerProductOnGroupPair)
    {σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)} (hσ : IsInterleaving σ) (hb : 0 < b) (π : Cusp K (Fin (k + 1))) (χ : Hecke K)
    (u : π.Unitary) (hχ : IsUnitaryHeckeCharacter₃ χ) :
    ∃ (z : ℂ) (C : ℝ) (S₀ : Finset (Pl K)), z.re = 0 ∧ 0 ≤ C ∧ (∀ v α, HeckeM (π.loc v) α → ∀ i, ‖α i‖ ≤ SymplecticTransfer.qv v ^ C) ∧
      ∀ S ⊇ S₀, ∀ α, Sat π S α → ∀ (β : ℝ) (s₀ : ℂ), ∃ I Ψ : ℂ → ℂ, Differentiable ℂ I ∧ Differentiable ℂ Ψ ∧ Ψ s₀ ≠ 0 ∧
        ∀ s : ℂ, 1 < s.re + b * β / (a + 1) → 2 * C + 4 ≤ (s + β).re → (C + 2 ≤ if a + 1 = b then β + 1 / 2 else s.re) →
        ∃ e, HasProd (fun v : {v // v ∉ S} => ((∏ i, (1 - α v.1 i * xv χ a b v.1 s β)) *
            lam (α v.1) (cL χ v.1 (SymplecticTransfer.unif v.1) * (SymplecticTransfer.qv v.1 : ℂ) ^ (-(s + β))))⁻¹) e ∧
          I s = (s + b * β / (a + 1) - 1 - z) * Ψ s * e := by
  have hn := k.succ_pos
  obtain ⟨C', hc⟩ := RankinSelbergTheory.HeckeEigenvalueBound.crude_holds₂ K _ π u
  have hc' : ∀ v α, HeckeM (π.loc v) α → ∀ i, ‖α i‖ ≤ SymplecticTransfer.qv v ^ |C'| := fun v α h i =>
    (hc v α h i).1.trans (Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ v).le (le_abs_self C'))
  obtain ⟨z, zr, gl⟩ := hl K a b k σ π χ hσ hb u hχ
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hG K (a + 1) b (k + 1) σ hσ
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := c9 χ
  have ae := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram (F := K)).and d6
  refine ⟨z, |C'|, (Filter.eventually_cofinite.1 ae).toFinset, zr, abs_nonneg _, hc', fun S sub α sat β s₀ => ?_⟩
  have hS : ∀ v ∉ S, SymplecticTransfer.Unram v (psi v) ∧ ∀ x : (Fv K v)ˣ, ‖(x : Fv K v)‖ = 1 → cL χ v x = 1 := fun v hv =>
    by_contra fun z => hv (sub ((Set.Finite.mem_toFinset _).2 z))
  have g := C4.gw (π := π) facEx hn u
  have sph : ∀ v, v ∉ S → ∃ W ∈ Wh (π.loc v) (psi v), SymplecticTransfer.IsCasselmanShalika (psi v) (α v) W := fun v hv =>
    sph_cs (g v).good (sat v hv) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (hS v hv).1 (g v).gen
  choose! Ws wm wc using sph
  choose Wb Φb e e0 wb φb ib using fun v => hB K (a + 1) b (k + 1) σ hσ v (π.loc v) (cL χ v) a.succ_pos (g v) (d5 v) (cL_mul' χ v) (cL_one' χ v)
  let W : ∀ v : Pl K, GLv (Fin (k + 1)) v → ℂ := fun v => if v ∈ S then Wb v else Ws v
  let Φ : ∀ v : Pl K, (Fin (a + 1) → Fv K v) → ℂ := fun v => if v ∈ S then Φb v else SymplecticTransfer.integralVectorIndicator _ v
  have wM : ∀ v, W v ∈ Wh (π.loc v) (psi v) := fun v => by
    simp only [W]; split_ifs with h
    exacts [wb v, wm v h]
  have hW : Adm true π W := ⟨fun v => C4.ψt v ▸ wM v, C4.ae_spherical_of_isCasselmanShalika (S := S) (α := α) (ψ := psi) fun v hv => by
    simp only [W, if_neg hv]; exact wc v hv⟩
  have hΦ : AdmΦ Φ := C4.admΦ (S := S) (fun v => by simp only [Φ]; split_ifs; exacts [φb v, integralIndicator_mem_schwartzBruhat₂]) fun v hv => if_neg hv
  let μ : Measure (G K (a + 1)) := Measure.haar
  let μ' : Measure (G K b) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  have hμ' : μ'.IsHaarMeasure := inferInstance
  obtain ⟨DN, dN⟩ := (RankinSelbergTheory.L2.exists_fundamentalDomain_holds K (a + 1) μ hμ).1 0
  obtain ⟨DN', dN'⟩ := (RankinSelbergTheory.L2.exists_fundamentalDomain_holds K b μ' hμ').1 0
  obtain ⟨ν, hν⟩ := (RankinSelbergTheory.L1.sec K (a + 1)).1
  obtain ⟨ν', hν'⟩ := (RankinSelbergTheory.L1.sec K b).1
  obtain ⟨c, c0, Eu⟩ := hu K (a + 1) b μ μ' DN DN' ν ν' hμ hμ' dN dN' hν hν'
  obtain ⟨Ω, hΩ, A⟩ := hA K (a + 1) b (k + 1) σ hσ ν ν' χ s₀ β hν hν'
  obtain ⟨f, kf, gg⟩ := gl μ μ' DN DN' hμ hμ' dN dN' Ω hΩ
  obtain ⟨I, dI, eI⟩ := gg W Φ β hW hΦ
  obtain ⟨a1, a2, a3⟩ := A f kf
  have pc : ∏ v ∈ S, e v ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => e0 v
  refine ⟨I, fun s => c * (∫ p, fI σ f χ s β p ∂ν.prod ν') * ∏ v ∈ S, e v, dI, (a2.const_mul _).mul_const _,
    mul_ne_zero (mul_ne_zero (by exact_mod_cast c0.ne') a3) pc, fun s h1 h2 h3 => ?_⟩
  have bad : ∀ v ∈ S, Fl σ (W v) (Φ v) (cL χ v) s β = Fl σ (Wb v) (Φb v) (cL χ v) s β := fun v hv => by simp only [W, Φ, if_pos hv]
  have eW : ∀ v ∉ S, Fl σ (W v) (Φ v) (cL χ v) s β = Fl σ (Ws v) (SymplecticTransfer.integralVectorIndicator _ v) (cL χ v) s β := fun v hv => by simp only [W, Φ, if_neg hv]
  have gd := fun v (hv : v ∉ S) => good hU hσ (hS v hv).1 hχ (wc v hv) (fun i => hecke_ne (sat v hv) i) (fun i => hc' v _ (sat v hv) i)
    (hS v hv).2 s β h3 h2
  obtain ⟨i, E, ep, eq⟩ := Eu (fI σ f χ s β) (fun v => Fl σ (W v) (Φ v) (cL χ v) s β) (continuous_fI s β c1 d1 kf.1)
    (fun u u' hu hu' p => fI_mul_left_invariant_of_InN hG hσ kf χ s β u u' hu hu' p) (fun v => continuous_bumpFriedbergLocalIntegrand s β ((g v).cont (wM v)) ((isLocalBruhatFamily_of_admissible hΦ).1 v).1.continuous (d5 v))
    (fun v u u' hu hu' p => Fl_mul_left_invariant_of_UniT hM hσ a.succ_pos (wM v) (Φ v) (cL_mul' χ v) (cL_one' χ v) s β u u' hu hu' p)
    (by
      filter_upwards [S.eventually_cofinite_notMem] with v hv
      beta_reduce
      rw [eW v hv]; exact (gd v hv).2.1) (a1 s)
    (fun v => by
      beta_reduce
      by_cases hv : v ∈ S
      · rw [bad v hv]; exact (ib v s β).1
      · rw [eW v hv]; exact (gd v hv).2.2.1)
    (by
      refine ((SymplecticTransfer.summable_residueCard_rpow_neg₂ (F := K) one_lt_two).mul_left
        (2 * ((k + 1) * (k + 1) + (k + 1) : ℕ) * 2 ^ ((k + 1) * (k + 1) + (k + 1)) : ℝ)).of_norm_bounded_eventually ?_
      filter_upwards [S.eventually_cofinite_notMem] with v hv
      beta_reduce
      rw [eW v hv, Real.norm_of_nonneg (sub_nonneg.2 (gd v hv).2.2.2.2.1)]
      exact (gd v hv).2.2.2.2.2)
  have ec : ∀ v ∈ S, ∫ p, Fl σ (W v) (Φ v) (cL χ v) s β p ∂localPairMeasure (a + 1) b v = e v := fun v hv => by rw [bad v hv]; exact (ib v s β).2
  have r := CMBaseChange.AsaiHolomorphy.hp_compl S ep fun v hv => by
    beta_reduce
    rw [ec v hv]; exact e0 v
  beta_reduce at r
  have gv : ∀ v : {v // v ∉ S}, ∫ p, Fl σ (W v.1) (Φ v.1) (cL χ v.1) s β p ∂localPairMeasure (a + 1) b v.1 =
      ((∏ i, (1 - α v.1 i * xv χ a b v.1 s β)) * lam (α v.1) (cL χ v.1 (SymplecticTransfer.unif v.1) * (SymplecticTransfer.qv v.1 : ℂ) ^ (-(s + β))))⁻¹ := fun v => by
    rw [eW v.1 v.2]; exact (gd v.1 v.2).2.2.2.1
  rw [Finset.prod_congr rfl fun v hv => congrArg (·⁻¹) (ec v hv), Finset.prod_inv_distrib, funext gv] at r
  refine ⟨_, r, ?_⟩
  rw [eI s h1 i, eq]
  show _ = _ * (c * _ * ∏ v ∈ S, e v) * _
  field_simp
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergParityCases
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergParityCases
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open RankinSelbergTheory.Main
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ}
def Hyp (χ : Hecke K) (a b : ℕ) (S : Finset (Pl K)) (α : Pl K → Fin (k + 1) → ℂ) (C : ℝ) (z : ℂ) : Prop :=
  ∀ (β : ℝ) (s₀ : ℂ), ∃ I Ψ : ℂ → ℂ, Differentiable ℂ I ∧ Differentiable ℂ Ψ ∧ Ψ s₀ ≠ 0 ∧
    ∀ s : ℂ, 1 < s.re + b * β / (a + 1) → 2 * C + 4 ≤ (s + β).re → (C + 2 ≤ if a + 1 = b then β + 1 / 2 else s.re) →
    ∃ e, HasProd (fun v : {v // v ∉ S} => ((∏ i, (1 - α v.1 i * xv χ a b v.1 s β)) *
        lam (α v.1) (cL χ v.1 (SymplecticTransfer.unif v.1) * (SymplecticTransfer.qv v.1 : ℂ) ^ (-(s + β))))⁻¹) e ∧
      I s = (s + b * β / (a + 1) - 1 - z) * Ψ s * e
theorem q2_le (v : Pl K) : SymplecticTransfer.qv v ^ (-2 : ℝ) ≤ 1 / 2 := by
  refine (Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ v).le (show (-2 : ℝ) ≤ -1 by norm_num)).trans ?_
  rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos (SymplecticTransfer.two_le_residueCard₃ v)
theorem ax_bd {χ : Hecke K} (hχ : IsUnitaryHeckeCharacter₃ χ) {v : Pl K} {y : ℂ} {C : ℝ} (hy : ‖y‖ ≤ SymplecticTransfer.qv v ^ C) {s : ℂ} {β : ℝ}
    (hx : C + 2 ≤ if a + 1 = b then β + 1 / 2 else s.re) : ‖y * xv χ a b v s β‖ ≤ SymplecticTransfer.qv v ^ (-2 : ℝ) := by
  have q := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have hxn : ‖xv χ a b v s β‖ ≤ SymplecticTransfer.qv v ^ (-(C + 2)) := by
    unfold xv
    split_ifs with e
    · rw [if_pos e] at hx
      rw [norm_mul, show ‖cL χ v (SymplecticTransfer.unif v)‖ = 1 from hχ _, one_mul, nq]
      refine Real.rpow_le_rpow_of_exponent_le q.le ?_
      simp; linarith
    · rw [if_neg e] at hx
      rw [nq]
      refine Real.rpow_le_rpow_of_exponent_le q.le ?_
      simp; linarith
  rw [norm_mul]
  refine (mul_le_mul hy hxn (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add q0]; congr 1; ring
theorem lam_quot {u l : ℂ} (hu : u ≠ 0) : l⁻¹ = (u⁻¹)⁻¹ * (u * l)⁻¹ := by
  rw [inv_inv, mul_inv, mul_inv_cancel_left₀ hu]
theorem even_case {χ : Hecke K} (hχ : IsUnitaryHeckeCharacter₃ χ) {S : Finset (Pl K)} {α : Pl K → Fin (k + 1) → ℂ} {C : ℝ} {z : ℂ} (C0 : 0 ≤ C)
    (hC : ∀ v ∉ S, ∀ i, ‖α v i‖ ≤ SymplecticTransfer.qv v ^ C) (H : Hyp χ a (a + 1) S α C z) : ∃ (f : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ f ∧
      ∀ s : ℂ, x₀ < s.re → ∃ e, HasProd (fun v : {v // v ∉ S} => (lam (α v.1) (cL χ v.1 (SymplecticTransfer.unif v.1) * (SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) e ∧
        f s = (s - 1 - z) * e := by
  have hx : ∀ s : ℂ, C + 2 ≤ if a + 1 = a + 1 then (C + 2) + 1 / 2 else s.re := fun s => by rw [if_pos rfl]; linarith
  have xi : ∀ (v : Pl K) s, xv χ a (a + 1) v s (C + 2) = xv χ a (a + 1) v 0 (C + 2) := fun v s => by simp only [xv, if_true]
  obtain ⟨P, P0, hP⟩ := conv (ι := {v // v ∉ S}) (y := fun v i => α v.1 i * xv χ a (a + 1) v.1 0 (C + 2))
    (r := fun v => SymplecticTransfer.qv v.1 ^ (-2 : ℝ)) (fun v i => ax_bd hχ (hC v.1 v.2 i) (hx 0)) (fun v => q2_le v.1)
    ((SymplecticTransfer.summable_residueCard_rpow_neg₂ (F := K) one_lt_two).subtype _)
  have a0 : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast a.succ_ne_zero
  have a0' : (a : ℝ) + 1 ≠ 0 := by exact_mod_cast a.succ_ne_zero
  obtain ⟨f, df, pf⟩ := glue (x₀ := 2 * C + 4) (Q := fun s => s - 1 - z) (Z := fun s (v : {v // v ∉ S}) =>
    (lam (α v.1) (cL χ v.1 (SymplecticTransfer.unif v.1) * (SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) fun s₀ => by
    obtain ⟨I, Ψ, dI, dΨ, n0, h⟩ := H (C + 2) (s₀ - ((C + 2 : ℝ) : ℂ))
    refine ⟨fun s => I (s - ((C + 2 : ℝ) : ℂ)), fun s => Ψ (s - ((C + 2 : ℝ) : ℂ)) * P, dI.comp (by fun_prop),
      (dΨ.comp (by fun_prop)).mul_const _, mul_ne_zero n0 P0, fun s hs => ?_⟩
    have ee : ((a + 1 : ℕ) : ℝ) * (C + 2) / (a + 1) = C + 2 := by push_cast; field_simp
    obtain ⟨e', p, q⟩ := h (s - ((C + 2 : ℝ) : ℂ)) (by
      rw [ee]; simp only [Complex.sub_re, Complex.ofReal_re]; linarith) (by simp only [sub_add_cancel]; exact hs.le) (hx _)
    refine ⟨P⁻¹ * e', hp_quot hP p P0 fun v => ?_, ?_⟩
    · simp only [sub_add_cancel, xi v.1 (s - ((C + 2 : ℝ) : ℂ))]
      exact lam_quot (prod_ne fun i => (ax_bd hχ (hC v.1 v.2 i) (hx 0)).trans (q2_le v.1))
    · have eT : s - ((C + 2 : ℝ) : ℂ) + ((a + 1 : ℕ) : ℂ) * ((C + 2 : ℝ) : ℂ) / (a + 1) - 1 - z = s - 1 - z := by
        push_cast; field_simp; ring
      show I _ = _
      rw [q, eT]; field_simp
  exact ⟨f, _, df, pf⟩
theorem odd_case {χ : Hecke K} (hχ : IsUnitaryHeckeCharacter₃ χ) {S : Finset (Pl K)} {α : Pl K → Fin (k + 1) → ℂ} {C : ℝ} {z : ℂ} {L : ℂ → ℂ} (C0 : 0 ≤ C)
    (hC : ∀ v ∉ S, ∀ i, ‖α v i‖ ≤ SymplecticTransfer.qv v ^ C) (H : Hyp χ a a S α C z) (dL : Differentiable ℂ L)
    (hL : ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (∏ i, (1 - α v.1 i * (SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (L s))
    (nz : ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) : ∃ (f : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ f ∧
      ∀ s : ℂ, x₀ < s.re → ∃ e, HasProd (fun v : {v // v ∉ S} => (lam (α v.1) (cL χ v.1 (SymplecticTransfer.unif v.1) * (SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) e ∧
        f s = e := by
  have a0 : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast a.succ_ne_zero
  have a0' : (a : ℝ) + 1 ≠ 0 := by exact_mod_cast a.succ_ne_zero
  have a1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have na : ¬ a + 1 = a := by omega
  obtain ⟨f, df, pf⟩ := glue (x₀ := 2 * C + 4) (Q := fun _ => 1) (Z := fun s (v : {v // v ∉ S}) =>
    (lam (α v.1) (cL χ v.1 (SymplecticTransfer.unif v.1) * (SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) fun s₀ => by
    obtain ⟨β, b0, b1, T0⟩ : ∃ β : ℝ, β ≤ 0 ∧ 1 < (s₀ - β).re ∧ s₀ - β + a * β / (a + 1) - 1 - z ≠ 0 := by
      have m1 := min_le_left 0 (s₀.re - 2)
      have m2 := min_le_right 0 (s₀.re - 2)
      by_cases hz : s₀ - (min 0 (s₀.re - 2) : ℝ) + a * (min 0 (s₀.re - 2) : ℝ) / (a + 1) - 1 - z = 0
      · refine ⟨min 0 (s₀.re - 2) - 1, by linarith, ?_, ?_⟩
        · simp only [Complex.sub_re, Complex.ofReal_re]; linarith
        · have : s₀ - ((min 0 (s₀.re - 2) - 1 : ℝ) : ℂ) + a * ((min 0 (s₀.re - 2) - 1 : ℝ) : ℂ) / (a + 1) - 1 - z =
              (s₀ - (min 0 (s₀.re - 2) : ℝ) + a * (min 0 (s₀.re - 2) : ℝ) / (a + 1) - 1 - z) + 1 / (a + 1) := by
            push_cast; field_simp; ring
          rw [this, hz, zero_add]
          exact one_div_ne_zero a0
      · refine ⟨min 0 (s₀.re - 2), m1, ?_, hz⟩
        simp only [Complex.sub_re, Complex.ofReal_re]; linarith
    obtain ⟨I, Ψ, dI, dΨ, n0, h⟩ := H β (s₀ - β)
    refine ⟨fun s => I (s - β), fun s => (s - β + a * β / (a + 1) - 1 - z) * Ψ (s - β) * L (s - β), dI.comp (by fun_prop),
      ((by fun_prop : Differentiable ℂ fun s : ℂ => s - β + a * β / (a + 1) - 1 - z).mul (dΨ.comp (by fun_prop))).mul (dL.comp (by fun_prop)),
      mul_ne_zero (mul_ne_zero T0 n0) (nz _ b1.le), fun s hs => ?_⟩
    have e1 : (a : ℝ) * β / (a + 1) = β - β / (a + 1) := by field_simp; ring
    have e2 : β / ((a : ℝ) + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg b0 a1.le
    have r1 : (s - β).re = s.re - β := by simp
    have hx : C + 2 ≤ if a + 1 = a then β + 1 / 2 else (s - β).re := by rw [if_neg na, r1]; linarith
    obtain ⟨e', p, q⟩ := h (s - β) (by rw [r1, e1]; linarith) (by simp only [sub_add_cancel]; exact hs.le) hx
    have l0 := nz (s - β) (by rw [r1]; linarith)
    refine ⟨(L (s - β))⁻¹ * e', hp_quot (hL (s - β) (by rw [r1]; linarith)) p l0 fun v => ?_, ?_⟩
    · simp only [sub_add_cancel]
      have xo : xv χ a a v.1 (s - β) β = (SymplecticTransfer.qv v.1 : ℂ) ^ (-(s - β)) := if_neg na
      rw [← xo]
      exact lam_quot (prod_ne fun i => (ax_bd hχ (hC v.1 v.2 i) hx).trans (q2_le v.1))
    · show I _ = _
      rw [q]; field_simp
  exact ⟨f, _, df, fun s hs => by
    obtain ⟨e, p, q⟩ := pf s hs
    exact ⟨e, p, by rw [q, one_mul]⟩⟩
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergParityCases
namespace CyclicBaseChange.BumpFriedbergIntegral
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory CMBaseChange BumpFriedbergParityCases
theorem BumpFriedbergParityCases.hecke_one_loc {F : Type} [Field F] [NumberField F] (v : Pl F) : (Hecke.one F).loc v = 1 := by
  have := Classical.epsilon_spec (p := fun c : (AdelicSymplecticBasics.Fv F v)ˣ →* ℂˣ => ∀ x, c x = (Hecke.one F).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x)) ⟨1, fun x => rfl⟩
  ext x; rw [Hecke.loc, this x]; rfl
theorem b1 (hE : InterleavingExists) (hM : CmM) (hG : CmG) (hl : Glob) (hU : UnramifiedLocalIntegral) (hB : FinitePlaceLocalIntegral) (hA : Arch) (hu : EulerProductOnGroupPair) : B1 := by
  intro K _ _ n π χ hn u hχ
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, b, hab, hsum, hb⟩ : ∃ a b : ℕ, (a + 1 = b ∨ a = b) ∧ a + 1 + b = k + 1 ∧ 0 < b :=
    ⟨(k + 2) / 2 - 1, (k + 1) / 2, by omega, by omega, by omega⟩
  obtain ⟨σ₀, h₀⟩ := hE.1 (a + 1) b (by omega)
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1), IsInterleaving σ := by
    refine ⟨σ₀.trans (finCongr hsum), fun i => ?_, fun j => ?_⟩
    · have := h₀.1 i
      simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]; omega
    · have := h₀.2 j
      simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]; omega
  obtain ⟨z, C, S₀, zr, C0, hC, H⟩ := core hM hG hl hU hB hA hu hσ hb π χ u hχ
  have ez : (z.im : ℂ) * Complex.I = z := by apply Complex.ext <;> simp [zr]
  refine ⟨z.im, S₀, fun S sub α sat => ?_⟩
  have hC' : ∀ v ∉ S, ∀ i, ‖α v i‖ ≤ SymplecticTransfer.qv v ^ C := fun v hv i => hC v _ (sat v hv) i
  have Hy := H S sub α sat
  rcases hab with e | e
  · subst e
    obtain ⟨f, x, df, pf⟩ := even_case hχ C0 hC' Hy
    have ev : Even (k + 1) := ⟨a + 1, by omega⟩
    exact ⟨f, x, df, fun s hs => by
      obtain ⟨e, p, q⟩ := pf s hs
      exact ⟨e, p, by rw [q, if_pos ev, ez]⟩⟩
  · subst e
    have ev : ¬ Even (k + 1) := by
      rintro ⟨m, hm⟩; omega
    have nd : ∀ t, ¬ RankinSelbergTheory.Du π (Hecke.one K).cusp t := by
      rintro t ⟨h, -⟩
      omega
    have s2 : RankinSelbergTheory.Sat (Hecke.one K).cusp S (fun _ _ => 1) := fun v _ => by
      have h1 := LocalCoefficients.BaseChangeRankOne.one_loc (Hecke.one K) v
      rw [hecke_one_loc] at h1
      exact (h1.hecke continuous_const _).2 (by simp [LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar])
    obtain ⟨L, dL, -, hL, nz⟩ := (RankinSelbergTheory.Main.part K (k + 1) 1 π (Hecke.one K).cusp S α _ k.succ_pos one_pos u
      (Hecke.unitary_of _ (by simp [Hecke.one])) sat s2).1 nd
    obtain ⟨f, x, df, pf⟩ := odd_case hχ C0 hC' Hy dL (fun s hs => by
      simpa [RankinSelbergTheory.eul] using hL s hs) nz
    exact ⟨f, x, df, fun s hs => by
      obtain ⟨e, p, q⟩ := pf s hs
      exact ⟨e, p, by rw [q, if_neg ev, one_mul]⟩⟩
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.AsaiPoleTheorem
open CMBaseChange
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
open CMBaseChange.AsaiHolomorphy
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main
theorem exists_entire_eq_mul_hasProd {ι : Type} {Z : ℂ → ι → ℂ} {x₀ : ℝ} {Q : ℂ → ℂ} (R : (ℂ → ℂ) → Prop)
    (h : ∀ s₀ : ℂ, ∃ I Ψ : ℂ → ℂ, R I ∧ Differentiable ℂ I ∧
      Differentiable ℂ Ψ ∧ Ψ s₀ ≠ 0 ∧ ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (Z s) a ∧ I s = Q s * Ψ s * a) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (Z s) a ∧ f s = Q s * a) ∧
      ∀ s₀, ∃ I, R I ∧ (f s₀ ≠ 0 → I s₀ ≠ 0) := by
  choose I Ψ rI dI dΨ n0 e using h
  have k : ∀ a b s, I a s * Ψ b s = I b s * Ψ a s := fun a b s => by
    have A : AnalyticOnNhd ℂ (fun s => I a s * Ψ b s) univ := ((dI a).mul (dΨ b)).differentiableOn.analyticOnNhd isOpen_univ
    have B : AnalyticOnNhd ℂ (fun s => I b s * Ψ a s) univ := ((dI b).mul (dΨ a)).differentiableOn.analyticOnNhd isOpen_univ
    refine A.eqOn_of_preconnected_of_eventuallyEq B isPreconnected_univ (z₀ := ((x₀ + 1 : ℝ) : ℂ)) (mem_univ _) ?_ (mem_univ s)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show ((x₀ + 1 : ℝ) : ℂ) ∈ {s : ℂ | x₀ < s.re} by simp)] with s hs
    obtain ⟨p, p1, p2⟩ := e a s hs
    obtain ⟨q, q1, q2⟩ := e b s hs
    simp only [p2, q2, p1.unique q1]; ring
  refine ⟨fun s => I s s / Ψ s s, fun s => ?_, fun s hs => ?_, fun s => ⟨I s, rI s, fun h z => h (by simp [z])⟩⟩
  · refine (((dI s s).div (dΨ s s) (n0 s)).congr_of_eventuallyEq ?_)
    filter_upwards [(dΨ s).continuous.continuousAt.eventually_ne (n0 s)] with t b
    show I t t / Ψ t t = I s t / Ψ s t
    rw [div_eq_div_iff (n0 t) b]; exact k t s t
  · obtain ⟨p, p1, p2⟩ := e s s hs
    refine ⟨p, p1, ?_⟩
    show I s s / Ψ s s = _
    rw [p2]; field_simp [n0 s]
end CyclicBaseChange.A.AsaiPoleTheorem
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.AsaiPoleTheorem
open CMBaseChange
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
open CMBaseChange.AsaiHolomorphy
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ} (E : CMBaseChange.Emb K L)
include E in
set_option maxHeartbeats 800000 in
theorem partialL_continuation_period_of_ne_zero (hG : CyclicBaseChange.A.FlickerIntegralContinuation) (hC : Cmp) (hJ : Conj) (hL : AsaiUnramifiedLocalIntegral) (hB : AsaiLocalIntegralAnyPlace) (hA : Arch)
    {π : Cusp L (Fin (n + 1))} {z : ℂ} (zr : z.re = 0) (zc : Cen π.1 z) : ∃ (S : Finset (Pl K)) (α : Pl L → Fin (n + 1) → ℂ),
      (∀ v ∉ S, ∀ w ∈ placesOver₃ L v, HeckeM (π.loc w) (α w)) ∧ ∀ S' ⊇ S, ∃ (f : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ f ∧
        (∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v : {v // v ∉ S'} =>
          ((asaiEulerPolynomial (placesOver₃ L v.1) fun w => ms (α w)).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) a ∧ f s = (s - 1 + z / nd K (Fin (n + 1))) * a) ∧
        (f (1 - z / nd K (Fin (n + 1))) ≠ 0 → Per E π) := by
  have u : π.Unitary := ⟨z, zr, zc⟩
  have nd0 : (nd K (Fin (n + 1)) : ℂ) ≠ 0 := by exact_mod_cast (archimedeanDimension_pos (K := K) (ι := Fin (n + 1))).ne'
  have hn := n.succ_pos
  obtain ⟨D⟩ := C4.exDat facEx RankinSelbergTheory.HeckeEigenvalueBound.crude_holds₂ hn hn u u
  obtain ⟨C, hc⟩ := RankinSelbergTheory.HeckeEigenvalueBound.crude_holds₂ L _ π u
  have δ1 : ∀ᶠ w : Pl L in cofinite, ‖algebraMap L (Fv L w) E.δ‖ = 1 := by
    filter_upwards [ev_int (algebraMap L (FiniteAdeles₄ L) E.δ), ev_int (algebraMap L (FiniteAdeles₄ L) (E.δ⁻¹ : Lˣ))] with w a b
    rw [ev_alg] at a b
    rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv] at b
    exact le_antisymm a ((inv_le_one₀ (by simp)).1 b)
  have ae := E.ae.and (eventually_forall_placesOver (K := K) (δ1.and D.S.eventually_cofinite_notMem))
  let S := (Filter.eventually_cofinite.1 ae).toFinset
  have hS : ∀ v ∉ S, (Spl L v ∨ Ine L v) ∧ ∀ w ∈ placesOver₃ L v, ‖algebraMap L (Fv L w) E.δ‖ = 1 ∧ w ∉ D.S := fun v hv =>
    by_contra fun z => hv ((Set.Finite.mem_toFinset _).2 z)
  refine ⟨S, D.α, fun v hv w hw => D.h w ((hS v hv).2 w hw).2, fun S' sub => ?_⟩
  choose Wb Φb c c0 wb φb ib using fun v => hB K L E (n + 1) v (fun w => π.loc w) hn D.g
  let W : ∀ w : Pl L, GLv (Fin (n + 1)) w → ℂ := fun w => if w.under (𝓞 K) ∈ S' then Wb (w.under (𝓞 K)) w else D.W w
  let Φ : ∀ v : Pl K, (Fin (n + 1) → Fv K v) → ℂ := fun v => if v ∈ S' then Φb v else SymplecticTransfer.integralVectorIndicator _ v
  have nS : ∀ w : Pl L, w.under (𝓞 K) ∉ S' → w ∉ D.S := fun w h => ((hS _ fun z => h (sub z)).2 w (mem_placesOver_iff_under_eq.2 rfl)).2
  have hW : Adm true π W := by
    refine ⟨fun w => C4.ψt w ▸ ?_, C4.ae_spherical_of_isCasselmanShalika (S := S'.biUnion (placesOver₃ L)) (α := D.α) (ψ := psi) fun w hw => ?_⟩
    · simp only [W]; split_ifs with e
      exacts [wb _ w, (D.w w (nS w e)).1]
    · have e : w.under (𝓞 K) ∉ S' := fun z => hw (Finset.mem_biUnion.2 ⟨_, z, mem_placesOver_iff_under_eq.2 rfl⟩)
      simp only [W, if_neg e]; exact (D.w w (nS w e)).2
  have hΦ : AdmΦ Φ := C4.admΦ (S := S') (fun v => by simp only [Φ]; split_ifs; exacts [φb v, integralIndicator_mem_schwartzBruhat₂]) fun v hv => if_neg hv
  have bad : ∀ v ∈ S', E.Fl W (Φ v) = E.Fl (Wb v) (Φb v) := fun v hv => by
    simp only [Φ, if_pos hv]
    exact Fl_congr_of_eq_on_plOv E (fun w hw => by simp only [W, mem_placesOver_iff_under_eq.1 hw, if_pos hv]) _
  have good : ∀ v ∉ S', ∀ s : ℂ, 4 * |C| + 2 < s.re → Integrable (E.Fl W (Φ v) s) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN _ v) ∧
      intN (E.Fl W (Φ v) s) = ((asaiEulerPolynomial (placesOver₃ L v) fun w => ms (D.α w)).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹ ∧
      1 ≤ ∫ g, ‖E.Fl W (Φ v) s g‖ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN _ v ∧ ∫ g, ‖E.Fl W (Φ v) s g‖ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN _ v - 1 ≤
        2 * ((n + 1) * (n + 1) : ℕ) * 2 ^ ((n + 1) * (n + 1)) * SymplecticTransfer.qv v ^ (-2 : ℝ) := fun v hv s hs => by
    have h := hS v fun z => hv (sub z)
    have q := SymplecticTransfer.one_lt_residueCard₇ v
    have q2 := SymplecticTransfer.two_le_residueCard₃ v
    have l : (SymplecticTransfer.qv v ^ (2 * |C|)) ^ 2 * SymplecticTransfer.qv v ^ (-s.re) ≤ SymplecticTransfer.qv v ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le q.le (by push_cast; linarith)
    have l2 : SymplecticTransfer.qv v ^ (-2 : ℝ) ≤ 1 / 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le q.le (show (-2 : ℝ) ≤ -1 by norm_num)).trans ?_
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos q2
    have l0 : 0 ≤ (SymplecticTransfer.qv v ^ (2 * |C|)) ^ 2 * SymplecticTransfer.qv v ^ (-s.re) := by positivity
    simp only [Φ, if_neg hv]
    refine (fun hy => ?_) (?_ : ∀ w ∈ placesOver₃ L v, SymplecticTransfer.Unram w (psi w) ∧ ‖algebraMap L (Fv L w) E.δ‖ = 1 ∧
      SymplecticTransfer.IsCasselmanShalika (psi w) (D.α w) (W w) ∧ ∀ i, D.α w i ≠ 0 ∧ ‖D.α w i‖ ≤ SymplecticTransfer.qv v ^ (2 * |C|))
    · obtain ⟨a, b, c, d⟩ := (hL K L E (n + 1) v W D.α (SymplecticTransfer.qv v ^ (2 * |C|)) s hn h.1 hy
        (Real.one_le_rpow q.le (by positivity))).2 (by linarith)
      exact ⟨a, b, c, (sub_le_sub_right d 1).trans ((pow_bd _ l0 (l.trans l2)).trans (by gcongr))⟩
    intro w hw
    have x := (h.2 w hw).2
    refine ⟨D.u w x, (h.2 w hw).1, ?_, fun i => ⟨hecke_ne (D.h w x) i, (hc w _ (D.h w x) i).1.trans ?_⟩⟩
    · simp only [W, mem_placesOver_iff_under_eq.1 hw, if_neg hv]; exact (D.w w x).2
    · refine (Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ w).le (le_abs_self C)).trans ?_
      rw [Real.rpow_mul (by linarith), Real.rpow_two]
      refine Real.rpow_le_rpow (SymplecticTransfer.residueCard_pos₃ w).le ?_ (abs_nonneg C)
      rcases h.1 with y | y
      · rw [(y.2 ⟨w, hw⟩).1]; nlinarith
      · exact (y.2 ⟨w, hw⟩).1.le
  let μ : Measure (G K (n + 1)) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨DN, dN⟩ := (RankinSelbergTheory.L2.exists_fundamentalDomain_holds K (n + 1) μ hμ).1 0
  obtain ⟨ν, hν⟩ := (RankinSelbergTheory.L1.sec K (n + 1)).1
  obtain ⟨e, e0, Eu⟩ := LocalIntegrandEulerProduct.euler_ex RankinSelbergTheory.Eu.euler hμ dN hν
  have LE := le_of E hC hn u hW hΦ
  obtain ⟨f, df, pf, pp⟩ := exists_entire_eq_mul_hasProd (x₀ := 4 * |C| + 2) (Q := fun s => s - 1 + z / nd K (Fin (n + 1))) (Z := fun s (v : {v // v ∉ S'}) =>
    ((asaiEulerPolynomial (placesOver₃ L v.1) fun w => ms (D.α w)).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹)
    (fun I => I (1 - z / nd K (Fin (n + 1))) ≠ 0 → Per E π) fun s₀ => by
    obtain ⟨Ω, hΩ, A⟩ := hA K L E (n + 1) ν s₀ hν
    obtain ⟨f, kf, g⟩ := hG K L E n π z zr zc μ DN hμ dN Ω hΩ
    obtain ⟨I, dI, eI, pI⟩ := g W Φ hW hΦ
    obtain ⟨a1, a2, a3⟩ := A f kf
    have pc : ∏ v ∈ S', c v ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => c0 v
    refine ⟨I, fun s => (nd K (Fin (n + 1)) : ℂ) * (e * (∫ h, f (E.κI h) * (adI h : ℂ) ^ s ∂ν) * ∏ v ∈ S', c v), pI, dI,
      ((a2.const_mul _).mul_const _).const_mul _,
      mul_ne_zero nd0 (mul_ne_zero (mul_ne_zero (by exact_mod_cast e0.ne') a3) pc), fun s hs => ?_⟩
    obtain ⟨c1, -, -, -, -, -, -, -, c9, -⟩ := hC K L E (n + 1)
    have cf : Continuous fun h => f (E.κI h) * (adI h : ℂ) ^ s :=
      (kf.1.comp ((continuous_const.mul (c1.comp (by fun_prop))).mul continuous_const).fst).mul
        ((ad_cpow_cont s).comp (by fun_prop))
    have nf : ∀ a, IsArchimedeanUnitriangular a → ∀ h, f (E.κI (a * h)) * (adI (a * h) : ℂ) ^ s = f (E.κI h) * (adI h : ℂ) ^ s := fun a ha h => by
      have k1 : E.κI (a * h) = E.κI a * E.κI h := by
        rw [Emb.κI, show ((a * h, 1) : G K (n + 1)) = (a, 1) * (h, 1) by simp]
        show _ = (E.κ (a, 1) * E.κ (h, 1)).1
        simp only [Emb.κ, map_mul]; congr 1; group
      have k2 : adI (a * h) = adI h := by
        rw [adI, show ((a * h, 1) : G K (n + 1)) = (a, 1) * (h, 1) by simp]
        exact ad_N _ (unitriangular_of_archimedean_unipotent ha) _
      rw [k1, kf.2.2.1 _ (c9 a ha).1, (c9 a ha).2, one_mul, k2]
    have hi : IntegrableOn (pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) fun v => E.Fl W (Φ v) s) DN μ := by
      rw [← localRankinSelbergIntegrand_eq_asaiLocalIntegrand]
      refine (Eu _ _ cf nf (LE.continuous_localRankinSelbergIntegrand s) (fun v a ha g => LE.localRankinSelbergIntegrand_unipotent_mul s v ha g) (LE.FF_almostEverywhereSpherical s)).2 (a1 s) ?_ ?_ <;> rw [localRankinSelbergIntegrand_eq_asaiLocalIntegrand]
      · intro v
        by_cases hv : v ∈ S'
        · simp only [bad v hv]; exact (ib v s).1
        · exact (good v hv s hs).1
      · refine ((SymplecticTransfer.summable_residueCard_rpow_neg₂ (F := K) one_lt_two).mul_left
          (2 * ((n + 1) * (n + 1) : ℕ) * 2 ^ ((n + 1) * (n + 1)) : ℝ)).of_norm_bounded_eventually ?_
        filter_upwards [S'.eventually_cofinite_notMem] with v hv
        rw [Real.norm_of_nonneg (sub_nonneg.2 (good v hv s hs).2.2.1)]
        exact (good v hv s hs).2.2.2
    have f0 : (fun h => f (E.κI h) * (adI h : ℂ) ^ s) ≠ 0 := fun z => by
      simpa [Emb.κI, Emb.κ, kf.2.1, adI, show ((1, 1) : G K (n + 1)) = 1 from rfl, ad, (ideleNorm_pos₂ _).ne'] using congrFun z 1
    obtain ⟨a, p, q⟩ := LE.euler Eu s (fun _ => ⟨cf, nf⟩) (localRankinSelbergIntegrand_eq_asaiLocalIntegrand E W Φ s ▸ hi) f0
    have p' : HasProd (fun v => intN (E.Fl W (Φ v) s)) a := by
      have : HasProd (fun v => intN (LocalRankinSelbergIntegrand (W1 E W) (fun _ _ => 1) Φ s v)) a := p
      rwa [localRankinSelbergIntegrand_eq_asaiLocalIntegrand] at this
    have ec : ∀ v ∈ S', intN (E.Fl W (Φ v) s) = c v := fun v hv => by rw [bad v hv]; exact (ib v s).2
    have r := hp_compl S' p' fun v hv => ec v hv ▸ c0 v
    rw [Finset.prod_congr rfl fun v hv => congrArg (·⁻¹) (ec v hv), Finset.prod_inv_distrib,
      funext fun v : {v // v ∉ S'} => (good v.1 v.2 s hs).2.1] at r
    refine ⟨_, r, ?_⟩
    rw [eI s (by linarith [abs_nonneg C]) hi, ← localRankinSelbergIntegrand_eq_asaiLocalIntegrand, q]
    field_simp
  obtain ⟨I, r1, r2⟩ := pp (1 - z / nd K (Fin (n + 1)))
  exact ⟨f, _, df, pf, fun h => r1 (r2 h)⟩
end CyclicBaseChange.A.AsaiPoleTheorem
end
end
