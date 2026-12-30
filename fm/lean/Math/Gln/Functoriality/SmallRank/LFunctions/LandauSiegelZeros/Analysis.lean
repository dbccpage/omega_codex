import Mathlib
import Gln.ForMathlib.Compatibility.Statements
section
open Filter Topology Set Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.L
def Poly (f : ℂ → ℂ) : Prop := ∀ a b : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C * (1 + |s.im|) ^ N
def Jen : Prop := ∃ A > (0 : ℝ), ∀ (g h : ℂ → ℂ) (M β σ : ℝ) (r : ℕ), Differentiable ℂ g → Differentiable ℂ h → 3 ≤ M →
  (∀ s ∈ Metric.closedBall (2 : ℂ) 5, ‖g s‖ ≤ M) → 1 ≤ ‖g 2‖ → (∀ s : ℂ, 1 < s.re → g s ≠ 0) →
  (∀ s, g s = (s - β) ^ r * h s) → 3 / 4 ≤ β → β ≤ 1 → 1 < σ → σ ≤ 2 →
  r / (σ - β) ≤ (deriv g σ / g σ).re + A * Real.log M
def PhragmenLindelofBound₂ : Prop := ∀ R : ℕ, 7 ≤ R → ∃ A : ℕ, ∀ (g : ℂ → ℂ) (K : ℝ) (D : ℕ), Differentiable ℂ g → Poly g → 3 ≤ K → (3 : ℝ) ^ D ≤ K →
  (∀ s : ℂ, |s.re - 1 / 2| = R → ‖g s‖ ≤ K * (1 + |s.im|) ^ D) → ∀ s ∈ Metric.closedBall (2 : ℂ) 5, ‖g s‖ ≤ K ^ A
def Core : Prop := ∀ R : ℕ, 7 ≤ R → ∃ c > (0 : ℝ), ∀ (g h : ℂ → ℂ) (K β : ℝ) (D : ℕ), Differentiable ℂ g → Differentiable ℂ h → Poly g →
  3 ≤ K → (3 : ℝ) ^ D ≤ K → (∀ s : ℂ, |s.re - 1 / 2| = R → ‖g s‖ ≤ K * (1 + |s.im|) ^ D) → 1 ≤ ‖g 2‖ →
  (∀ s : ℂ, 1 < s.re → g s ≠ 0) → AntitoneOn (fun σ : ℝ => ‖g σ‖ / (σ - 1) ^ 3) (Ioi 1) →
  (∀ s, g s = (s - β) ^ 4 * h s) → β ≤ 1 - c / Real.log K
def dF (t : Multiset ℂ) (X : ℂ) : ℂ := (t.map fun a => 1 - a * X).prod
def tn (s t : Multiset ℂ) : Multiset ℂ := s.bind fun a => t.map (a * ·)
def Eul : Prop := ∀ (ι : Type) (q : ι → ℝ) (t : ι → Multiset ℂ) (N : ℕ) (B : ℝ) (D : ℂ → ℂ), (∀ v, 2 ≤ q v) →
  (∀ v, (t v).card ≤ N ∧ ∀ a ∈ t v, ‖a‖ = 1) → (∀ T : Finset ι, ∑ v ∈ T, q v ^ (-2 : ℝ) ≤ B) →
  (∀ s : ℂ, 1 < s.re → HasProd (fun v => (dF (tn (t v) ((t v).map (·⁻¹))) ((q v : ℂ) ^ (-s)))⁻¹) (D s)) →
  AntitoneOn (fun σ : ℝ => ‖D σ‖) (Ioi 1) ∧ (∀ σ : ℝ, 1 < σ → 1 ≤ ‖D σ‖) ∧ ∀ s : ℂ, 2 ≤ s.re → ‖D s‖ ≤ Real.exp (2 * N ^ 2 * B)
def InverseSquareNormSumBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))),
  ∑ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ) ≤ Module.finrank ℚ F
end CyclicBaseChange.L
end
end
section
open Filter Topology Set Complex Metric
noncomputable section
namespace CyclicBaseChange.L.JensenEstimates

def P (L : List ℂ) (s : ℂ) : ℂ := (L.map fun ρ => s - ρ).prod

theorem P_nil (s : ℂ) : P [] s = 1 := by simp [P]
theorem P_cons (a : ℂ) (L : List ℂ) (s : ℂ) : P (a :: L) s = (s - a) * P L s := by simp [P]
theorem P_append (L K : List ℂ) (s : ℂ) : P (L ++ K) s = P L s * P K s := by simp [P]
theorem P_replicate (r : ℕ) (b s : ℂ) : P (List.replicate r b) s = (s - b) ^ r := by
  simp [P, List.map_replicate, List.prod_replicate]

theorem P_diff (L : List ℂ) : Differentiable ℂ (P L) := by
  induction L with
  | nil => simp [funext P_nil]
  | cons a L ih =>
    have : P (a :: L) = fun s => (s - a) * P L s := funext (P_cons a L)
    rw [this]
    exact (differentiable_id.sub_const a).mul ih

theorem P_lower (L : List ℂ) (hL : ∀ ρ ∈ L, ‖ρ - 2‖ ≤ 2) (s : ℂ) (hs : ‖s - 2‖ = 5) :
    (3 : ℝ) ^ L.length ≤ ‖P L s‖ := by
  induction L with
  | nil => simp [P_nil]
  | cons a L ih =>
    have h1 := ih fun ρ hρ => hL ρ (List.mem_cons_of_mem _ hρ)
    have h2 := hL a List.mem_cons_self
    have h3 : 3 ≤ ‖s - a‖ := by
      have := norm_sub_le (s - a) (2 - a)
      have e : s - a - (2 - a) = s - 2 := by ring
      rw [e, hs, norm_sub_rev 2 a] at this
      linarith
    rw [P_cons, norm_mul, List.length_cons, pow_succ']
    gcongr

theorem P_upper (L : List ℂ) (hL : ∀ ρ ∈ L, ‖ρ - 2‖ ≤ 2) : ‖P L 2‖ ≤ (2 : ℝ) ^ L.length := by
  induction L with
  | nil => simp [P_nil]
  | cons a L ih =>
    have h1 := ih fun ρ hρ => hL ρ (List.mem_cons_of_mem _ hρ)
    have h2 := hL a List.mem_cons_self
    rw [P_cons, norm_mul, List.length_cons, pow_succ', norm_sub_rev]
    gcongr

theorem P_eq_zero {L : List ℂ} {ρ : ℂ} (h : ρ ∈ L) : P L ρ = 0 := by
  refine List.prod_eq_zero (List.mem_map.2 ⟨ρ, h, sub_self ρ⟩)

structure Good (g : ℂ → ℂ) (L : List ℂ) (u : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ u
  mem : ∀ ρ ∈ L, ‖ρ - 2‖ ≤ 2
  eq : ∀ s, g s = P L s * u s

theorem good_bound {g u : ℂ → ℂ} {L : List ℂ} {M : ℝ} (hM : 3 ≤ M)
    (hg : ∀ s ∈ closedBall (2 : ℂ) 5, ‖g s‖ ≤ M) (h2 : 1 ≤ ‖g 2‖) (G : Good g L u) :
    ((3 : ℝ) / 2) ^ L.length ≤ M ∧ ∀ s ∈ closedBall (2 : ℂ) 5, ‖u s‖ ≤ M * ‖u 2‖ := by
  have hp3 : (0 : ℝ) < 3 ^ L.length := by positivity
  have hp2 : (0 : ℝ) < 2 ^ L.length := by positivity
  have hsph : ∀ z ∈ frontier (ball (2 : ℂ) 5), ‖u z‖ ≤ M / 3 ^ L.length := by
    intro z hz
    rw [frontier_ball _ (by norm_num), mem_sphere_iff_norm] at hz
    have h1 := P_lower L G.mem z hz
    have h3 := hg z (by rw [mem_closedBall_iff_norm]; exact hz.le)
    rw [G.eq, norm_mul] at h3
    rw [le_div_iff₀ hp3]
    calc ‖u z‖ * 3 ^ L.length ≤ ‖u z‖ * ‖P L z‖ := by gcongr
      _ = ‖P L z‖ * ‖u z‖ := mul_comm _ _
      _ ≤ M := h3
  have hmax : ∀ s ∈ closedBall (2 : ℂ) 5, ‖u s‖ ≤ M / 3 ^ L.length := fun s hs =>
    norm_le_of_forall_mem_frontier_norm_le isBounded_ball G.diff.diffContOnCl hsph
      (by rwa [closure_ball _ (by norm_num)])
  have hu2 : 1 ≤ 2 ^ L.length * ‖u 2‖ := by
    calc (1 : ℝ) ≤ ‖g 2‖ := h2
      _ = ‖P L 2‖ * ‖u 2‖ := by rw [G.eq, norm_mul]
      _ ≤ _ := by gcongr; exact P_upper L G.mem
  have hq : (1 : ℝ) ≤ M * ((2 : ℝ) / 3) ^ L.length := by
    have := hmax 2 (by simp)
    rw [div_pow]
    calc (1 : ℝ) ≤ 2 ^ L.length * ‖u 2‖ := hu2
      _ ≤ 2 ^ L.length * (M / 3 ^ L.length) := by gcongr
      _ = _ := by ring
  have hpow : ((3 : ℝ) / 2) ^ L.length * ((2 : ℝ) / 3) ^ L.length = 1 := by
    rw [← mul_pow]; norm_num
  refine ⟨?_, fun s hs => ?_⟩
  · have : (0 : ℝ) < (3 / 2) ^ L.length := by positivity
    nlinarith
  · have hM0 : 0 ≤ M := by linarith
    calc ‖u s‖ ≤ M / 3 ^ L.length := hmax s hs
      _ ≤ M / 3 ^ L.length * (2 ^ L.length * ‖u 2‖) := le_mul_of_one_le_right (by positivity) hu2
      _ = M * ‖u 2‖ * (((2 : ℝ) / 3) ^ L.length) := by rw [div_pow]; field_simp
      _ ≤ M * ‖u 2‖ * 1 := by
        gcongr
        exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = _ := mul_one _

theorem peel {g : ℂ → ℂ} {M : ℝ} (hM : 3 ≤ M)
    (hg : ∀ s ∈ closedBall (2 : ℂ) 5, ‖g s‖ ≤ M) (h2 : 1 ≤ ‖g 2‖) (K : ℕ)
    (hK : M < ((3 : ℝ) / 2) ^ K) (k : ℕ) : ∀ (L : List ℂ) (u : ℂ → ℂ), Good g L u →
    K ≤ L.length + k →
    ∃ (L' : List ℂ) (v : ℂ → ℂ), Good g (L' ++ L) v ∧ ∀ s ∈ closedBall (2 : ℂ) 2, v s ≠ 0 := by
  induction k with
  | zero =>
    intro L u G hk
    exfalso
    have h1 := (good_bound hM hg h2 G).1
    have h3 : ((3 : ℝ) / 2) ^ K ≤ (3 / 2) ^ L.length :=
      pow_le_pow_right₀ (by norm_num) (by simpa using hk)
    linarith
  | succ k ih =>
    intro L u G hk
    by_cases hz : ∀ s ∈ closedBall (2 : ℂ) 2, u s ≠ 0
    · exact ⟨[], u, by simpa using G, hz⟩
    · push Not at hz
      obtain ⟨z, hz, hz0⟩ := hz
      have hd : Differentiable ℂ (dslope u z) := by
        have := (Complex.differentiableOn_dslope (f := u) (c := z) (s := univ) univ_mem).2
          G.diff.differentiableOn
        exact differentiableOn_univ.1 this
      have G' : Good g (z :: L) (dslope u z) := by
        refine ⟨hd, ?_, fun s => ?_⟩
        · intro ρ hρ
          rcases List.mem_cons.1 hρ with rfl | hρ
          · rwa [mem_closedBall_iff_norm] at hz
          · exact G.mem ρ hρ
        · have := sub_smul_dslope u z s
          rw [hz0, sub_zero, smul_eq_mul] at this
          rw [G.eq, P_cons, ← this]
          ring
      obtain ⟨L', v, hv, hv0⟩ := ih (z :: L) _ G' (by simp only [List.length_cons]; omega)
      exact ⟨L' ++ [z], v, by simpa using hv, hv0⟩

end CyclicBaseChange.L.JensenEstimates
end
end
section
open Filter Topology Set Complex Metric
noncomputable section
namespace CyclicBaseChange.L.JensenEstimates

theorem log_bound {u : ℂ → ℂ} (hd : Differentiable ℂ u) (h0 : ∀ s ∈ closedBall (2 : ℂ) 2, u s ≠ 0)
    {M : ℝ} (hM : 3 ≤ M) (hb : ∀ s ∈ closedBall (2 : ℂ) 5, ‖u s‖ ≤ M * ‖u 2‖) (σ : ℂ)
    (hσ : ‖σ - 2‖ ≤ 1) : ‖deriv u σ / u σ‖ ≤ 12 * Real.log M := by
  have hm : 0 < Real.log M := Real.log_pos (by linarith)
  have h0' : ∀ s ∈ ball (2 : ℂ) 2, u s ≠ 0 := fun s hs => h0 s (ball_subset_closedBall hs)
  have hq : DifferentiableOn ℂ (fun s => deriv u s / u s) (ball (2 : ℂ) 2) :=
    DifferentiableOn.div (hd.differentiableOn.deriv isOpen_ball) hd.differentiableOn h0'
  obtain ⟨F, hF⟩ := hq.isExactOn_ball
  set E : ℂ → ℂ := fun s => F s - F 2 with hEdef
  have hE : ∀ z ∈ ball (2 : ℂ) 2, HasDerivAt E (deriv u z / u z) z :=
    fun z hz => (hF z hz).sub_const _
  have hE2 : E 2 = 0 := by simp [hEdef]
  have hEd : DifferentiableOn ℂ E (ball (2 : ℂ) 2) :=
    fun z hz => (hE z hz).differentiableAt.differentiableWithinAt
  have hψ : ∀ z ∈ ball (2 : ℂ) 2, HasDerivAt (fun s => u s * Complex.exp (-E s)) 0 z := by
    intro z hz
    have h1 := (hd z).hasDerivAt.mul (hE z hz).neg.cexp
    have e : u z * (deriv u z / u z) = deriv u z := mul_div_cancel₀ _ (h0' z hz)
    refine h1.congr_deriv ?_
    linear_combination (-Complex.exp (-E z)) * e
  have hconst : ∀ z ∈ ball (2 : ℂ) 2, u z * Complex.exp (-E z) = u 2 := by
    intro z hz
    have h2 : (2 : ℂ) ∈ ball (2 : ℂ) 2 := by simp
    have := isOpen_ball.is_const_of_deriv_eq_zero (𝕜 := ℂ) (convex_ball (2 : ℂ) 2).isPreconnected
      (f := fun s => u s * Complex.exp (-E s))
      (fun w hw => (hψ w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hψ w hw).deriv) hz h2
    simpa [hE2] using this
  have hre : ∀ z ∈ ball (2 : ℂ) 2, (E z).re ≤ Real.log M := by
    intro z hz
    have h1 := congrArg norm (hconst z hz)
    rw [norm_mul, Complex.norm_exp, neg_re, Real.exp_neg] at h1
    have hu2 : 0 < ‖u 2‖ := norm_pos_iff.2 (h0' 2 (by simp))
    have h3 := hb z (ball_subset_closedBall (ball_subset_ball (by norm_num) hz))
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h4 : ‖u z‖ = ‖u 2‖ * Real.exp (E z).re := by
      rw [← h1]; field_simp
    rw [h4] at h3
    nlinarith
  have hbc : ∀ w, ‖w - 2‖ ≤ 3 / 2 → ‖E w‖ ≤ 6 * Real.log M := by
    intro w hw
    have hshift : MapsTo (fun z : ℂ => z + 2) (ball 0 2) (ball (2 : ℂ) 2) := by
      intro z hz
      simpa [mem_ball_iff_norm] using hz
    have h1 := borelCaratheodory_zero (f := fun z => E (z + 2)) (M := Real.log M) (R := 2)
      (z := w - 2) hm
      (hEd.comp (by fun_prop) hshift)
      (fun z hz => hre _ (hshift hz)) (by norm_num)
      (by simp only [mem_ball_zero_iff]; linarith) (by simpa using hE2)
    simp only [sub_add_cancel] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - 2)]
  have hσb : σ ∈ ball (2 : ℂ) 2 := by rw [mem_ball_iff_norm]; linarith
  have hsub : closedBall σ (1 / 2) ⊆ ball (2 : ℂ) 2 := by
    intro z hz
    rw [mem_closedBall_iff_norm] at hz
    rw [mem_ball_iff_norm]
    have := norm_add_le (z - σ) (σ - 2)
    rw [sub_add_sub_cancel] at this
    linarith
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := σ) (R := 1 / 2)
    (C := 6 * Real.log M) (f := E) (by norm_num) ((hEd.mono hsub).diffContOnCl_ball subset_rfl)
    (fun z hz => hbc z (by
      rw [mem_sphere_iff_norm] at hz
      have := norm_add_le (z - σ) (σ - 2)
      rw [sub_add_sub_cancel] at this
      linarith))
  rw [(hE σ hσb).deriv] at hc
  linarith

theorem logDeriv_id_sub_const (a σ : ℂ) : logDeriv (fun s => s - a) σ = (σ - a)⁻¹ := by
  simp [logDeriv_apply, div_eq_mul_inv]

theorem re_mono (σ : ℝ) (L : List ℂ) (hL : ∀ ρ ∈ L, ρ.re < σ) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (h : f σ ≠ 0) :
    P L σ * f σ ≠ 0 ∧ (logDeriv f σ).re ≤ (logDeriv (fun s => P L s * f s) σ).re := by
  induction L with
  | nil => simpa [P_nil] using h
  | cons a L ih =>
    obtain ⟨i1, i2⟩ := ih fun ρ hρ => hL ρ (List.mem_cons_of_mem _ hρ)
    have ha := hL a List.mem_cons_self
    have hsa : (σ : ℂ) - a ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have e : (fun s => P (a :: L) s * f s) = fun s => (s - a) * (P L s * f s) := by
      funext s; rw [P_cons]; ring
    refine ⟨by rw [P_cons, mul_assoc]; exact mul_ne_zero hsa i1, ?_⟩
    rw [e, CompatibilityTheory.logDeriv_mul (σ : ℂ) (f := fun s => s - a)
      (g := fun s => P L s * f s) hsa i1 (by fun_prop) (((P_diff L).mul hf) _), logDeriv_id_sub_const, add_re]
    have : 0 ≤ (((σ : ℂ) - a)⁻¹).re := by
      rw [inv_re]
      have : 0 ≤ ((σ : ℂ) - a).re := by simp; linarith
      exact div_nonneg this (normSq_nonneg _)
    linarith

theorem re_pow (σ β : ℝ) (h : β < σ) (r : ℕ) (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h0 : f σ ≠ 0) :
    ((σ : ℂ) - β) ^ r * f σ ≠ 0 ∧
    (logDeriv (fun s => (s - β) ^ r * f s) σ).re = r / (σ - β) + (logDeriv f σ).re := by
  have hsa : (σ : ℂ) - β ≠ 0 := by
    rw [← ofReal_sub]; exact ofReal_ne_zero.2 (sub_ne_zero.2 h.ne')
  induction r with
  | zero => simpa using h0
  | succ r ih =>
    obtain ⟨i1, i2⟩ := ih
    have e : (fun s : ℂ => (s - β) ^ (r + 1) * f s) = fun s => (s - β) * ((s - β) ^ r * f s) := by
      funext s; ring
    refine ⟨by rw [pow_succ', mul_assoc]; exact mul_ne_zero hsa i1, ?_⟩
    rw [e, CompatibilityTheory.logDeriv_mul (σ : ℂ) (f := fun s => s - (β : ℂ)) hsa i1 (by fun_prop) (by fun_prop), logDeriv_id_sub_const,
      add_re, i2, ← ofReal_sub,
      ← ofReal_inv, ofReal_re]
    push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring

end CyclicBaseChange.L.JensenEstimates

namespace CyclicBaseChange.L
open CyclicBaseChange.L.JensenEstimates

theorem jensen_statement_holds : Jen := by
  refine ⟨12, by norm_num, ?_⟩
  intro g h M β σ r dg dh hM hgM h2 hne hfac hβ1 hβ2 hσ1 hσ2
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 3 / 2)
  have hβn : ‖(β : ℂ) - 2‖ ≤ 2 := by
    rw [← ofReal_ofNat, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have G0 : Good g (List.replicate r (β : ℂ)) h := by
    refine ⟨dh, fun ρ hρ => ?_, fun s => ?_⟩
    · rw [List.eq_of_mem_replicate hρ]; exact hβn
    · rw [P_replicate]; exact hfac s
  obtain ⟨L', v, G, hv⟩ := peel hM hgM h2 K hK K _ _ G0 (by omega)
  have hb := (good_bound hM hgM h2 G).2
  have hL : ∀ ρ ∈ L', ρ.re < σ := by
    intro ρ hρ
    by_contra hc
    have h1 : 1 < ρ.re := by linarith [not_lt.1 hc]
    apply hne ρ h1
    rw [G.eq, P_append, P_eq_zero hρ]
    simp
  have hσn : ‖(σ : ℂ) - 2‖ ≤ 1 := by
    rw [← ofReal_ofNat, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hvσ : v σ ≠ 0 := hv σ (by rw [mem_closedBall_iff_norm]; linarith)
  obtain ⟨m1, m2⟩ := re_mono σ L' hL v G.diff hvσ
  have hfd : Differentiable ℂ (fun s => P L' s * v s) := (P_diff L').mul G.diff
  obtain ⟨-, m3⟩ := re_pow σ β (by linarith) r _ hfd m1
  have hl := log_bound G.diff hv hM hb σ hσn
  have e : g = fun s => (s - β) ^ r * (P L' s * v s) := by
    funext s
    rw [G.eq, P_append, P_replicate]
    ring
  have hre : -(12 * Real.log M) ≤ (logDeriv v σ).re := by
    have := abs_le.1 ((abs_re_le_norm _).trans hl)
    rw [logDeriv_apply]
    exact this.1
  have : deriv g σ / g σ = logDeriv (fun s => (s - β) ^ r * (P L' s * v s)) σ := by
    rw [← e, logDeriv_apply]
  rw [this, m3]
  linarith

end CyclicBaseChange.L

end
end
section
open Filter Topology Set Complex
noncomputable section
namespace CyclicBaseChange.L.PhragmenLindelofStrip

lemma w_re (R : ℝ) (s : ℂ) : (s + ((R + 1 : ℝ) : ℂ)).re = s.re + R + 1 := by
  simp only [add_re, ofReal_re]; ring

lemma w_im (R : ℝ) (s : ℂ) : (s + ((R + 1 : ℝ) : ℂ)).im = s.im := by
  simp

lemma one_le_w {R : ℝ} {s : ℂ} (h : 1 / 2 - R ≤ s.re) : 1 ≤ ‖s + ((R + 1 : ℝ) : ℂ)‖ := by
  have h1 := Complex.abs_re_le_norm (s + ((R + 1 : ℝ) : ℂ))
  rw [w_re] at h1
  have h2 := le_abs_self (s.re + R + 1)
  linarith

lemma lb_w {R : ℝ} {s : ℂ} (h : 1 / 2 - R ≤ s.re) : 1 + |s.im| ≤ 2 * ‖s + ((R + 1 : ℝ) : ℂ)‖ := by
  have h1 := one_le_w h
  have h2 := Complex.abs_im_le_norm (s + ((R + 1 : ℝ) : ℂ))
  rw [w_im] at h2
  linarith

lemma w_ne {R : ℝ} {s : ℂ} (h : 1 / 2 - R ≤ s.re) : s + ((R + 1 : ℝ) : ℂ) ≠ 0 := by
  intro h0
  have := one_le_w h
  rw [h0] at this
  simp at this
  linarith

lemma quot_le {R : ℝ} {s : ℂ} (g : ℂ → ℂ) (D : ℕ) (h : 1 / 2 - R ≤ s.re) :
    ‖g s / (s + ((R + 1 : ℝ) : ℂ)) ^ D‖ ≤ ‖g s‖ := by
  rw [norm_div, norm_pow]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ (one_le_w h))

lemma quot_bd {R K : ℝ} {s : ℂ} (g : ℂ → ℂ) (D : ℕ) (h : 1 / 2 - R ≤ s.re) (hK : 0 ≤ K)
    (hD : (2 : ℝ) ^ D ≤ K) (hb : ‖g s‖ ≤ K * (1 + |s.im|) ^ D) :
    ‖g s / (s + ((R + 1 : ℝ) : ℂ)) ^ D‖ ≤ K ^ 2 := by
  have hw := one_le_w h
  have hp : 0 < ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := by positivity
  rw [norm_div, norm_pow, div_le_iff₀ hp]
  have h1 : (1 + |s.im|) ^ D ≤ (2 * ‖s + ((R + 1 : ℝ) : ℂ)‖) ^ D :=
    pow_le_pow_left₀ (by positivity) (lb_w h) D
  rw [mul_pow] at h1
  calc ‖g s‖ ≤ K * (1 + |s.im|) ^ D := hb
    _ ≤ K * (2 ^ D * ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D) := by gcongr
    _ = K * 2 ^ D * ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := by ring
    _ ≤ K * K * ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := by gcongr
    _ = K ^ 2 * ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := by ring

lemma one_add_pow_le_double_exp (N : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (1 + t) ^ N ≤ (N.factorial * Real.exp 1) * Real.exp (1 / c * Real.exp (c * t)) := by
  have h1 := Real.pow_div_factorial_le_exp (x := 1 + t) (by linarith) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  rw [div_le_iff₀ hf] at h1
  have h2 : t ≤ 1 / c * Real.exp (c * t) := by
    have := Real.add_one_le_exp (c * t)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
    nlinarith
  have h3 : Real.exp t ≤ Real.exp (1 / c * Real.exp (c * t)) := Real.exp_le_exp.2 h2
  calc (1 + t) ^ N ≤ Real.exp (1 + t) * N.factorial := h1
    _ = (N.factorial * Real.exp 1) * Real.exp t := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr

theorem strip {R K : ℝ} (hR : 0 < R) (g : ℂ → ℂ) (D : ℕ) (hg : Differentiable ℂ g) (hP : Poly g)
    (hK : 0 ≤ K) (hD : (2 : ℝ) ^ D ≤ K)
    (hb : ∀ s : ℂ, |s.re - 1 / 2| = R → ‖g s‖ ≤ K * (1 + |s.im|) ^ D) {s : ℂ}
    (h1 : 1 / 2 - R ≤ s.re) (h2 : s.re ≤ 1 / 2 + R) :
    ‖g s‖ ≤ K ^ 2 * ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := by
  have hp : 0 < ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := pow_pos (lt_of_lt_of_le one_pos (one_le_w h1)) D
  rw [← div_le_iff₀ hp, ← norm_pow, ← norm_div]
  obtain ⟨f, hfdef⟩ : ∃ f : ℂ → ℂ, ∀ z, f z = g z / (z + ((R + 1 : ℝ) : ℂ)) ^ D := ⟨_, fun _ => rfl⟩
  have hfe : f = fun z => g z / (z + ((R + 1 : ℝ) : ℂ)) ^ D := funext hfdef
  rw [← hfdef]
  have hdiff : ∀ z : ℂ, 1 / 2 - R ≤ z.re → DifferentiableAt ℂ f z := fun z hz => by
    rw [hfe]
    exact (hg z).fun_div ((differentiableAt_id.add_const _).fun_pow D) (pow_ne_zero _ (w_ne hz))
  have hcl : closure (re ⁻¹' Ioo (1 / 2 - R) (1 / 2 + R)) ⊆ {z : ℂ | 1 / 2 - R ≤ z.re} :=
    closure_minimal (fun z hz => le_of_lt hz.1) (isClosed_le continuous_const continuous_re)
  have hfd : DiffContOnCl ℂ f (re ⁻¹' Ioo (1 / 2 - R) (1 / 2 + R)) :=
    DifferentiableOn.diffContOnCl fun z hz => (hdiff z (hcl hz)).differentiableWithinAt
  have hc : 0 < Real.pi / (4 * R) := by positivity
  have hlt : Real.pi / (4 * R) < Real.pi / (1 / 2 + R - (1 / 2 - R)) := by
    have : 1 / 2 + R - (1 / 2 - R) = 2 * R := by ring
    rw [this]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hB : ∃ c < Real.pi / (1 / 2 + R - (1 / 2 - R)), ∃ B,
      f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (1 / 2 - R) (1 / 2 + R))]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨_, hlt, 1 / (Real.pi / (4 * R)), ?_⟩
    obtain ⟨C, N, hC⟩ := hP (1 / 2 - R) (1 / 2 + R)
    refine Asymptotics.IsBigO.of_bound (|C| * (N.factorial * Real.exp 1)) ?_
    refine eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_)
    have hz1 : 1 / 2 - R ≤ z.re := le_of_lt hz.1
    have hz2 : z.re ≤ 1 / 2 + R := le_of_lt hz.2
    have e1 := one_add_pow_le_double_exp N hc (abs_nonneg z.im)
    rw [Real.norm_eq_abs, Real.abs_exp]
    calc ‖f z‖ ≤ ‖g z‖ := by rw [hfdef]; exact quot_le g D hz1
      _ ≤ C * (1 + |z.im|) ^ N := hC z hz1 hz2
      _ ≤ |C| * (1 + |z.im|) ^ N := by gcongr; exact le_abs_self C
      _ ≤ |C| * ((N.factorial * Real.exp 1) * _) := by gcongr
      _ = _ := by ring
  have ha : ∀ z : ℂ, z.re = 1 / 2 - R → ‖f z‖ ≤ K ^ 2 := fun z hz => by
    have e : 1 / 2 - R - 1 / 2 = -R := by ring
    rw [hfdef]
    exact quot_bd g D hz.ge hK hD (hb z (by rw [hz, e, abs_neg, abs_of_pos hR]))
  have hbb : ∀ z : ℂ, z.re = 1 / 2 + R → ‖f z‖ ≤ K ^ 2 := fun z hz => by
    have e : 1 / 2 + R - 1 / 2 = R := by ring
    rw [hfdef]
    exact quot_bd g D (by rw [hz]; linarith) hK hD (hb z (by rw [hz, e, abs_of_pos hR]))
  exact PhragmenLindelof.vertical_strip hfd hB ha hbb h1 h2

theorem ld (g : ℂ → ℂ) (hg : Differentiable ℂ g) (hn : ∀ s : ℂ, 1 < s.re → g s ≠ 0)
    (hA : AntitoneOn (fun σ : ℝ => ‖g σ‖ / (σ - 1) ^ 3) (Ioi 1)) (σ : ℝ) (hσ : 1 < σ) :
    (deriv g σ / g σ).re ≤ 3 / (σ - 1) := by
  have hF : AntitoneOn (fun x : ℝ => ‖g x‖ ^ 2 / (x - 1) ^ 6) (Ioi 1) := by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) < x - 1 := sub_pos.2 hx
    have hy' : (0 : ℝ) < y - 1 := sub_pos.2 hy
    have h := hA hx hy hxy
    have h0 : 0 ≤ ‖g y‖ / (y - 1) ^ 3 := by positivity
    have h2 := pow_le_pow_left₀ h0 h 2
    simp only [div_pow, ← pow_mul] at h2
    simpa using h2
  have hs : (0 : ℝ) < σ - 1 := sub_pos.2 hσ
  have hG : HasDerivAt (fun y : ℝ => g y) (deriv g σ) σ := (hg σ).hasDerivAt.comp_ofReal
  have hN := hG.norm_sq
  have hP : HasDerivAt (fun x : ℝ => (x - 1) ^ 6) (6 * (σ - 1) ^ 5) σ := by
    simpa using ((hasDerivAt_id' σ).sub_const 1).fun_pow 6
  have hQ := hN.fun_div hP (by positivity)
  have hW := hF.derivWithin_nonpos (x := σ)
  rw [hQ.hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffWithinAt hσ)] at hW
  have hgn : g σ ≠ 0 := hn σ (by simpa using hσ)
  have hnp : 0 < ‖g σ‖ ^ 2 := by positivity
  set I := inner ℝ (g σ) (deriv g σ) with hI
  have hI1 : I * (σ - 1) ≤ 3 * ‖g σ‖ ^ 2 := by
    have hd : (0 : ℝ) < ((σ - 1) ^ 6) ^ 2 := by positivity
    rw [div_le_iff₀ hd, zero_mul, sub_nonpos] at hW
    have h5 : (0 : ℝ) < (σ - 1) ^ 5 := by positivity
    have : (I * (σ - 1)) * (2 * (σ - 1) ^ 5) ≤ (3 * ‖g σ‖ ^ 2) * (2 * (σ - 1) ^ 5) := by
      nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hI2 : (deriv g σ / g σ).re = I / ‖g σ‖ ^ 2 := by
    rw [hI, Complex.inner, Complex.div_re, ← Complex.normSq_eq_norm_sq]
    simp only [mul_re, conj_re, conj_im]
    ring
  rw [hI2, div_le_div_iff₀ hnp hs]
  linarith

end CyclicBaseChange.L.PhragmenLindelofStrip
end
end
section
open Filter Topology Set Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.L
namespace EulerProductPowerSums

theorem eulerPoly_cons₂ (a : ℂ) (m : Multiset ℂ) (X : ℂ) : dF (a ::ₘ m) X = (1 - a * X) * dF m X := by
  simp [dF]

def ps (m : Multiset ℂ) (k : ℕ) : ℂ := (m.map (· ^ k)).sum

def W (t : Multiset ℂ) : Multiset ℂ := tn t (t.map (·⁻¹))

theorem one_sub_ne {w : ℂ} (h : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro e
  have : w = 1 := by linear_combination -e
  rw [this] at h
  simp at h

theorem hs_one (a : ℂ) (x : ℝ) (ha : ‖a‖ = 1) (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun k : ℕ => (a ^ k).re * (x ^ k / k)) (-Real.log ‖1 - a * x‖) := by
  have hz : ‖a * (x : ℂ)‖ < 1 := by simpa [ha, abs_of_nonneg h0] using h1
  have h := Complex.reCLM.hasSum (hasSum_taylorSeries_neg_log hz)
  convert h using 1
  · funext k
    have : (a * (x : ℂ)) ^ k / (k : ℂ) = ((x ^ k / k : ℝ) : ℂ) * a ^ k := by
      push_cast
      rw [mul_pow]
      ring
    rw [this]
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
    ring
  · simp [Complex.log_re]

theorem hs (m : Multiset ℂ) (hm : ∀ a ∈ m, ‖a‖ = 1) (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    dF m x ≠ 0 ∧ HasSum (fun k : ℕ => (ps m k).re * (x ^ k / k)) (-Real.log ‖dF m x‖) := by
  induction m using Multiset.induction_on with
  | empty => simp [dF, ps, hasSum_zero]
  | cons a m ih =>
    have ha : ‖a‖ = 1 := hm a (Multiset.mem_cons_self a m)
    obtain ⟨i1, i2⟩ := ih fun b hb => hm b (Multiset.mem_cons_of_mem hb)
    have hz : ‖a * (x : ℂ)‖ < 1 := by simpa [ha, abs_of_nonneg h0] using h1
    have n1 := one_sub_ne hz
    refine ⟨by rw [eulerPoly_cons₂]; exact mul_ne_zero n1 i1, ?_⟩
    have h := (hs_one a x ha h0 h1).add i2
    convert h using 1
    · funext k
      simp only [ps, Multiset.map_cons, Multiset.sum_cons, Complex.add_re]
      ring
    · rw [eulerPoly_cons₂, norm_mul, Real.log_mul (norm_ne_zero_iff.2 n1) (norm_ne_zero_iff.2 i1)]
      ring

theorem ps_add (s t : Multiset ℂ) (k : ℕ) : ps (s + t) k = ps s k + ps t k := by
  simp [ps]

theorem ps_mul (a : ℂ) (t : Multiset ℂ) (k : ℕ) : ps (t.map (a * ·)) k = a ^ k * ps t k := by
  induction t using Multiset.induction_on with
  | empty => simp [ps]
  | cons b t ih =>
    simp only [ps, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [ih, mul_pow]
    ring

theorem multiset_powerSum_tensor (s t : Multiset ℂ) (k : ℕ) : ps (tn s t) k = ps s k * ps t k := by
  induction s using Multiset.induction_on with
  | empty => simp [ps, tn]
  | cons a s ih =>
    have e : tn (a ::ₘ s) t = t.map (a * ·) + tn s t := by simp [tn]
    rw [e, ps_add, ps_mul, ih]
    simp only [ps, Multiset.map_cons, Multiset.sum_cons]
    ring

theorem ps_inv (t : Multiset ℂ) (ht : ∀ a ∈ t, ‖a‖ = 1) (k : ℕ) :
    ps (t.map (·⁻¹)) k = conj (ps t k) := by
  induction t using Multiset.induction_on with
  | empty => simp [ps]
  | cons a t ih =>
    have i := ih fun b hb => ht b (Multiset.mem_cons_of_mem hb)
    have ha : ‖a‖ = 1 := ht a (Multiset.mem_cons_self a t)
    simp only [ps, Multiset.map_cons, Multiset.sum_cons, map_add, map_pow] at i ⊢
    rw [i, Complex.inv_eq_conj ha]

theorem W_re (t : Multiset ℂ) (ht : ∀ a ∈ t, ‖a‖ = 1) (k : ℕ) : (ps (W t) k).re = ‖ps t k‖ ^ 2 := by
  rw [W, multiset_powerSum_tensor, ps_inv t ht, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem W_norm (t : Multiset ℂ) (ht : ∀ a ∈ t, ‖a‖ = 1) : ∀ a ∈ W t, ‖a‖ = 1 := by
  intro a h
  simp only [W, tn, Multiset.mem_bind, Multiset.mem_map] at h
  obtain ⟨b, hb, c, ⟨d, hd, rfl⟩, rfl⟩ := h
  simp [ht b hb, ht d hd]

theorem card_tensor_multiset (s t : Multiset ℂ) : Multiset.card (tn s t) = Multiset.card s * Multiset.card t := by
  induction s using Multiset.induction_on with
  | empty => simp [tn]
  | cons a s ih =>
    have e : tn (a ::ₘ s) t = t.map (a * ·) + tn s t := by simp [tn]
    rw [e, Multiset.card_add, ih, Multiset.card_map, Multiset.card_cons]
    ring

theorem loc (t : Multiset ℂ) (ht : ∀ a ∈ t, ‖a‖ = 1) (x y : ℝ) (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y < 1) :
    0 < ‖dF (W t) x‖ ∧ ‖dF (W t) y‖ ≤ ‖dF (W t) x‖ ∧ ‖dF (W t) x‖ ≤ 1 := by
  obtain ⟨a1, a2⟩ := hs (W t) (W_norm t ht) x h0 (by linarith)
  obtain ⟨b1, b2⟩ := hs (W t) (W_norm t ht) y (by linarith) h1
  have pa := norm_pos_iff.2 a1
  have pb := norm_pos_iff.2 b1
  refine ⟨pa, ?_, ?_⟩
  · have h := hasSum_le (fun k => ?_) a2 b2
    · exact (Real.log_le_log_iff pb pa).1 (by linarith)
    · rw [W_re t ht]
      have : x ^ k / (k : ℝ) ≤ y ^ k / (k : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hxy k) (Nat.cast_nonneg k)
      exact mul_le_mul_of_nonneg_left this (by positivity)
  · have h := a2.nonneg fun k => by
      rw [W_re t ht]
      positivity
    have : Real.log ‖dF (W t) x‖ ≤ Real.log 1 := by
      rw [Real.log_one]
      linarith
    exact (Real.log_le_log_iff pa one_pos).1 this

theorem inv_bd (m : Multiset ℂ) (hm : ∀ a ∈ m, ‖a‖ = 1) (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ‖(dF m z)⁻¹‖ ≤ Real.exp (2 * Multiset.card m * ‖z‖) := by
  induction m using Multiset.induction_on with
  | empty => simp [dF]
  | cons a m ih =>
    have i := ih fun b hb => hm b (Multiset.mem_cons_of_mem hb)
    have ha : ‖a‖ = 1 := hm a (Multiset.mem_cons_self a m)
    have naz : ‖a * z‖ = ‖z‖ := by simp [ha]
    have lo : 1 - ‖z‖ ≤ ‖1 - a * z‖ := by
      have := norm_sub_norm_le (1 : ℂ) (a * z)
      rwa [naz, norm_one] at this
    have hy := norm_nonneg z
    have pos : 0 < ‖1 - a * z‖ := by linarith
    have e1 : ‖1 - a * z‖⁻¹ ≤ Real.exp (2 * ‖z‖) := by
      rw [inv_le_iff_one_le_mul₀ pos]
      have := Real.add_one_le_exp (2 * ‖z‖)
      nlinarith
    rw [eulerPoly_cons₂, mul_inv, norm_mul, norm_inv (1 - a * z)]
    have e2 : Real.exp (2 * (Multiset.card (a ::ₘ m) : ℕ) * ‖z‖)
        = Real.exp (2 * ‖z‖) * Real.exp (2 * Multiset.card m * ‖z‖) := by
      rw [← Real.exp_add, Multiset.card_cons]
      push_cast
      ring_nf
    rw [e2]
    exact mul_le_mul e1 i (norm_nonneg _) (Real.exp_pos _).le

end EulerProductPowerSums
end CyclicBaseChange.L
end
end
section
open Filter Topology Set Complex
open scoped ComplexConjugate
noncomputable section
namespace CyclicBaseChange.L.AnalyticConductorInequalities
def IsCompletedEulerProduct {ι : Type} (q : ι → ℝ) (t : ι → Multiset ℂ) (e : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → ∃ L, HasProd (fun v => (dF (t v) ((q v : ℂ) ^ (-s)))⁻¹) L ∧ f s = (s - 1) ^ e * L
theorem ent_ext {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) : f = g := by
  have af : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have ag : AnalyticOnNhd ℂ g univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  refine af.eq_of_eventuallyEq ag (z₀ := 2) ?_
  have o : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
  filter_upwards [o] with s hs using h s hs
theorem entire_eq_of_Ep {ι : Type} {q : ι → ℝ} {t : ι → Multiset ℂ} {e : ℕ} {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (a : IsCompletedEulerProduct q t e f) (b : IsCompletedEulerProduct q t e g) : f = g :=
  ent_ext hf hg fun s hs => by
    obtain ⟨L, h, e1⟩ := a s hs
    obtain ⟨L', h', e2⟩ := b s hs
    rw [e1, e2, h.unique h']
theorem eulerPoly_add₄ (x y : Multiset ℂ) (X : ℂ) : dF (x + y) X = dF x X * dF y X := by
  simp [dF, Multiset.map_add, Multiset.prod_add]
theorem eulerPoly_zero (X : ℂ) : dF 0 X = 1 := by simp [dF]
theorem eulerPoly_sum {J : Type} (s : Finset J) (w : J → Multiset ℂ) (X : ℂ) :
    dF (∑ j ∈ s, w j) X = ∏ j ∈ s, dF (w j) X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eulerPoly_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eulerPoly_add₄, ih]
theorem multisetTensor_add_left₃ (x y z : Multiset ℂ) : tn (x + y) z = tn x z + tn y z := by
  simp [tn, Multiset.add_bind]
theorem multisetTensor_add_right₃ (x y z : Multiset ℂ) : tn x (y + z) = tn x y + tn x z := by
  simp [tn, Multiset.map_add, Multiset.bind_add]
theorem multisetTensor_zero_left (z : Multiset ℂ) : tn 0 z = 0 := by simp [tn]
theorem multisetTensor_zero_right₂ (x : Multiset ℂ) : tn x 0 = 0 := by simp [tn]
theorem multisetTensor_sum_left₂ {J : Type} (s : Finset J) (w : J → Multiset ℂ) (z : Multiset ℂ) :
    tn (∑ j ∈ s, w j) z = ∑ j ∈ s, tn (w j) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multisetTensor_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, multisetTensor_add_left₃, ih]
theorem multisetTensor_sum_right₃ {J : Type} (s : Finset J) (w : J → Multiset ℂ) (x : Multiset ℂ) :
    tn x (∑ j ∈ s, w j) = ∑ j ∈ s, tn x (w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multisetTensor_zero_right₂]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, multisetTensor_add_right₃, ih]
theorem map_sum_inv {J : Type} (s : Finset J) (w : J → Multiset ℂ) :
    (∑ j ∈ s, w j).map (·⁻¹) = ∑ j ∈ s, (w j).map (·⁻¹) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]
theorem eulerPoly_tensor_inv_sum {J : Type} [Fintype J] (x : J → Multiset ℂ) (X : ℂ) :
    dF (tn (∑ j, x j) ((∑ j, x j).map (·⁻¹))) X = ∏ p : J × J, dF (tn (x p.1) ((x p.2).map (·⁻¹))) X := by
  rw [map_sum_inv, multisetTensor_sum_left₂, eulerPoly_sum, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [multisetTensor_sum_right₃, eulerPoly_sum]
theorem tn_singleton_one_left (x : Multiset ℂ) : tn {1} x = x := by simp [tn]
theorem tn_singleton_one_map_inv_right (x : Multiset ℂ) : tn x (({1} : Multiset ℂ).map (·⁻¹)) = x := by
  simp only [tn, Multiset.map_singleton, inv_one, mul_one]
  exact (Multiset.bind_singleton x id).trans (Multiset.map_id x)
theorem isCompletedEulerProduct_mul {ι : Type} {q : ι → ℝ} {t t' : ι → Multiset ℂ} {f g : ℂ → ℂ} (a : IsCompletedEulerProduct q t 0 f) (b : IsCompletedEulerProduct q t' 0 g) :
    IsCompletedEulerProduct q (fun v => t v + t' v) 0 (fun s => f s * g s) := fun s hs => by
  obtain ⟨L, h, e1⟩ := a s hs
  obtain ⟨L', h', e2⟩ := b s hs
  refine ⟨L * L', ?_, by show f s * g s = _; rw [e1, e2]; simp⟩
  convert h.mul h' using 2 with v
  rw [eulerPoly_add₄, mul_inv]
theorem eulerPoly_inv_conj (t : Multiset ℂ) (h : ∀ a ∈ t, ‖a‖ = 1) (X : ℂ) :
    dF (t.map (·⁻¹)) (conj X) = conj (dF t X) := by
  induction t using Multiset.induction_on with
  | empty => simp [dF]
  | cons a t ih =>
    have e := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have ha : a⁻¹ = conj a := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h a (Multiset.mem_cons_self a t)]; simp
    simp only [dF, Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, map_one] at e ⊢
    rw [e, ha]
theorem Ep_map_inv_conj {ι : Type} {q : ι → ℝ} {t : ι → Multiset ℂ} {f : ℂ → ℂ} (hq : ∀ v, 0 < q v)
    (h1 : ∀ v, ∀ a ∈ t v, ‖a‖ = 1) (hf : IsCompletedEulerProduct q t 0 f) :
    IsCompletedEulerProduct q (fun v => (t v).map (·⁻¹)) 0 (fun s => conj (f (conj s))) := fun s hs => by
  obtain ⟨L, hL, e⟩ := hf (conj s) (by simpa using hs)
  refine ⟨conj L, ?_, by show conj (f (conj s)) = _; rw [e]; simp⟩
  have := hL.map (starRingEnd ℂ) continuous_conj
  convert this using 2 with v
  simp only [Function.comp, map_inv₀]
  congr 1
  rw [← eulerPoly_inv_conj _ (h1 v)]
  congr 1
  have a : ((q v : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (hq v).le]; exact Real.pi_pos.ne
  have := Complex.conj_cpow (q v : ℂ) (-s) a
  simpa using this
theorem Poly_mul {f g : ℂ → ℂ} (hf : Poly f) (hg : Poly g) : Poly fun s => f s * g s := fun a b => by
  obtain ⟨C, N, h⟩ := hf a b
  obtain ⟨C', N', h'⟩ := hg a b
  refine ⟨C * C', N + N', fun s h1 h2 => ?_⟩
  have x1 := h s h1 h2
  have x2 := h' s h1 h2
  have p : 0 ≤ C' * (1 + |s.im|) ^ N' := (norm_nonneg _).trans x2
  calc ‖f s * g s‖ = ‖f s‖ * ‖g s‖ := norm_mul _ _
    _ ≤ (C * (1 + |s.im|) ^ N) * (C' * (1 + |s.im|) ^ N') := mul_le_mul x1 x2 (norm_nonneg _) ((norm_nonneg _).trans x1)
    _ = _ := by rw [pow_add]; ring
theorem Poly_prod {J : Type} (s : Finset J) (f : J → ℂ → ℂ) (h : ∀ j, Poly (f j)) : Poly fun z => ∏ j ∈ s, f j z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun a b => ⟨1, 0, fun s _ _ => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact Poly_mul (h a) ih
theorem fac {J : Type} [Fintype J] (f : J → ℂ → ℂ) (hf : ∀ j, Differentiable ℂ (f j)) (Z : Finset J) (β : ℂ)
    (hz : ∀ j ∈ Z, f j β = 0) : ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ s, ∏ j, f j s = (s - β) ^ Z.card * h s := by
  classical
  have ds : ∀ j, Differentiable ℂ (dslope (f j) β) := fun j => by
    have := (Complex.differentiableOn_dslope (c := β) (s := univ) (f := f j) univ_mem).2 (hf j).differentiableOn
    exact differentiableOn_univ.1 this
  refine ⟨fun s => (∏ j ∈ Z, dslope (f j) β s) * ∏ j ∈ Zᶜ, f j s,
    (Differentiable.fun_finsetProd fun j _ => ds j).mul (Differentiable.fun_finsetProd fun j _ => hf j), fun s => ?_⟩
  rw [← Finset.prod_mul_prod_compl Z, ← mul_assoc, Finset.card_eq_sum_ones, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have := sub_smul_dslope (f j) β s
  rw [hz j hj, sub_zero, smul_eq_mul] at this
  simp [this]
def ThreeByThreeEulerProductBound (R : ℕ) (c : ℝ) : Prop := ∀ (ι : Type) (q : ι → ℝ) (u : Fin 3 → ι → Multiset ℂ)
    (e : Fin 3 × Fin 3 → ℕ) (f : Fin 3 × Fin 3 → ℂ → ℂ) (N : ℕ) (B K₀ K β : ℝ) (M : ℕ), (∀ v, 2 ≤ q v) →
    (∀ v, (∑ j, u j v).card ≤ N ∧ ∀ a ∈ ∑ j, u j v, ‖a‖ = 1) → (∀ T : Finset ι, ∑ v ∈ T, q v ^ (-2 : ℝ) ≤ B) →
    ∑ p, e p = 3 → (∀ p, Differentiable ℂ (f p)) → (∀ p, Poly (f p)) →
    (∀ p, IsCompletedEulerProduct q (fun v => tn (u p.1 v) ((u p.2 v).map (·⁻¹))) (e p) (f p)) → (∀ p (s : ℂ), 1 ≤ s.re → f p s ≠ 0) → 1 ≤ K₀ →
    (∀ p (s : ℂ), s.re = 1 / 2 - R → ‖f p s‖ ≤ K₀ * (1 + |s.im|) ^ M * ‖f p (s + 2 * R)‖) → 3 ≤ K →
    (3 : ℝ) ^ (9 * M + 3) ≤ K → K₀ ^ 9 * (R + 1) ^ 3 * Real.exp (2 * N ^ 2 * B) ≤ K →
    (∃ Z : Finset (Fin 3 × Fin 3), Z.card = 4 ∧ ∀ p ∈ Z, f p β = 0) → β ≤ 1 - c / Real.log K
theorem exists_threeByThreeEulerProductBound (eu : Eul) (co : Core) (R : ℕ) (hR : 7 ≤ R) : ∃ c > 0, ThreeByThreeEulerProductBound R c := by
  obtain ⟨c, c0, hc⟩ := co R hR
  refine ⟨c, c0, ?_⟩
  intro ι q u e f N B K₀ K β M hq hu hB he df pf hE nz hK₀ left h3 h3D hK ⟨Z, hZ, hz⟩
  set g : ℂ → ℂ := fun s => ∏ p, f p s with hg
  have gd : Differentiable ℂ g := Differentiable.fun_finsetProd fun p _ => df p
  have gP : Poly g := Poly_prod _ _ pf
  set D : ℂ → ℂ := fun s => g s / (s - 1) ^ 3 with hDd
  have ne1 : ∀ s : ℂ, 1 < s.re → s - 1 ≠ 0 := fun s hs h => by
    have : s = 1 := sub_eq_zero.1 h
    rw [this] at hs; simp at hs
  have hD : ∀ s : ℂ, 1 < s.re → HasProd (fun v => (dF (tn (∑ j, u j v) ((∑ j, u j v).map (·⁻¹))) ((q v : ℂ) ^ (-s)))⁻¹) (D s) := by
    intro s hs
    have H := fun p => hE p s hs
    choose L hL e' using H
    have P := hasProd_prod (s := Finset.univ) fun p _ => hL p
    have eD : D s = ∏ p, L p := by
      have : g s = (s - 1) ^ 3 * ∏ p, L p := by
        simp only [hg]
        rw [Finset.prod_congr rfl fun p _ => e' p, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, he]
      simp only [hDd]
      rw [this, mul_div_cancel_left₀ _ (pow_ne_zero _ (ne1 s hs))]
    rw [eD]
    convert P using 2 with v
    rw [eulerPoly_tensor_inv_sum, Finset.prod_inv_distrib]
  obtain ⟨anti, ge1, le1⟩ := eu ι q (fun v => ∑ j, u j v) N B D hq hu hB hD
  have gs : ∀ s : ℂ, 1 < s.re → g s = (s - 1) ^ 3 * D s := fun s hs => by
    simp only [hDd]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (ne1 s hs))]
  have hR' : (7 : ℝ) ≤ R := by exact_mod_cast hR
  have E0 : 0 < Real.exp (2 * N ^ 2 * B) := Real.exp_pos _
  have right : ∀ s : ℂ, s.re = 1 / 2 + R → ‖g s‖ ≤ (R + 1) ^ 3 * (1 + |s.im|) ^ 3 * Real.exp (2 * N ^ 2 * B) := by
    intro s hs
    have h1 : 1 < s.re := by rw [hs]; linarith
    have h2 : 2 ≤ s.re := by rw [hs]; linarith
    rw [gs s h1, norm_mul, norm_pow, ← mul_pow]
    have n1 : ‖s - 1‖ ≤ (R + 1) * (1 + |s.im|) := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have a1 : |(s - 1).re| ≤ R := by
        simp only [sub_re, one_re, hs]; rw [abs_le]; constructor <;> linarith
      have a2 : (s - 1).im = s.im := by simp
      rw [a2]
      nlinarith [abs_nonneg s.im]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) n1 3) (le1 s h2) (norm_nonneg _) (by positivity)
  have hline : ∀ s : ℂ, |s.re - 1 / 2| = R → ‖g s‖ ≤ K * (1 + |s.im|) ^ (9 * M + 3) := by
    intro s hs
    have X1 : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    have K9 : 1 ≤ K₀ ^ 9 := one_le_pow₀ hK₀
    have Rp : (0 : ℝ) ≤ (R + 1) ^ 3 := by positivity
    have cases : s.re = 1 / 2 + R ∨ s.re = 1 / 2 - R := by
      rcases abs_eq (by positivity : (0 : ℝ) ≤ R) |>.1 hs with h | h
      · left; linarith
      · right; linarith
    rcases cases with h | h
    · refine (right s h).trans ?_
      have a1 : (1 + |s.im|) ^ 3 ≤ (1 + |s.im|) ^ (9 * M + 3) := pow_le_pow_right₀ X1 (by omega)
      have a2 : (R + 1 : ℝ) ^ 3 * Real.exp (2 * N ^ 2 * B) ≤ K := by
        refine le_trans ?_ hK
        have := mul_le_mul_of_nonneg_right K9 (show (0 : ℝ) ≤ (R + 1) ^ 3 * Real.exp (2 * N ^ 2 * B) by positivity)
        calc _ = 1 * ((R + 1 : ℝ) ^ 3 * Real.exp (2 * N ^ 2 * B)) := by ring
          _ ≤ _ := this
          _ = _ := by ring
      calc _ = ((R + 1 : ℝ) ^ 3 * Real.exp (2 * N ^ 2 * B)) * (1 + |s.im|) ^ 3 := by ring
        _ ≤ K * (1 + |s.im|) ^ (9 * M + 3) := mul_le_mul a2 a1 (by positivity) (by linarith)
    · have r2 : (s + 2 * R).re = 1 / 2 + R := by simp [h]; ring
      have i2 : (s + 2 * R).im = s.im := by simp
      have b := right _ r2
      rw [i2] at b
      have p : ‖g s‖ ≤ K₀ ^ 9 * (1 + |s.im|) ^ (9 * M) * ‖g (s + 2 * R)‖ := by
        simp only [hg, norm_prod]
        refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => left p s h).trans ?_
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        norm_num
        rw [← pow_mul, mul_comm M 9]
      refine p.trans ?_
      have X9 : (0 : ℝ) ≤ K₀ ^ 9 * (1 + |s.im|) ^ (9 * M) := by positivity
      refine (mul_le_mul_of_nonneg_left b X9).trans ?_
      calc _ = (K₀ ^ 9 * (R + 1) ^ 3 * Real.exp (2 * N ^ 2 * B)) * (1 + |s.im|) ^ (9 * M + 3) := by
            rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)
  have g2 : 1 ≤ ‖g 2‖ := by
    have := ge1 2 (by norm_num)
    have e2 := gs 2 (by simp)
    rw [e2]
    norm_num at this ⊢
    exact this
  have gnz : ∀ s : ℂ, 1 < s.re → g s ≠ 0 := fun s hs => Finset.prod_ne_zero_iff.2 fun p _ => nz p s hs.le
  have mem_gal_of_le_of_mem_gal : AntitoneOn (fun σ : ℝ => ‖g σ‖ / (σ - 1) ^ 3) (Ioi 1) := by
    have e : EqOn (fun σ : ℝ => ‖g σ‖ / (σ - 1) ^ 3) (fun σ : ℝ => ‖D σ‖) (Ioi 1) := fun σ hσ => by
      have h1 : (1 : ℝ) < σ := hσ
      have hp : (0 : ℝ) < σ - 1 := by linarith
      have e1 := gs σ (by simpa using h1)
      simp only
      rw [e1, norm_mul, norm_pow]
      have : ‖(σ : ℂ) - 1‖ = σ - 1 := by
        have : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
      rw [this]
      field_simp
    exact anti.congr e.symm
  obtain ⟨h, dh, hf⟩ := fac f df Z (β : ℂ) hz
  rw [hZ] at hf
  exact hc g h K β (9 * M + 3) gd dh gP h3 h3D hline g2 gnz mem_gal_of_le_of_mem_gal hf
theorem zeros {ι : Type} {q : ι → ℝ} {u : Fin 3 → ι → Multiset ℂ} {e : Fin 3 × Fin 3 → ℕ} {f : Fin 3 × Fin 3 → ℂ → ℂ} {β : ℝ}
    (hq : ∀ v, 0 < q v) (h1 : ∀ v, ∀ a ∈ u 1 v, ‖a‖ = 1) (df : ∀ p, Differentiable ℂ (f p))
    (hE : ∀ p, IsCompletedEulerProduct q (fun v => tn (u p.1 v) ((u p.2 v).map (·⁻¹))) (e p) (f p))
    (u0 : ∀ v, u 0 v = {1}) (e10 : e (1, 0) = 0) (e01 : e (0, 1) = 0) (e20 : e (2, 0) = 0) (e02 : e (0, 2) = 0)
    (e12 : e (1, 2) = 0) (e21 : e (2, 1) = 0) (hz : f (1, 0) β = 0)
    (hc : (∀ v, u 2 v = (u 1 v).map (·⁻¹)) ∨ ∃ (Y Y' : ι → Multiset ℂ) (E E' : ℂ → ℂ), Differentiable ℂ E ∧ Differentiable ℂ E' ∧
      IsCompletedEulerProduct q Y 0 E ∧ IsCompletedEulerProduct q Y' 0 E' ∧ (∀ v, tn (u 1 v) ((u 2 v).map (·⁻¹)) = u 1 v + Y v) ∧
      ∀ v, tn (u 2 v) ((u 1 v).map (·⁻¹)) = u 1 v + Y' v) :
    ∃ Z : Finset (Fin 3 × Fin 3), Z.card = 4 ∧ ∀ p ∈ Z, f p β = 0 := by
  have a10 : IsCompletedEulerProduct q (u 1) 0 (f (1, 0)) := by
    have := hE (1, 0)
    simp only [e10, u0, tn_singleton_one_map_inv_right] at this
    exact this
  have a01 : IsCompletedEulerProduct q (fun v => (u 1 v).map (·⁻¹)) 0 (f (0, 1)) := by
    have := hE (0, 1)
    simp only [e01, u0, tn_singleton_one_left] at this
    exact this
  have c1 : Differentiable ℂ fun s => conj (f (1, 0) (conj s)) := fun x => by
    have := (df (1, 0) (conj x)).conj_conj
    simpa [Function.comp_def] using this
  have z01 : f (0, 1) β = 0 := by
    have := entire_eq_of_Ep (df _) c1 a01 (Ep_map_inv_conj hq h1 a10)
    rw [this]
    simp [hz]
  rcases hc with h | ⟨Y, Y', E, E', dE, dE', aE, aE', hY, hY'⟩
  · have a20 : IsCompletedEulerProduct q (fun v => (u 1 v).map (·⁻¹)) 0 (f (2, 0)) := by
      have := hE (2, 0)
      simp only [e20, u0, tn_singleton_one_map_inv_right, h] at this
      exact this
    have a02 : IsCompletedEulerProduct q (u 1) 0 (f (0, 2)) := by
      have := hE (0, 2)
      simp only [e02, u0, tn_singleton_one_left, h, Multiset.map_map, Function.comp_def, inv_inv, Multiset.map_id'] at this
      exact this
    refine ⟨{(1, 0), (0, 1), (2, 0), (0, 2)}, by decide, fun p hp => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hz
    · exact z01
    · rw [entire_eq_of_Ep (df _) (df _) a20 a01]; exact z01
    · rw [entire_eq_of_Ep (df _) (df _) a02 a10]; exact hz
  · have a12 : IsCompletedEulerProduct q (fun v => u 1 v + Y v) 0 (f (1, 2)) := by
      have := hE (1, 2)
      simp only [e12, hY] at this
      exact this
    have a21 : IsCompletedEulerProduct q (fun v => u 1 v + Y' v) 0 (f (2, 1)) := by
      have := hE (2, 1)
      simp only [e21, hY'] at this
      exact this
    refine ⟨{(1, 0), (0, 1), (1, 2), (2, 1)}, by decide, fun p hp => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hz
    · exact z01
    · rw [entire_eq_of_Ep (df _) ((df (1, 0)).mul dE) a12 (isCompletedEulerProduct_mul a10 aE)]; simp [hz]
    · rw [entire_eq_of_Ep (df _) ((df (1, 0)).mul dE') a21 (isCompletedEulerProduct_mul a10 aE')]; simp [hz]
end CyclicBaseChange.L.AnalyticConductorInequalities
end
end
