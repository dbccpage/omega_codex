import Gln.ArtinConjecture.GaloisFields.LFunctions.Continuation.DivisionOnCircles
set_option autoImplicit false
open Complex Filter Topology Metric Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContinuationQuotient
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.HankelTransformContinuation

variable {B : Base}

theorem analyticAt_eval_exp (p : ℂ[X]) (x : ℂ) : AnalyticAt ℂ (fun w => p.eval (exp w)) x := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 (Eventually.of_forall fun w => ?_)
  exact p.differentiableAt.comp w Complex.differentiableAt_exp

theorem eventually_eval_exp_ne_zero {p : ℂ[X]} (hp : p ≠ 0) (x : ℂ) : ∀ᶠ w in 𝓝[≠] x, p.eval (exp w) ≠ 0 := by
  rcases (analyticAt_eval_exp p x).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have h0 := AnalyticOnNhd.eq_of_eventuallyEq (f := fun w => p.eval (exp w)) (g := fun _ => (0 : ℂ))
      (fun w _ => analyticAt_eval_exp p w) analyticOnNhd_const h
    refine hp (p.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => exp ((n : ℝ) : ℂ)) (fun m n hmn => ?_) fun n => congrFun h0 _))
    simp only [← Complex.ofReal_exp, Complex.ofReal_inj, Real.exp_eq_exp, Nat.cast_inj] at hmn
    exact hmn
  · exact h

theorem gap {p : ℂ[X]} (hp : p ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    ∃ g : ℝ, 0 < g ∧ g ≤ γ ∧ g ≤ 1 ∧ ∀ z : ℂ, -g < z.re → z.re < 0 → p.eval (exp z) ≠ 0 := by
  have h1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ ζ ∈ p.roots.toFinset, Real.log ‖ζ‖ < 0 → g < -Real.log ‖ζ‖ := by
    refine (Filter.eventually_all_finset _).2 fun ζ _ => ?_
    by_cases h : Real.log ‖ζ‖ < 0
    · exact ((eventually_lt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds).mono fun g hg _ => hg
    · exact Eventually.of_forall fun g h' => absurd h' h
  have h2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g < min γ 1 :=
    (eventually_lt_nhds (lt_min hγ one_pos)).filter_mono nhdsWithin_le_nhds
  obtain ⟨g, hg1, hg2, hg0⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  refine ⟨g, hg0, hg2.le.trans (min_le_left _ _), hg2.le.trans (min_le_right _ _), fun z hz1 hz2 he => ?_⟩
  have hr : exp z ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]; exact he
  have h3 : Real.log ‖exp z‖ = z.re := by rw [Complex.norm_exp, Real.log_exp]
  have := hg1 _ hr
  rw [h3] at this
  linarith [this hz2]

def fn (p : ℂ[X]) (G : ℂ → ℂ) (a a' : B.P → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.re then D (sh a z) (st a') else G z / p.eval (exp z)

structure Pair (p : ℂ[X]) (γ : ℝ) (a a' : B.P → ℂ) (G : ℂ → ℂ) : Prop where
  ax : B.toPlaces.HasBoundedNormMultiplicity
  bb : ∀ p : B.P, bar (bar p) = p
  ne : p ≠ 0
  pos : 0 < γ
  sa : SumAt a
  sa' : SumAt a'
  an : AnalyticOnNhd ℂ G {z | -γ ≤ z.re ∧ z.re ≤ 1}
  eq : ∀ z : ℂ, 0 < z.re → z.re ≤ 1 → G z = p.eval (exp z) * D (sh a z) (st a')

variable {p : ℂ[X]} {γ : ℝ} {a a' : B.P → ℂ} {G : ℂ → ℂ}

theorem fn_pos (hP : Pair p γ a a' G) {x : ℂ} (hx : 0 < x.re) : AnalyticAt ℂ (fn p G a a') x := by
  refine (analytic_D hP.ax hP.bb hP.sa hP.sa' hx).congr ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx] with w hw
  exact (if_pos hw).symm

theorem fn_strip (hP : Pair p γ a a' G) {x : ℂ} (hx2 : x.re < 1) :
    fn p G a a' =ᶠ[𝓝[≠] x] fun w => G w / p.eval (exp w) := by
  filter_upwards [eventually_eval_exp_ne_zero hP.ne x, nhdsWithin_le_nhds
    ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hx2)] with w hw hw2
  unfold fn
  split
  · next h => rw [hP.eq w h (le_of_lt hw2), mul_div_cancel_left₀ _ hw]
  · rfl

theorem fn_mero (hP : Pair p γ a a' G) {x : ℂ} (hx : -γ < x.re) : MeromorphicAt (fn p G a a') x := by
  by_cases h : 0 < x.re
  · exact (fn_pos hP h).meromorphicAt
  · have h1 : x.re < 1 := by linarith [not_lt.1 h]
    exact ((hP.an x ⟨hx.le, h1.le⟩).meromorphicAt.div (analyticAt_eval_exp p x).meromorphicAt).congr (fn_strip hP h1).symm

theorem fn_cont (hP : Pair p γ a a' G) : Cont a a' (fn p G a a') := by
  refine ⟨⟨{z | -γ < z.re}, isOpen_lt continuous_const Complex.continuous_re, fun z hz => ?_, fun x hx => fn_mero hP hx⟩,
    fun z hz => if_pos hz⟩
  show -γ < z.re
  have : (0 : ℝ) ≤ z.re := hz
  linarith [hP.pos]

theorem quot (hP : Pair p γ a a' G) {g : ℝ} (hg0 : 0 < g) (hg : g ≤ γ)
    (hz : ∀ z : ℂ, -g < z.re → z.re < 0 → p.eval (exp z) ≠ 0)
    (ho : ∀ t : ℝ, 0 ≤ meromorphicOrderAt (fn p G a a') (t * I)) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q {z | -g < z.re} ∧ (∀ z : ℂ, 0 < z.re → Q z = D (sh a z) (st a')) ∧
      ∀ z : ℂ, -g < z.re → z.re < 1 → Q z * p.eval (exp z) = G z := by
  set f := fn p G a a' with hf
  have hU : MeromorphicOn f {z | -g < z.re} := fun x hx => fn_mero hP (lt_of_le_of_lt (neg_le_neg hg) hx)
  have ha : AnalyticOnNhd ℂ (toMeromorphicNFOn f {z | -g < z.re}) {z | -g < z.re} := fun x hx => by
    refine ((meromorphicNFOn_toMeromorphicNFOn f {z | -g < z.re}) hx).meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
    rw [meromorphicOrderAt_toMeromorphicNFOn hU hx]
    rcases lt_trichotomy x.re 0 with h | h | h
    · rw [meromorphicOrderAt_congr (fn_strip hP (by linarith))]
      exact ((hP.an x ⟨le_trans (neg_le_neg hg) (le_of_lt hx), by linarith⟩).div (analyticAt_eval_exp p x)
        (hz x hx h)).meromorphicOrderAt_nonneg
    · have e : x = (x.im : ℂ) * I := by apply Complex.ext <;> simp [h]
      rw [e]; exact ho _
    · exact (fn_pos hP h).meromorphicOrderAt_nonneg
  refine ⟨_, ha, fun z hz0 => ?_, fun z hz1 hz2 => ?_⟩
  · have hmem : -g < z.re := by linarith
    have h1 : toMeromorphicNFOn f {z | -g < z.re} =ᶠ[𝓝[≠] z] f := hU.toMeromorphicNFOn_eq_self_on_nhdsNE hmem
    have h2 := (((ha z hmem).continuousAt).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (fn_pos hP hz0).continuousAt).1 h1
    rw [h2.eq_of_nhds]
    exact if_pos hz0
  · have h1 : toMeromorphicNFOn f {z | -g < z.re} =ᶠ[𝓝[≠] z] f := hU.toMeromorphicNFOn_eq_self_on_nhdsNE hz1
    have h2 : (fun w => toMeromorphicNFOn f {z | -g < z.re} w * p.eval (exp w)) =ᶠ[𝓝[≠] z] G := by
      filter_upwards [h1, fn_strip hP hz2, eventually_eval_exp_ne_zero hP.ne z] with w e1 e2 e3
      rw [e1, hf, e2, div_mul_cancel₀ _ e3]
    exact ((((ha z hz1).mul (analyticAt_eval_exp p z)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hP.an z ⟨le_trans (neg_le_neg hg) (le_of_lt hz1), hz2.le⟩).continuousAt).1 h2).eq_of_nhds

end ArtinGaloisProofs.ContinuationQuotient
