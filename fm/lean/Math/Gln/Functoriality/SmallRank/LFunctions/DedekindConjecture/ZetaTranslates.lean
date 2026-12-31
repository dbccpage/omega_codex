import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
open Filter Topology
noncomputable section
namespace DedekindConjecture.ZetaTranslates

def zetaMulSubOne (s : ℂ) : ℂ := if s = 1 then 1 else (s - 1) * riemannZeta s

theorem zetaMulSubOne_of_ne {s : ℂ} (h : s ≠ 1) : zetaMulSubOne s = (s - 1) * riemannZeta s := if_neg h

theorem differentiableAt_zetaMulSubOne {s : ℂ} (h : s ≠ 1) : DifferentiableAt ℂ zetaMulSubOne s := by
  have h1 : DifferentiableAt ℂ (fun z => (z - 1) * riemannZeta z) s :=
    (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta h)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds h] with z hz
  exact zetaMulSubOne_of_ne hz

theorem differentiable_zetaMulSubOne : Differentiable ℂ zetaMulSubOne := by
  intro s
  by_cases h : s = 1
  · subst h
    have hd : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ zetaMulSubOne z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact differentiableAt_zetaMulSubOne hz
    have hc : ContinuousAt zetaMulSubOne 1 := by
      rw [continuousAt_iff_punctured_nhds]
      have : zetaMulSubOne 1 = 1 := if_pos rfl
      rw [this]
      refine riemannZeta_residue_one.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (zetaMulSubOne_of_ne hz).symm
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc).differentiableAt
  · exact differentiableAt_zetaMulSubOne h

variable {Y X : Type}

def W (F : Y → ℂ → ℂ) (G Q : ℂ → ℂ) : Prop := ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v => F v s) a ∧ G s = Q s * a

def Off (Q : ℂ → ℂ) : Prop := ∀ s : ℂ, s.re ≠ 1 → Q s ≠ 0

theorem W.mul {F F' : Y → ℂ → ℂ} {G G' Q Q' : ℂ → ℂ} (h : W F G Q) (h' : W F' G' Q') :
    W (fun v s => F v s * F' v s) (fun s => G s * G' s) (fun s => Q s * Q' s) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  refine ⟨max x y, fun s hs => ?_⟩
  obtain ⟨a, ha, ea⟩ := hx s (lt_of_le_of_lt (le_max_left _ _) hs)
  obtain ⟨b, hb, eb⟩ := hy s (lt_of_le_of_lt (le_max_right _ _) hs)
  exact ⟨a * b, ha.mul hb, by show G s * G' s = Q s * Q' s * (a * b); rw [ea, eb]; ring⟩

theorem W.congr {F : Y → ℂ → ℂ} {G G' Q Q' : ℂ → ℂ} (h : W F G Q) (e : ∀ s, G s = G' s) (e' : ∀ s, Q s = Q' s) :
    W F G' Q' := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, fun s hs => by simpa only [e, e'] using hx s hs⟩

def Mem (F : Y → ℂ → ℂ) : Prop :=
  (∃ g q, Differentiable ℂ g ∧ Differentiable ℂ q ∧ Off q ∧ q 1 ≠ 0 ∧ W F g q) ∨ W F riemannZeta 1

theorem W.zeta {F : Y → ℂ → ℂ} (h : W F riemannZeta 1) : W F zetaMulSubOne fun s => s - 1 := by
  obtain ⟨x, hx⟩ := h
  refine ⟨max x 1, fun s hs => ?_⟩
  obtain ⟨a, ha, ea⟩ := hx s (lt_of_le_of_lt (le_max_left _ _) hs)
  have h1 : s ≠ 1 := fun e => by
    have := lt_of_le_of_lt (le_max_right x 1) hs
    simp [e] at this
  refine ⟨a, ha, ?_⟩
  rw [zetaMulSubOne_of_ne h1, ea]; simp

theorem off_sub : Off fun s => s - 1 := fun s hs e => hs (by
  have := congrArg Complex.re e
  simp at this
  linarith)

theorem Off.mul {Q Q' : ℂ → ℂ} (h : Off Q) (h' : Off Q') : Off fun s => Q s * Q' s :=
  fun s hs => mul_ne_zero (h s hs) (h' s hs)

theorem exists_entire_prod_zeta_mul (S : Multiset X) (F : X → Y → ℂ → ℂ) (h : ∀ p ∈ S, Mem (F p)) :
    (∃ G Q, Differentiable ℂ G ∧ Differentiable ℂ Q ∧ Off Q ∧ Q 1 ≠ 0 ∧ W (fun v s => (S.map fun p => F p v s).prod) G Q) ∨
    ∃ E Q, Differentiable ℂ E ∧ Differentiable ℂ Q ∧ Off Q ∧
      W (fun v s => (S.map fun p => F p v s).prod) (fun s => riemannZeta s * E s) Q := by
  induction S using Multiset.induction_on with
  | empty =>
    refine .inl ⟨1, 1, differentiable_const _, differentiable_const _, fun _ _ => one_ne_zero, one_ne_zero, 0, fun s _ => ?_⟩
    exact ⟨1, by simp, by simp⟩
  | cons p S ih =>
    have ih := ih fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have hp := h p (Multiset.mem_cons_self p S)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rcases hp with ⟨g, q, dg, dq, oq, q1, w⟩ | w
    · rcases ih with ⟨G, Q, dG, dQ, oQ, Q1, w'⟩ | ⟨E, Q, dE, dQ, oQ, w'⟩
      · exact .inl ⟨_, _, dg.mul dG, dq.mul dQ, oq.mul oQ, mul_ne_zero q1 Q1, w.mul w'⟩
      · exact .inr ⟨fun s => g s * E s, _, dg.mul dE, dq.mul dQ, oq.mul oQ, (w.mul w').congr (fun s => by ring) fun _ => rfl⟩
    · rcases ih with ⟨G, Q, dG, dQ, oQ, Q1, w'⟩ | ⟨E, Q, dE, dQ, oQ, w'⟩
      · exact .inr ⟨G, Q, dG, dQ, oQ, (w.mul w').congr (fun _ => rfl) fun s => by simp⟩
      · exact .inr ⟨fun s => zetaMulSubOne s * E s, _, differentiable_zetaMulSubOne.mul dE, (differentiable_id.sub_const 1).mul dQ, off_sub.mul oQ,
          (w.zeta.mul w').congr (fun s => by ring) fun _ => rfl⟩

theorem core (S : Multiset X) (F : X → Y → ℂ → ℂ) (h : ∀ p ∈ S, Mem (F p)) {f : ℂ → ℂ} (df : Differentiable ℂ f)
    (f1 : f 1 ≠ 0) (hf : W (fun v s => (S.map fun p => F p v s).prod) f fun s => s - 1) :
    ∃ E Q, Differentiable ℂ E ∧ Differentiable ℂ Q ∧ Off Q ∧
      W (fun v s => (S.map fun p => F p v s).prod) (fun s => riemannZeta s * E s) Q := by
  rcases exists_entire_prod_zeta_mul S F h with ⟨G, Q, dG, dQ, oQ, Q1, x, hx⟩ | r
  · exfalso
    obtain ⟨y, hy⟩ := hf
    have e : (fun s => f s * Q s) = fun s => (s - 1) * G s := RankinSelbergTheory.C4.ext_lR (df.mul dQ)
      ((differentiable_id.sub_const 1).mul dG) (LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.2 ⟨max x y, fun s hs => by
        obtain ⟨a, ha, ea⟩ := hx s (lt_of_le_of_lt (le_max_left _ _) hs)
        obtain ⟨b, hb, eb⟩ := hy s (lt_of_le_of_lt (le_max_right _ _) hs)
        rw [ea, eb, ha.unique hb]; ring⟩)
    have := congrFun e 1
    simp only [sub_self, zero_mul] at this
    exact mul_ne_zero f1 Q1 this
  · exact r

theorem mem_ent {F : Y → ℂ → ℂ} {f : ℂ → ℂ} (df : Differentiable ℂ f) (x₀ : ℝ)
    (h : ∀ s : ℂ, x₀ < s.re → HasProd (fun v => F v s) (f s)) : Mem F :=
  .inl ⟨f, 1, df, differentiable_const _, fun _ _ => one_ne_zero, one_ne_zero, x₀, fun s hs => ⟨f s, h s hs, by simp⟩⟩

theorem mem_abs {F : Y → ℂ → ℂ} (t : ℝ)
    (h : ∀ s : ℂ, 1 < s.re → HasProd (fun v => F v s) (riemannZeta (s + t * Complex.I))) : Mem F := by
  by_cases t0 : t = 0
  · refine .inr ⟨1, fun s hs => ⟨_, h s hs, ?_⟩⟩
    simp [t0]
  · have dq : Differentiable ℂ fun s : ℂ => s + t * Complex.I - 1 := (differentiable_id.add_const _).sub_const 1
    refine .inl ⟨fun s => zetaMulSubOne (s + t * Complex.I), fun s => s + t * Complex.I - 1,
      differentiable_zetaMulSubOne.comp (differentiable_id.add_const _), dq, fun s hs e => hs ?_, ?_, 1, fun s hs => ⟨_, h s hs, ?_⟩⟩
    · have := congrArg Complex.re e
      simp at this
      linarith
    · intro e
      have := congrArg Complex.im e
      simp at this
      exact t0 this
    · refine zetaMulSubOne_of_ne fun e => ?_
      have := congrArg Complex.re e
      simp at this
      linarith
end DedekindConjecture.ZetaTranslates
