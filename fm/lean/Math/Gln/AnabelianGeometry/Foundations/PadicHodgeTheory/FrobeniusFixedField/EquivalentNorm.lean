import Mathlib
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
namespace LtL_P4_N

def Syn (R : Type) [CommRing R] (ν : RingNorm R) : Type := R

instance instCommRing₂ (R : Type) [CommRing R] (ν : RingNorm R) : CommRing (Syn R ν) := inferInstanceAs (CommRing R)

def nu' {R : Type} [CommRing R] (ν : RingNorm R) : RingNorm (Syn R ν) := ν

instance instN (R : Type) [CommRing R] (ν : RingNorm R) : NormedCommRing (Syn R ν) :=
  { (nu' ν).toNormedRing with mul_comm := mul_comm }

def toS {R : Type} [CommRing R] (ν : RingNorm R) : R ≃+* Syn R ν := RingEquiv.refl R

theorem norm_toS {R : Type} [CommRing R] (ν : RingNorm R) (x : R) : ‖toS ν x‖ = ν x := rfl

variable {R : Type} [NormedCommRing R]

theorem cont (ν : RingNorm R) (c : ℝ) (hc : 0 < c) (h1 : ∀ y, c * ‖y‖ ≤ ν y) (h2 : ∀ y, ν y ≤ ‖y‖) :
    Continuous (toS ν) ∧ Continuous (toS ν).symm := by
  constructor
  · refine continuous_iff_continuousAt.2 fun x => ?_
    rw [ContinuousAt, Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have : ‖toS ν y - toS ν x‖ = ν (y - x) := rfl
    rw [this]; exact lt_of_le_of_lt (h2 _) hy
  · refine continuous_iff_continuousAt.2 fun x => ?_
    rw [ContinuousAt, Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨c * ε, by positivity, fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have : ‖y - x‖ = ν ((toS ν).symm y - (toS ν).symm x) := rfl
    rw [this] at hy
    have h := h1 ((toS ν).symm y - (toS ν).symm x)
    have : c * ‖(toS ν).symm y - (toS ν).symm x‖ < c * ε := lt_of_le_of_lt h hy
    exact lt_of_mul_lt_mul_left this hc.le

theorem le_of_pow (a b K : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 < K) (h : ∀ n : ℕ, 0 < n → a ^ n ≤ K * b ^ n) :
    a ≤ b := by
  by_contra hc
  push Not at hc
  rcases eq_or_lt_of_le hb with hb0 | hbp
  · subst hb0
    have := h 1 one_pos
    simp at this
    linarith
  · have hr : 1 < a / b := (one_lt_div hbp).mpr hc
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K hr
    have hn' : K * b ^ (n + 1) < a ^ (n + 1) := by
      have e : (a / b) ^ (n + 1) = a ^ (n + 1) / b ^ (n + 1) := div_pow a b (n + 1)
      have h1 : K < (a / b) ^ (n + 1) := lt_of_lt_of_le hn (pow_le_pow_right₀ hr.le (Nat.le_succ n))
      rw [e, lt_div_iff₀ (pow_pos hbp _)] at h1
      exact h1
    have := h (n + 1) (Nat.succ_pos n)
    linarith

def mkN (ν : RingSeminorm R) (c : ℝ) (hc : 0 < c) (h1 : ∀ y, c * ‖y‖ ≤ ν y) : RingNorm R :=
  { ν with
    eq_zero_of_map_eq_zero' := fun x hx => by
      have := h1 x
      have h0 : c * ‖x‖ ≤ 0 := this.trans (le_of_eq hx)
      have : ‖x‖ ≤ 0 := by nlinarith [norm_nonneg x]
      exact norm_le_zero_iff.mp this }

theorem mkN_apply (ν : RingSeminorm R) (c : ℝ) (hc : 0 < c) (h1 : ∀ y, c * ‖y‖ ≤ ν y) (x : R) :
    mkN ν c hc h1 x = ν x := rfl

theorem contr (ν : RingSeminorm R) (c : ℝ) (hc : 0 < c) (h1 : ∀ y, c * ‖y‖ ≤ ν y) (h2 : ∀ y, ν y ≤ ‖y‖)
    (hp : ∀ y (n : ℕ), 0 < n → ν (y ^ n) = ν y ^ n) (F : R → R) (hF : ∀ y (n : ℕ), F (y ^ n) = F y ^ n)
    (C : ℝ) (hC : 0 < C) (hFb : ∀ y, ‖F y‖ ≤ C * ‖y‖) (y : R) : ν (F y) ≤ ν y := by
  refine le_of_pow _ _ (C / c) (apply_nonneg _ _) (apply_nonneg _ _) (by positivity) fun n hn => ?_
  rw [← hp _ n hn, ← hp _ n hn, ← hF]
  calc ν (F (y ^ n)) ≤ ‖F (y ^ n)‖ := h2 _
    _ ≤ C * ‖y ^ n‖ := hFb _
    _ ≤ C * (ν (y ^ n) / c) := by
        gcongr
        rw [le_div_iff₀ hc, mul_comm]; exact h1 _
    _ = C / c * ν (y ^ n) := by ring

theorem contr_th {l : ℕ} [Fact l.Prime] (ν : RingSeminorm R) (c : ℝ) (hc : 0 < c) (h1 : ∀ y, c * ‖y‖ ≤ ν y)
    (hp : ∀ y (n : ℕ), 0 < n → ν (y ^ n) = ν y ^ n) (θ : R →+* ℂ_[l]) (hθ : ∀ y, ‖θ y‖ ≤ ‖y‖) (y : R) :
    ‖θ y‖ ≤ ν y := by
  refine le_of_pow _ _ (1 / c) (norm_nonneg _) (apply_nonneg _ _) (by positivity) fun n hn => ?_
  rw [← hp _ n hn, ← norm_pow, ← map_pow]
  calc ‖θ (y ^ n)‖ ≤ ‖y ^ n‖ := hθ _
    _ ≤ ν (y ^ n) / c := by rw [le_div_iff₀ hc, mul_comm]; exact h1 _
    _ = 1 / c * ν (y ^ n) := by ring

theorem uniformContinuous_symm_of_le_norm (ν : RingNorm R) (c : ℝ) (hc : 0 < c) (h1 : ∀ y, c * ‖y‖ ≤ ν y) :
    UniformContinuous (toS ν).symm := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨c * ε, by positivity, fun {x y} hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have e : ‖x - y‖ = ν ((toS ν).symm x - (toS ν).symm y) := rfl
  rw [e] at hy
  have h := h1 ((toS ν).symm x - (toS ν).symm y)
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h hy) hc.le

theorem ul (ν : RingNorm R) (c : ℝ) (hc : 0 < c) (h1 : ∀ y, c * ‖y‖ ≤ ν y) (h2 : ∀ y, ν y ≤ ‖y‖)
    (hna : ∀ x y, ν (x + y) ≤ max (ν x) (ν y)) [CompleteSpace R] (h1n : ν 1 ≤ 1) :
    IsUltrametricDist (Syn R ν) ∧ CompleteSpace (Syn R ν) ∧ ‖(1 : Syn R ν)‖ ≤ 1 := by
  refine ⟨IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => hna x y, ?_, h1n⟩
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hv : CauchySeq ((toS ν).symm ∘ u) := (uniformContinuous_symm_of_le_norm ν c hc h1).comp_cauchySeq hu
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨toS ν L, ?_⟩
  have := ((cont ν c hc h1 h2).1.tendsto L).comp hL
  have e : (⇑(toS ν) ∘ ⇑(toS ν).symm ∘ u) = u := by funext n; simp
  rwa [e] at this

theorem closed (ν : RingNorm R) (c : ℝ) (hc : 0 < c) (h1 : ∀ y, c * ‖y‖ ≤ ν y) (h2 : ∀ y, ν y ≤ ‖y‖)
    (S : Set R) (hS : IsClosed S) : IsClosed ((toS ν).symm ⁻¹' S) :=
  hS.preimage (cont ν c hc h1 h2).2
end LtL_P4_N
end PadicSections.G.LocalCurveModels
