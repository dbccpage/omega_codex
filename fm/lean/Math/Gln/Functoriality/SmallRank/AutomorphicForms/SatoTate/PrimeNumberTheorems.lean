import Gln.Functoriality.SmallRank.LFunctions.SatoTate.FusionRules
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.Analysis
section
open NumberField Filter Topology Set Complex
open scoped Classical
noncomputable section
namespace CyclicBaseChange
def Nrm {ι : Type} (N : ι → ℕ) (T : ℕ → Finset ι) : Prop := (∀ v, IsPrimePow (N v)) ∧ (∀ X v, v ∈ T X ↔ N v ≤ X) ∧
  ∃ d : ℕ, ∀ n X, ((T X).filter fun v => N v = n).card ≤ d
def Nice {ι : Type} (N : ι → ℕ) (c : ι → Multiset ℂ) (m : ℕ) : Prop := ∀ᶠ S : Finset ι in atTop, ∃ f : ℂ → ℂ,
  (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ f s ∧ f s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
    HasProd (fun v : {v // v ∉ S} => ((c v).map fun a => 1 - a * (N v.1 : ℂ) ^ (-s)).prod⁻¹) (f s / (s - 1) ^ m)
def BdC {ι : Type} (c : ι → Multiset ℂ) : Prop := ∃ n : ℕ, ∀ᶠ v in cofinite, (c v).card ≤ n ∧ ∀ a ∈ c v, ‖a‖ ≤ 1
def Mean {ι : Type} (T : ℕ → Finset ι) (u : ι → ℂ) (c : ℂ) : Prop :=
  Tendsto (fun X => (∑ v ∈ T X, u v) / (T X).card) atTop (𝓝 c)
def Cheb : Prop := ∀ (ι : Type) (N : ι → ℕ) T, Nrm N T → ∃ C : ℝ, ∀ X : ℕ, ∑ v ∈ T X, Real.log (N v) ≤ C * X
def EulerProductLogDerivExtension : Prop := Cheb → ∀ (ι : Type) (N : ι → ℕ) T (c : ι → Multiset ℂ) (m : ℕ), Nrm N T → BdC c → Nice N c m →
  ∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧ ∀ s : ℂ, 1 < s.re → G s =
    LSeries (fun n => ∑ v ∈ (T n).filter fun v => N v = n, (c v).sum * Real.log n) s - m / (s - 1)
def LogWeightedPrimeNumberTheorem : Prop := ∀ (ι : Type) (N : ι → ℕ) T (c : ι → Multiset ℂ) (m : ℕ), Nrm N T → Nice N (fun _ => {1}) 1 → BdC c →
  Nice N c m → Tendsto (fun X : ℕ => (∑ v ∈ T X, (c v).sum * Real.log (N v)) / X) atTop (𝓝 m)
def LogWeightRemoval : Prop := ∀ (ι : Type) (N : ι → ℕ) T, Nrm N T →
  Tendsto (fun X : ℕ => (∑ v ∈ T X, Real.log (N v)) / X) atTop (𝓝 1) →
  Tendsto (fun X : ℕ => ((T X).card : ℝ) * Real.log X / X) atTop (𝓝 1) ∧ ∀ (u : ι → ℂ) (K : ℝ) (c : ℂ),
    (∀ᶠ v in cofinite, ‖u v‖ ≤ K) → Tendsto (fun X : ℕ => (∑ v ∈ T X, u v * Real.log (N v)) / X) atTop (𝓝 c) → Mean T u c
def WeylCriterionDensity : Prop := ∀ (ι : Type) (T : ℕ → Finset ι) (P : ι → Prop) (d : ℝ) (x : ι → ℝ),
  Tendsto (fun X => (T X).card) atTop atTop → (∀ᶠ v in cofinite, P v → x v ∈ Icc (-2 : ℝ) 2) →
  (∀ k : ℕ, Mean T (fun v => if P v then ((Polynomial.Chebyshev.S ℝ k).eval (x v) : ℝ) else 0) (if k = 0 then d else 0)) →
  ∀ α β : ℝ, -2 ≤ α → α ≤ β → β ≤ 2 → Tendsto (fun X => (((T X).filter fun v => P v ∧ x v ∈ Icc α β).card : ℝ) / (T X).card)
    atTop (𝓝 (d * ∫ t in α..β, 1 / (2 * Real.pi) * √(4 - t ^ 2)))
def WeylCriterionEven : Prop := WeylCriterionDensity → ∀ (ι : Type) (T : ℕ → Finset ι) (x : ι → ℝ),
  Tendsto (fun X => (T X).card) atTop atTop → (∀ᶠ v in cofinite, x v ∈ Icc (0 : ℝ) 2) →
  (∀ k : ℕ, 1 ≤ k → Mean T (fun v => ((Polynomial.Chebyshev.S ℝ (2 * k : ℕ)).eval (x v) : ℝ)) 0) →
  ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 2 → Tendsto (fun X => (((T X).filter fun v => x v ∈ Icc α β).card : ℝ) / (T X).card)
    atTop (𝓝 (∫ t in α..β, 1 / Real.pi * √(4 - t ^ 2)))
section
variable (F : Type) [Field F] [NumberField F]
def PlaceNorm₃ (v : RamanujanSelberg.Pl F) : ℕ := Ideal.absNorm v.asIdeal
def PlacesOfNormLe (X : ℕ) : Finset (RamanujanSelberg.Pl F) := if h : {v | PlaceNorm₃ F v ≤ X}.Finite then h.toFinset else ∅
end
def PlN : Prop := ∀ (F : Type) [Field F] [NumberField F], Nrm (PlaceNorm₃ F) (PlacesOfNormLe F)
def DedekindZetaSimplePoleNonvanishing : Prop := ∀ (F : Type) [Field F] [NumberField F], Nice (PlaceNorm₃ F) (fun _ => {1}) 1
def TraceMeanPrimeNumberTheorem : Prop := ∀ (F : Type) [Field F] [NumberField F],
  Tendsto (fun X : ℕ => ((PlacesOfNormLe F X).card : ℝ) * Real.log X / X) atTop (𝓝 1) ∧ Tendsto (fun X => (PlacesOfNormLe F X).card) atTop atTop ∧
  ∀ (c : RamanujanSelberg.Pl F → Multiset ℂ) (m : ℕ), BdC c → Nice (PlaceNorm₃ F) c m → Mean (PlacesOfNormLe F) (fun v => (c v).sum) m
def FusionGraphTrichotomy : Prop := ∀ (C : Type) (ten : C → Multiset C) (rk : C → ℕ) (o π : C), (∀ A, 0 < rk A) →
  (∀ A B, (ten A).count B = (ten B).count A) → (∀ A, ((ten A).map rk).sum = 2 * rk A) → rk o = 1 → ten o = {π} →
  (∃ σ : ℕ → C, σ 0 = o ∧ σ 1 = π ∧ (∀ k, ten (σ (k + 1)) = {σ (k + 2), σ k}) ∧ ∀ k, rk (σ k) = k + 1) ∨
  (∃ B, B ≠ o ∧ ten B = {π} ∧ rk B = 1) ∨ ∃ T : Finset C, o ∈ T ∧ ∀ A ∈ T, ∀ B ∈ ten A, B ∈ T
end CyclicBaseChange
end
end
section
open Filter Topology Set Complex
noncomputable section
namespace CyclicBaseChange.LogDerivativeChebyshev

def x (p : ℕ) (a s : ℂ) : ℂ := a * (p : ℂ) ^ (-s)

lemma x_norm {p : ℕ} (hp : 2 ≤ p) {a : ℂ} (ha : ‖a‖ ≤ 1) (s : ℂ) : ‖x p a s‖ ≤ (p : ℝ) ^ (-s.re) := by
  have h := Complex.norm_natCast_cpow_of_pos (show 0 < p by omega) (-s)
  rw [x, norm_mul, h, neg_re]
  exact mul_le_of_le_one_left (by positivity) ha

lemma pow_half {p : ℕ} (hp : 2 ≤ p) {σ : ℝ} (hs : 1 ≤ σ) : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  calc (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2

lemma x_half {p : ℕ} (hp : 2 ≤ p) {a : ℂ} (ha : ‖a‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) : ‖x p a s‖ ≤ 1 / 2 :=
  (x_norm hp ha s).trans (pow_half hp hs)

lemma sub_norm {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : 1 / 2 ≤ ‖1 - z‖ := by
  have := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one] at this
  linarith

lemma sub_ne {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : 1 - z ≠ 0 := by
  intro h0
  have := sub_norm h
  rw [h0, norm_zero] at this
  linarith

lemma sub_slit {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : 1 - z ∈ slitPlane := by
  left
  have := (Complex.abs_re_le_norm z).trans h
  rw [sub_re, one_re]
  linarith [(abs_le.mp this).2]

lemma norm_multiset_sum_map_le_card_mul {α : Type} (m : Multiset α) (f : α → ℂ) (B : ℝ) (h : ∀ a ∈ m, ‖f a‖ ≤ B) :
    ‖(m.map f).sum‖ ≤ m.card * B := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := h a (Multiset.mem_cons_self a m)
    have h2 := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    push_cast
    linarith [norm_add_le (f a) (m.map f).sum]

def lg (p : ℕ) (m : Multiset ℂ) (s : ℂ) : ℂ := (m.map fun a => -Complex.log (1 - x p a s)).sum
def dl (p : ℕ) (m : Multiset ℂ) (s : ℂ) : ℂ := (m.map fun a => x p a s / (1 - x p a s)).sum * (Real.log p : ℂ)
def hh (p : ℕ) (m : Multiset ℂ) (s : ℂ) : ℂ :=
  (m.map fun a => x p a s ^ 2 / (1 - x p a s)).sum * (Real.log p : ℂ)

lemma exp_logEulerFactor₃ {p : ℕ} (hp : 2 ≤ p) {m : Multiset ℂ} (hm : ∀ a ∈ m, ‖a‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    cexp (lg p m s) = (m.map fun a => 1 - a * (p : ℂ) ^ (-s)).prod⁻¹ := by
  induction m using Multiset.induction_on with
  | empty => simp [lg]
  | cons a m ih =>
    have h1 := x_half hp (hm a (Multiset.mem_cons_self a m)) hs
    have h2 := ih fun b hb => hm b (Multiset.mem_cons_of_mem hb)
    rw [lg] at h2 ⊢
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Complex.exp_add, h2, mul_inv,
      Complex.exp_neg]
    rw [Complex.exp_log (sub_ne h1), x]

lemma norm_logEulerFactor_le₂ {p : ℕ} (hp : 2 ≤ p) {m : Multiset ℂ} (hm : ∀ a ∈ m, ‖a‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖lg p m s‖ ≤ m.card * (3 / 2 * (p : ℝ) ^ (-s.re)) := by
  refine norm_multiset_sum_map_le_card_mul _ _ _ fun a ha => ?_
  have h1 := x_half hp (hm a ha) hs
  have h2 : ‖Complex.log (1 - x p a s)‖ ≤ 3 / 2 * ‖x p a s‖ := by
    simpa [sub_eq_add_neg] using Complex.norm_log_one_add_half_le_self (z := -x p a s) (by rwa [norm_neg])
  show ‖-Complex.log (1 - x p a s)‖ ≤ _
  rw [norm_neg]
  exact h2.trans (by linarith [x_norm hp (hm a ha) s])

lemma hasDeriv_x {p : ℕ} (hp : 2 ≤ p) (a s : ℂ) :
    HasDerivAt (x p a) (-(x p a s * (Real.log p : ℂ))) s := by
  have h0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have h1 : HasDerivAt (fun w => a * (p : ℂ) ^ (-w)) (a * ((p : ℂ) ^ (-s) * Complex.log p * (-1))) s :=
    ((hasDerivAt_neg s).const_cpow (Or.inl h0)).const_mul a
  have e : -(x p a s * (Real.log p : ℂ)) = a * ((p : ℂ) ^ (-s) * Complex.log p * (-1)) := by
    rw [Complex.natCast_log, x]; ring
  rw [e]
  exact h1

lemma cont_x {p : ℕ} (hp : 2 ≤ p) (a : ℂ) : Continuous (x p a) :=
  continuous_iff_continuousAt.2 fun s => (hasDeriv_x hp a s).continuousAt

lemma hasDeriv_one {p : ℕ} (hp : 2 ≤ p) {a s : ℂ} (ha : ‖a‖ ≤ 1) (hs : 1 ≤ s.re) :
    HasDerivAt (fun w => -Complex.log (1 - x p a w)) (-(x p a s / (1 - x p a s) * (Real.log p : ℂ))) s := by
  have h1 := x_half hp ha hs
  have h2 := (((hasDeriv_x hp a s).const_sub 1).clog (sub_slit h1)).neg
  have e : -(x p a s / (1 - x p a s) * (Real.log p : ℂ)) =
      -(-(-(x p a s * (Real.log p : ℂ))) / (1 - x p a s)) := by ring
  rw [e]
  exact h2

lemma hasDerivAt_logEulerFactor₂ {p : ℕ} (hp : 2 ≤ p) {m : Multiset ℂ} (hm : ∀ a ∈ m, ‖a‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    HasDerivAt (lg p m) (-dl p m s) s := by
  induction m using Multiset.induction_on with
  | empty =>
    have e1 : lg p 0 = fun _ => 0 := by funext w; simp [lg]
    have e2 : dl p 0 s = 0 := by simp [dl]
    rw [e1, e2, neg_zero]
    exact hasDerivAt_const s 0
  | cons a m ih =>
    have h1 := hasDeriv_one hp (hm a (Multiset.mem_cons_self a m)) hs
    have h2 := h1.add (ih fun b hb => hm b (Multiset.mem_cons_of_mem hb))
    have e1 : lg p (a ::ₘ m) = (fun w => -Complex.log (1 - x p a w)) + lg p m := by
      funext w; simp [lg]
    have e2 : -dl p (a ::ₘ m) s = -(x p a s / (1 - x p a s) * (Real.log p : ℂ)) + -dl p m s := by
      simp only [dl, Multiset.map_cons, Multiset.sum_cons]; ring
    rw [e1, e2]
    exact h2

lemma logDerivFactor_sub_higherTerms {p : ℕ} (hp : 2 ≤ p) {m : Multiset ℂ} (hm : ∀ a ∈ m, ‖a‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    dl p m s - hh p m s = m.sum * (Real.log p : ℂ) * (p : ℂ) ^ (-s) := by
  induction m using Multiset.induction_on with
  | empty => simp [dl, hh]
  | cons a m ih =>
    have h1 := sub_ne (x_half hp (hm a (Multiset.mem_cons_self a m)) hs)
    have ih' := ih fun b hb => hm b (Multiset.mem_cons_of_mem hb)
    have single : x p a s / (1 - x p a s) - x p a s ^ 2 / (1 - x p a s) = x p a s := by
      field_simp
    have hxd : x p a s = a * (p : ℂ) ^ (-s) := rfl
    simp only [dl, hh, Multiset.map_cons, Multiset.sum_cons] at ih' ⊢
    linear_combination ih' + (Real.log p : ℂ) * single + (Real.log p : ℂ) * hxd

lemma hh_cont {p : ℕ} (hp : 2 ≤ p) {m : Multiset ℂ} (hm : ∀ a ∈ m, ‖a‖ ≤ 1) :
    ContinuousOn (hh p m) {s | 1 ≤ s.re} := by
  induction m using Multiset.induction_on with
  | empty =>
    have e : hh p 0 = fun _ => 0 := by funext w; simp [hh]
    rw [e]
    exact continuousOn_const
  | cons a m ih =>
    have ha := hm a (Multiset.mem_cons_self a m)
    have hd : ContinuousOn (fun w => 1 - x p a w) {s | 1 ≤ s.re} :=
      (continuous_const.sub (cont_x hp a)).continuousOn
    have h1 : ContinuousOn (fun w => x p a w ^ 2 / (1 - x p a w) * (Real.log p : ℂ)) {s | 1 ≤ s.re} :=
      (((cont_x hp a).pow 2).continuousOn.div hd
        fun w hw => sub_ne (x_half hp ha hw)).mul continuousOn_const
    have h2 := h1.add (ih fun b hb => hm b (Multiset.mem_cons_of_mem hb))
    refine h2.congr fun w _ => ?_
    simp only [Pi.add_apply, hh, Multiset.map_cons, Multiset.sum_cons]; ring

lemma norm_higherTerms_le₂ {p : ℕ} (hp : 2 ≤ p) {m : Multiset ℂ} (hm : ∀ a ∈ m, ‖a‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖hh p m s‖ ≤ m.card * (4 * (p : ℝ) ^ (-(3 / 2) : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hl0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hl : Real.log p ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div hp0.le (by norm_num : (0 : ℝ) < 1 / 2)
    linarith
  have hq : (p : ℝ) ^ (-2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add hp0]; norm_num
  have h1 : ‖(m.map fun a => x p a s ^ 2 / (1 - x p a s)).sum‖ ≤ m.card * (2 * (p : ℝ) ^ (-2 : ℝ)) := by
    refine norm_multiset_sum_map_le_card_mul _ _ _ fun a ha => ?_
    have h2 := x_half hp (hm a ha) hs
    have h3 := sub_norm h2
    have h4 : ‖x p a s‖ ≤ (p : ℝ) ^ (-1 : ℝ) :=
      (x_norm hp (hm a ha) s).trans (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))
    have h5 : ‖x p a s‖ ^ 2 ≤ (p : ℝ) ^ (-2 : ℝ) := by
      calc ‖x p a s‖ ^ 2 ≤ ((p : ℝ) ^ (-1 : ℝ)) ^ 2 := by gcongr
        _ = (p : ℝ) ^ (-2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
    rw [norm_div, norm_pow, div_le_iff₀ (by linarith)]
    nlinarith [Real.rpow_nonneg hp0.le (-2 : ℝ)]
  rw [hh, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0]
  calc _ ≤ (m.card * (2 * (p : ℝ) ^ (-2 : ℝ))) * (2 * (p : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by rw [← hq]; ring

end CyclicBaseChange.LogDerivativeChebyshev
end
end
section
open Filter Topology Set Complex
noncomputable section
namespace CyclicBaseChange.LogDerivativeChebyshev

variable {J : Type}

def H (P : J → ℕ) (c : J → Multiset ℂ) (s : ℂ) : ℂ := ∑' j, hh (P j) (c j) s

def hu (P : J → ℕ) (n : ℕ) (j : J) : ℝ := n * (4 * ((P j : ℕ) : ℝ) ^ (-(3 / 2) : ℝ))

lemma summable_higherTerms_majorant {P : J → ℕ} (hS : ∀ σ : ℝ, 1 < σ → Summable fun j => ((P j : ℕ) : ℝ) ^ (-σ)) (n : ℕ) :
    Summable (hu P n) :=
  ((hS (3 / 2) (by norm_num)).mul_left 4).mul_left _

lemma norm_higherTerms_le_majorant {P : J → ℕ} {c : J → Multiset ℂ} {n : ℕ} (hP : ∀ j, 2 ≤ P j)
    (hc : ∀ j, (c j).card ≤ n ∧ ∀ a ∈ c j, ‖a‖ ≤ 1)
    (j : J) {s : ℂ} (hs : 1 ≤ s.re) : ‖hh (P j) (c j) s‖ ≤ hu P n j := by
  refine (norm_higherTerms_le₂ (hP j) (hc j).2 hs).trans ?_
  rw [hu]
  have := (hc j).1
  gcongr

lemma H_cont {P : J → ℕ} {c : J → Multiset ℂ} {n : ℕ} (hP : ∀ j, 2 ≤ P j)
    (hc : ∀ j, (c j).card ≤ n ∧ ∀ a ∈ c j, ‖a‖ ≤ 1)
    (hS : ∀ σ : ℝ, 1 < σ → Summable fun j => ((P j : ℕ) : ℝ) ^ (-σ)) :
    ContinuousOn (H P c) {s | 1 ≤ s.re} :=
  continuousOn_tsum (fun j => hh_cont (hP j) (hc j).2) (summable_higherTerms_majorant hS n)
    fun j _ hs => norm_higherTerms_le_majorant hP hc j hs

theorem key {P : J → ℕ} {c : J → Multiset ℂ} {n : ℕ} (hP : ∀ j, 2 ≤ P j)
    (hc : ∀ j, (c j).card ≤ n ∧ ∀ a ∈ c j, ‖a‖ ≤ 1)
    (hS : ∀ σ : ℝ, 1 < σ → Summable fun j => ((P j : ℕ) : ℝ) ^ (-σ)) {L : ℂ → ℂ}
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun j => ((c j).map fun a => 1 - a * ((P j : ℕ) : ℂ) ^ (-s)).prod⁻¹) (L s))
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun j => (c j).sum * (Real.log (P j) : ℂ) * ((P j : ℕ) : ℂ) ^ (-s))
      (-deriv L s / L s - H P c s) := by
  set σ : ℝ := (1 + s.re) / 2 with hσ
  have hσ1 : 1 < σ := by rw [hσ]; linarith
  set Ω : Set ℂ := {w | σ < w.re} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hsΩ : s ∈ Ω := by
    show σ < s.re
    rw [hσ]; linarith
  have hre : ∀ w ∈ Ω, 1 ≤ w.re := fun w hw => by
    have : σ < w.re := hw
    linarith
  let u : J → ℝ := fun j => n * (3 / 2 * ((P j : ℕ) : ℝ) ^ (-σ))
  have hu' : Summable u := ((hS σ hσ1).mul_left _).mul_left _
  have hb : ∀ (j : J) (w : ℂ), w ∈ Ω → ‖lg (P j) (c j) w‖ ≤ u j := fun j w hw => by
    refine (norm_logEulerFactor_le₂ (hP j) (hc j).2 (hre w hw)).trans ?_
    have h1 := (hc j).1
    have hp1 : (1 : ℝ) ≤ (P j : ℕ) := by exact_mod_cast (show 1 ≤ P j by have := hP j; omega)
    have hw' : σ < w.re := hw
    have h2 : ((P j : ℕ) : ℝ) ^ (-w.re) ≤ ((P j : ℕ) : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    show _ ≤ (n : ℝ) * _
    gcongr
  have hd : ∀ j : J, DifferentiableOn ℂ (lg (P j) (c j)) Ω := fun j w hw =>
    (hasDerivAt_logEulerFactor₂ (hP j) (hc j).2 (hre w hw)).differentiableAt.differentiableWithinAt
  let U : ℂ → ℂ := fun w => ∑' j, lg (P j) (c j) w
  have hUd : DifferentiableOn ℂ U Ω := differentiableOn_tsum_of_summable_norm hu' hd hΩo hb
  have hS' := hasSum_deriv_of_summable_norm hu' hd hΩo hb hsΩ
  have hLU : ∀ w ∈ Ω, L w = cexp (U w) := fun w hw => by
    have h1 : Summable fun j => lg (P j) (c j) w :=
      Summable.of_norm_bounded hu' fun j => hb j w hw
    refine (hprod w (by linarith [hre w hw, (show σ < w.re from hw)])).unique ?_
    have h2 := h1.hasSum.cexp
    convert h2 using 2 with j
    exact (exp_logEulerFactor₃ (hP j) (hc j).2 (hre w hw)).symm
  have hUs : HasDerivAt U (deriv U s) s :=
    ((hUd s hsΩ).differentiableAt (hΩo.mem_nhds hsΩ)).hasDerivAt
  have hL : deriv L s = cexp (U s) * deriv U s := by
    have e : L =ᶠ[𝓝 s] fun w => cexp (U w) := by
      filter_upwards [hΩo.mem_nhds hsΩ] with w hw using hLU w hw
    rw [e.deriv_eq]
    exact hUs.cexp.deriv
  have hLs : -deriv L s / L s = -deriv U s := by
    rw [hL, hLU s hsΩ]
    field_simp [Complex.exp_ne_zero]
  have hS2 : HasSum (fun j => dl (P j) (c j) s) (-deriv U s) := by
    have h := hS'.neg
    have e : (fun j => -deriv (lg (P j) (c j)) s) = fun j => dl (P j) (c j) s := by
      funext j
      rw [(hasDerivAt_logEulerFactor₂ (hP j) (hc j).2 (hre s hsΩ)).deriv, neg_neg]
    rw [e] at h
    exact h
  have hH : HasSum (fun j => hh (P j) (c j) s) (H P c s) :=
    (Summable.of_norm_bounded (summable_higherTerms_majorant hS n) fun j => norm_higherTerms_le_majorant hP hc j (hre s hsΩ)).hasSum
  have hD := hS2.sub hH
  have e : (fun j => (c j).sum * (Real.log (P j) : ℂ) * ((P j : ℕ) : ℂ) ^ (-s)) =
      fun j => dl (P j) (c j) s - hh (P j) (c j) s := by
    funext j
    exact (logDerivFactor_sub_higherTerms (hP j) (hc j).2 (hre s hsΩ)).symm
  rw [hLs, e]
  exact hD

lemma summable_comp_norm_of_card_fiber_le {ι : Type} {N : ι → ℕ} {T : ℕ → Finset ι} {d : ℕ}
    (hd : ∀ n X, ((T X).filter fun v => N v = n).card ≤ d) (hT : ∀ X v, v ∈ T X ↔ N v ≤ X)
    {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n) (hg : Summable g) : Summable fun v => g (N v) := by
  classical
  refine summable_of_sum_le (c := d * ∑' n, g n) (fun v => hg0 _) fun u => ?_
  have h1 : ∑ v ∈ u, g (N v) = ∑ n ∈ u.image N, ∑ v ∈ u with N v = n, g (N v) :=
    (Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem N hv) _).symm
  have h2 : ∀ n, ∑ v ∈ u with N v = n, g (N v) ≤ d * g n := fun n => by
    have e : ∑ v ∈ u with N v = n, g (N v) = ((u.filter fun v => N v = n).card : ℝ) * g n := by
      rw [Finset.sum_congr rfl (g := fun _ => g n), Finset.sum_const, nsmul_eq_mul]
      intro v hv
      rw [(Finset.mem_filter.1 hv).2]
    have hc : (u.filter fun v => N v = n).card ≤ d := by
      refine (Finset.card_le_card ?_).trans (hd n n)
      intro v hv
      have := (Finset.mem_filter.1 hv).2
      exact Finset.mem_filter.2 ⟨(hT n v).2 this.le, this⟩
    rw [e]
    have hc' : ((u.filter fun v => N v = n).card : ℝ) ≤ d := by exact_mod_cast hc
    exact mul_le_mul_of_nonneg_right hc' (hg0 n)
  rw [h1]
  calc _ ≤ ∑ n ∈ u.image N, d * g n := Finset.sum_le_sum fun n _ => h2 n
    _ = d * ∑ n ∈ u.image N, g n := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ fun i _ => hg0 i) (by positivity)

lemma lseries_eq {ι : Type} {N : ι → ℕ} {T : ℕ → Finset ι} (hT : ∀ X v, v ∈ T X ↔ N v ≤ X)
    (hN : ∀ v, N v ≠ 0) (w : ι → ℂ) (s A : ℂ)
    (h : HasSum (fun v => w v * (Real.log (N v) : ℂ) * ((N v : ℕ) : ℂ) ^ (-s)) A) :
    LSeries (fun n => ∑ v ∈ (T n).filter fun v => N v = n, w v * (Real.log n : ℂ)) s = A := by
  have h2 := h.tsum_fiberwise N
  rw [LSeries, ← h2.tsum_eq]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty (N ⁻¹' {0}) := ⟨fun v => hN v.1 v.2⟩
    simp
  · rw [LSeries.term_of_ne_zero hn]
    have e : N ⁻¹' {n} = ↑((T n).filter fun v => N v = n) := by
      ext v
      simp only [mem_preimage, mem_singleton_iff, Finset.coe_filter, mem_ofPred_eq, hT]
      exact ⟨fun h => ⟨h.le, h⟩, fun h => h.2⟩
    let F : ι → ℂ := fun v => w v * (Real.log (N v) : ℂ) * ((N v : ℕ) : ℂ) ^ (-s)
    have e2 := (tsum_congr_set_coe F e).trans (Finset.tsum_subtype' _ F)
    refine Eq.trans ?_ e2.symm
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [F]
    rw [(Finset.mem_filter.1 hv).2, Complex.cpow_neg, div_eq_mul_inv]

lemma ld {f : ℂ → ℂ} {s : ℂ} (hf : DifferentiableAt ℂ f s) (h0 : f s ≠ 0) (hs : s ≠ 1) (m : ℕ) :
    -deriv (fun w => f w / (w - 1) ^ m) s / (f s / (s - 1) ^ m) = -deriv f s / f s + m / (s - 1) := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  have hd : DifferentiableAt ℂ (fun w : ℂ => w - 1) s := by fun_prop
  have hd2 : DifferentiableAt ℂ (fun w : ℂ => (w - 1) ^ m) s := by fun_prop
  have h2 := CompatibilityTheory.logDeriv_div (f := f) (g := fun w => (w - 1) ^ m) s h0 (pow_ne_zero m h1) hf hd2
  have h3 := logDeriv_fun_pow hd m
  have h4 : logDeriv (fun w : ℂ => w - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply, deriv_sub_const, deriv_id'']
  rw [h3, h4] at h2
  simp only [logDeriv_apply] at h2
  rw [neg_div, h2]
  ring

end CyclicBaseChange.LogDerivativeChebyshev
end
end
section
open Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange.LogDerivativeChebyshev

lemma card_primePow_not_prime_le (X : ℕ) : ((Finset.Icc 1 X).filter fun n => IsPrimePow n ∧ ¬ n.Prime).card ≤
    (Nat.sqrt X + 1) * (Nat.log 2 X + 1) := by
  have hsub : ((Finset.Icc 1 X).filter fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆
      (Finset.range (Nat.sqrt X + 1) ×ˢ Finset.range (Nat.log 2 X + 1)).image
        fun q : ℕ × ℕ => q.1 ^ q.2 := by
    intro n hn
    obtain ⟨hn1, hpp, hnp⟩ := Finset.mem_filter.1 hn
    have hX : n ≤ X := (Finset.mem_Icc.1 hn1).2
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      subst this
      exact hnp (by simpa using hp)
    refine Finset.mem_image.2 ⟨(p, k), Finset.mem_product.2 ⟨?_, ?_⟩, rfl⟩
    · have : p ^ 2 ≤ X := (Nat.pow_le_pow_right hp.pos hk2).trans hX
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_sqrt'.2 this))
    · have : 2 ^ k ≤ X := (Nat.pow_le_pow_left hp.two_le k).trans hX
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) this))
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp

lemma small (X : ℕ) (hX : 1 ≤ X) :
    ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log X ≤ 272 * X := by
  set x : ℝ := ((X : ℕ) : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hX
  set t : ℝ := x ^ (1 / 8 : ℝ) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hx1 (by norm_num)
  have ht8 : t ^ 8 = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog : Real.log x ≤ 8 * t := by
    have := Real.log_le_rpow_div (by linarith : 0 ≤ x) (by norm_num : (0 : ℝ) < 1 / 8)
    rw [← ht] at this
    linarith
  have hs : (Nat.sqrt X : ℝ) ≤ t ^ 4 := by
    have h1 : ((Nat.sqrt X : ℝ)) ^ 2 ≤ (t ^ 4) ^ 2 := by
      have : Nat.sqrt X ^ 2 ≤ X := Nat.sqrt_le' X
      have h2 : ((Nat.sqrt X : ℝ)) ^ 2 ≤ x := by rw [hx]; exact_mod_cast this
      calc _ ≤ x := h2
        _ = _ := by rw [← ht8]; ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h1
  have hl : (Nat.log 2 X : ℝ) ≤ 2 * Real.log x := by
    have h1 : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 : ℝ)) ^ Nat.log 2 X ≤ x := by rw [hx]; exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 := Real.log_two_gt_d9
    have h5 : (0 : ℝ) ≤ Nat.log 2 X := by positivity
    nlinarith
  have ht4 : 1 ≤ t ^ 4 := one_le_pow₀ ht1
  have a1 : ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ 2 * t ^ 4 := by push_cast; linarith
  have a2 : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 17 * t := by push_cast; linarith
  calc _ ≤ (2 * t ^ 4) * (17 * t) * (8 * t) := by gcongr
    _ = 272 * (t ^ 6 * 1) := by ring
    _ ≤ 272 * (t ^ 6 * t ^ 2) := by
      have : 1 ≤ t ^ 2 := one_le_pow₀ ht1
      gcongr
    _ = 272 * x := by rw [← ht8]; ring

lemma sum_log_primePow_le (X : ℕ) : ∑ n ∈ (Finset.Icc 1 X).filter IsPrimePow, Real.log n ≤ (Real.log 4 + 272) * X := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hsplit := Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 X).filter IsPrimePow)
    (fun n => n.Prime) (fun n => Real.log n)
  have h1 : ∑ n ∈ ((Finset.Icc 1 X).filter IsPrimePow).filter (fun n => n.Prime), Real.log n ≤ Real.log 4 * X := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (x := X) (by positivity))
    rw [Chebyshev.theta, Nat.floor_natCast]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => Real.log_natCast_nonneg n
    intro n hn
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hn
    have h4 := Finset.mem_Icc.1 (Finset.mem_filter.1 h2).1
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, h4.2⟩, h3⟩
  have h2 : ∑ n ∈ ((Finset.Icc 1 X).filter IsPrimePow).filter (fun n => ¬ n.Prime), Real.log n ≤ 272 * X := by
    refine le_trans ?_ (small X hX)
    have e : ((Finset.Icc 1 X).filter IsPrimePow).filter (fun n => ¬ n.Prime) =
        (Finset.Icc 1 X).filter fun n => IsPrimePow n ∧ ¬ n.Prime := Finset.filter_filter _ _ _
    rw [e]
    have hb : ∀ n ∈ (Finset.Icc 1 X).filter (fun n => IsPrimePow n ∧ ¬ n.Prime), Real.log n ≤ Real.log X := fun n hn => by
      have h4 := Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1
      exact Real.log_le_log (by exact_mod_cast h4.1) (by exact_mod_cast h4.2)
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [nsmul_eq_mul]
    have hc : (((Finset.Icc 1 X).filter fun n => IsPrimePow n ∧ ¬ n.Prime).card : ℝ) ≤
        ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) := by exact_mod_cast card_primePow_not_prime_le X
    exact mul_le_mul_of_nonneg_right hc (Real.log_nonneg hX1)
  rw [← hsplit]
  linarith

theorem cheb_aux : Cheb := by
  intro ι N T ⟨hpp, hT, d, hd⟩
  refine ⟨d * (Real.log 4 + 272), fun X => ?_⟩
  have h1 : ∑ v ∈ T X, Real.log (N v) =
      ∑ n ∈ (Finset.Icc 1 X).filter IsPrimePow, ∑ v ∈ T X with N v = n, Real.log (N v) := by
    refine (Finset.sum_fiberwise_of_maps_to (fun v hv => ?_) _).symm
    have h2 := (hpp v).two_le
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, (hT X v).1 hv⟩, hpp v⟩
  have h2 : ∀ n, ∑ v ∈ T X with N v = n, Real.log (N v) ≤ d * Real.log n := fun n => by
    have e : ∑ v ∈ T X with N v = n, Real.log (N v) = (((T X).filter fun v => N v = n).card : ℝ) * Real.log n := by
      rw [Finset.sum_congr rfl (g := fun _ => Real.log n), Finset.sum_const, nsmul_eq_mul]
      intro v hv
      rw [(Finset.mem_filter.1 hv).2]
    have hc : (((T X).filter fun v => N v = n).card : ℝ) ≤ d := by exact_mod_cast hd n X
    rw [e]
    exact mul_le_mul_of_nonneg_right hc (Real.log_natCast_nonneg n)
  rw [h1]
  calc _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter IsPrimePow, d * Real.log n := Finset.sum_le_sum fun n _ => h2 n
    _ = d * ∑ n ∈ (Finset.Icc 1 X).filter IsPrimePow, Real.log n := (Finset.mul_sum _ _ _).symm
    _ ≤ d * ((Real.log 4 + 272) * X) := mul_le_mul_of_nonneg_left (sum_log_primePow_le X) (by positivity)
    _ = _ := by ring

end CyclicBaseChange.LogDerivativeChebyshev
end
end
section
open Filter Topology Set Complex
open scoped Classical
noncomputable section
namespace CyclicBaseChange

theorem cheb : Cheb := LogDerivativeChebyshev.cheb_aux

theorem eulerProductLogDerivExtension_holds : EulerProductLogDerivExtension := by
  intro _ ι N T c m hN hB hNice
  obtain ⟨hpp, hT, d, hd⟩ := hN
  obtain ⟨n, hB⟩ := hB
  have hE : {v | ¬((c v).card ≤ n ∧ ∀ a ∈ c v, ‖a‖ ≤ 1)}.Finite := hB
  obtain ⟨S, ⟨f, hf, hprod⟩, hS1⟩ := (hNice.and (eventually_ge_atTop hE.toFinset)).exists
  have hN2 : ∀ v, 2 ≤ N v := fun v => (hpp v).two_le
  have hP : ∀ j : {v // v ∉ S}, 2 ≤ N j.1 := fun j => hN2 j.1
  have hc : ∀ j : {v // v ∉ S}, (c j.1).card ≤ n ∧ ∀ a ∈ c j.1, ‖a‖ ≤ 1 := fun j => by
    by_contra h
    exact j.2 (hS1 (hE.mem_toFinset.2 h))
  have hSum : ∀ σ : ℝ, 1 < σ → Summable fun j : {v // v ∉ S} => ((N j.1 : ℕ) : ℝ) ^ (-σ) := fun σ hσ =>
    (LogDerivativeChebyshev.summable_comp_norm_of_card_fiber_le (g := fun k : ℕ => (k : ℝ) ^ (-σ)) hd hT (fun k => by positivity)
      (Real.summable_nat_rpow.2 (by linarith))).subtype _
  let b : ℂ → ι → ℂ := fun s v => (c v).sum * (Real.log (N v) : ℂ) * ((N v : ℕ) : ℂ) ^ (-s)
  refine ⟨fun s => ∑ v ∈ S, b s v - deriv f s / f s - LogDerivativeChebyshev.H (fun j : {v // v ∉ S} => N j.1) (fun j => c j.1) s,
    ?_, fun s hs => ?_⟩
  · have hb : Continuous fun s => ∑ v ∈ S, b s v := by
      refine continuous_finsetSum _ fun v _ => continuous_const.mul ?_
      have h0 : ((N v : ℕ) : ℂ) ≠ 0 := by
        have := hN2 v
        exact_mod_cast (show N v ≠ 0 by omega)
      exact continuous_neg.const_cpow (Or.inl h0)
    have hdf : ContinuousOn (deriv f) {s | 1 ≤ s.re} := fun s hs =>
      (hf s hs).1.deriv.continuousAt.continuousWithinAt
    have hff : ContinuousOn f {s | 1 ≤ s.re} := fun s hs =>
      (hf s hs).1.continuousAt.continuousWithinAt
    exact (hb.continuousOn.sub (hdf.div hff fun s hs => (hf s hs).2)).sub
      (LogDerivativeChebyshev.H_cont hP hc hSum)
  · have hk := LogDerivativeChebyshev.key (L := fun w => f w / (w - 1) ^ m) hP hc hSum hprod hs
    have hk2 := (Finset.hasSum_compl_iff (f := b s) S).1 hk
    have hl := LogDerivativeChebyshev.lseries_eq hT (fun v => by have := hN2 v; omega) (fun v => (c v).sum) s _ hk2
    have hs1 : 1 ≤ s.re := hs.le
    have hne : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
    have e := LogDerivativeChebyshev.ld (hf s hs1).1.differentiableAt (hf s hs1).2 hne m
    beta_reduce at hl
    rw [hl, e]
    ring

end CyclicBaseChange

end
end
section
open NumberField Filter Topology Set Complex IsDedekindDomain
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace ZetaPlaceCount
variable (F : Type) [Field F] [NumberField F]
theorem primePow (v : RamanujanSelberg.Pl F) : IsPrimePow (PlaceNorm₃ F v) := by
  have hm : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  have h := FiniteField.isPrimePow_card (𝓞 F ⧸ v.asIdeal)
  rw [← Nat.card_eq_fintype_card] at h
  have e : PlaceNorm₃ F v = Nat.card (𝓞 F ⧸ v.asIdeal) := by
    rw [PlaceNorm₃, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [e]; exact h
theorem fin (X : ℕ) : {v : RamanujanSelberg.Pl F | PlaceNorm₃ F v ≤ X}.Finite := by
  have h := Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) X
  refine (h.preimage (f := fun v : RamanujanSelberg.Pl F => v.asIdeal) ?_).subset fun v hv => hv
  intro a _ b _ e
  exact HeightOneSpectrum.ext e
theorem mem_placesOfNormLe (X : ℕ) (v : RamanujanSelberg.Pl F) : v ∈ PlacesOfNormLe F X ↔ PlaceNorm₃ F v ≤ X := by
  rw [PlacesOfNormLe, dif_pos (fin F X)]; simp
theorem card_le (n : ℕ) (W : Finset (RamanujanSelberg.Pl F)) (hW : ∀ v ∈ W, PlaceNorm₃ F v = n) : W.card ≤ Module.finrank ℚ F := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨v0, h0⟩
  · simp
  obtain ⟨p, k, hp, hk, e⟩ := (isPrimePow_nat_iff _).1 (primePow F v0)
  rw [hW v0 h0] at e
  have mem : ∀ v ∈ W, (p : 𝓞 F) ∈ v.asIdeal := fun v hv => by
    have a := Ideal.absNorm_mem v.asIdeal
    change ((PlaceNorm₃ F v : ℕ) : 𝓞 F) ∈ _ at a
    rw [hW v hv, ← e, Nat.cast_pow] at a
    exact v.isPrime.mem_of_pow_mem _ a
  have d : ∏ v ∈ W, v.asIdeal ∣ Ideal.span {(p : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime ?_ fun v hv => ?_
    · intro a _ b _ hab
      exact a.isCoprime_of_ne b hab
    · exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (mem v hv))
  have d2 := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at d2
  have c : ∏ v ∈ W, Ideal.absNorm v.asIdeal = p ^ (k * W.card) := by
    rw [Finset.prod_congr rfl (g := fun _ => p ^ k) fun v hv => by
      have := hW v hv
      rw [PlaceNorm₃] at this
      rw [this, e], Finset.prod_const, pow_mul]
  rw [c] at d2
  have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 d2
  nlinarith
end ZetaPlaceCount
end CyclicBaseChange
end
end
section
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace FusionGraphClassification
variable {C : Type} {ten : C → Multiset C} {rk : C → ℕ}

theorem mem_symm (hsym : ∀ A B, (ten A).count B = (ten B).count A) {A B : C} (h : B ∈ ten A) :
    A ∈ ten B := by
  rw [← Multiset.count_pos] at h ⊢
  rwa [← hsym]

theorem le_of_mem {R : Multiset C} {D : C} (h : D ∈ R) : rk D ≤ (R.map rk).sum := by
  obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem h
  simp

theorem sum_cons_erase {R : Multiset C} {D : C} (h : D ∈ R) :
    rk D + ((R.erase D).map rk).sum = (R.map rk).sum := by
  conv_rhs => rw [← Multiset.cons_erase h]
  simp

theorem sum_erase (hsum : ∀ A, ((ten A).map rk).sum = 2 * rk A) {A D : C} (h : D ∈ ten A) :
    rk D + (((ten A).erase D).map rk).sum = 2 * rk A := by
  rw [sum_cons_erase h, hsum]

theorem glue {A : C} {R : Multiset C}
    (H : ∀ D ∈ R, ∃ T : Finset C, D ∈ T ∧ ∀ B ∈ T, ∀ E ∈ ten B, E ∈ T ∨ E = A) :
    ∃ U : Finset C, (∀ D ∈ R, D ∈ U) ∧ ∀ B ∈ U, ∀ E ∈ ten B, E ∈ U ∨ E = A := by
  choose! t ht using H
  refine ⟨R.toFinset.biUnion t, ?_, ?_⟩
  · intro D hD
    exact Finset.mem_biUnion.2 ⟨D, Multiset.mem_toFinset.2 hD, (ht D hD).1⟩
  · intro B hB E hE
    obtain ⟨D, hD, hBD⟩ := Finset.mem_biUnion.1 hB
    have hD' := Multiset.mem_toFinset.1 hD
    rcases (ht D hD').2 B hBD E hE with h | h
    · exact Or.inl (Finset.mem_biUnion.2 ⟨D, hD, h⟩)
    · exact Or.inr h

theorem low (hpos : ∀ A, 0 < rk A) (hsym : ∀ A B, (ten A).count B = (ten B).count A)
    (hsum : ∀ A, ((ten A).map rk).sum = 2 * rk A) : ∀ (n : ℕ) (A P : C), rk A ≤ n → P ∈ ten A →
    rk A < rk P → ∃ T : Finset C, A ∈ T ∧ ∀ B ∈ T, ∀ D ∈ ten B, D ∈ T ∨ D = P := by
  intro n
  induction n with
  | zero => intro A P h; have := hpos A; omega
  | succ n ih =>
    intro A P hn hP hlt
    have hs := sum_erase hsum hP
    have key : ∀ D ∈ (ten A).erase P, ∃ T : Finset C, D ∈ T ∧ ∀ B ∈ T, ∀ E ∈ ten B, E ∈ T ∨ E = A := by
      intro D hD
      have h1 : rk D ≤ (((ten A).erase P).map rk).sum := le_of_mem hD
      have h2 : A ∈ ten D := mem_symm hsym (Multiset.mem_of_mem_erase hD)
      exact ih D A (by omega) h2 (by omega)
    obtain ⟨U, hU, hUc⟩ := glue key
    refine ⟨insert A U, Finset.mem_insert_self _ _, ?_⟩
    intro B hB D hD
    rcases Finset.mem_insert.1 hB with rfl | hB
    · by_cases hDP : D = P
      · exact Or.inr hDP
      · exact Or.inl (Finset.mem_insert_of_mem (hU D ((Multiset.mem_erase_of_ne hDP).2 hD)))
    · rcases hUc B hB D hD with h | h
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inl (h ▸ Finset.mem_insert_self _ _)

theorem rank_one (hpos : ∀ A, 0 < rk A) (hsum : ∀ A, ((ten A).map rk).sum = 2 * rk A) {E b : C}
    (hE : rk E = 1) (hb : rk b = 2) (h : b ∈ ten E) : ten E = {b} := by
  have hs := sum_erase hsum h
  have hz : (ten E).erase b = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro D hD
    have h1 : rk D ≤ (((ten E).erase b).map rk).sum := le_of_mem hD
    have := hpos D
    omega
  have h' := Multiset.cons_erase h
  rw [hz] at h'
  exact h'.symm

def Inv (ten : C → Multiset C) (rk : C → ℕ) (o π : C) (k : ℕ) (a b : C) : Prop :=
  rk a = k + 1 ∧ rk b = k + 2 ∧ a ∈ ten b ∧ (k = 0 → a = o ∧ b = π) ∧
    ∃ T : Finset C, o ∈ T ∧ a ∈ T ∧ ∀ B ∈ T, ∀ D ∈ ten B, D ∈ T ∨ D = b

theorem inv_zero (hsym : ∀ A B, (ten A).count B = (ten B).count A)
    (hsum : ∀ A, ((ten A).map rk).sum = 2 * rk A) {o π : C} (h1 : rk o = 1) (ho : ten o = {π}) :
    Inv ten rk o π 0 o π := by
  have hπ : rk π = 2 := by
    have := hsum o
    rw [ho, h1] at this
    simpa using this
  refine ⟨h1, hπ, mem_symm hsym (by rw [ho]; simp), fun _ => ⟨rfl, rfl⟩, {o}, by simp, by simp, ?_⟩
  intro B hB D hD
  rw [Finset.mem_singleton] at hB
  subst hB
  rw [ho, Multiset.mem_singleton] at hD
  exact Or.inr hD

theorem step (hpos : ∀ A, 0 < rk A) (hsym : ∀ A B, (ten A).count B = (ten B).count A)
    (hsum : ∀ A, ((ten A).map rk).sum = 2 * rk A) {o π : C} (ho : ten o = {π})
    (h2 : ¬ ∃ B, B ≠ o ∧ ten B = {π} ∧ rk B = 1)
    (h3 : ¬ ∃ T : Finset C, o ∈ T ∧ ∀ A ∈ T, ∀ B ∈ ten A, B ∈ T) {k : ℕ} {a b : C}
    (hI : Inv ten rk o π k a b) : ∃ B, ten b = {B, a} ∧ Inv ten rk o π (k + 1) b B := by
  obtain ⟨ra, rb, hab, h0, T, hoT, haT, hT⟩ := hI
  have hs := sum_erase hsum hab
  have hcons := (Multiset.cons_erase hab).symm
  obtain ⟨R, hR⟩ : ∃ R, R = (ten b).erase a := ⟨_, rfl⟩
  rw [← hR] at hs hcons
  have hmem : ∀ D ∈ R, D ∈ ten b := fun D hD => by
    rw [hcons]; exact Multiset.mem_cons_of_mem hD
  by_cases norms_le_uniformBound : ∃ D ∈ R, rk b ≤ rk D
  · obtain ⟨D, hD, hDb⟩ := norms_le_uniformBound
    have hs2 := sum_cons_erase (rk := rk) hD
    by_cases hz : R.erase D = 0
    · have hRD : R = {D} := by
        have h' := Multiset.cons_erase hD
        rw [hz] at h'
        exact h'.symm
      rw [hz] at hs2
      have hrD : rk D = k + 3 := by
        simp only [Multiset.map_zero, Multiset.sum_zero] at hs2
        omega
      have hten : ten b = {D, a} := by
        rw [hcons, hRD]
        exact Multiset.pair_comm a D
      refine ⟨D, hten, rb, hrD, mem_symm hsym (hmem D hD), fun h => by omega, insert b T,
        Finset.mem_insert_of_mem hoT, Finset.mem_insert_self _ _, ?_⟩
      intro B hB E hE
      rcases Finset.mem_insert.1 hB with rfl | hB
      · rw [hten] at hE
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hE
        rcases hE with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (Finset.mem_insert_of_mem haT)
      · rcases hT B hB E hE with h | rfl
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · exact Or.inl (Finset.mem_insert_self _ _)
    · exfalso
      obtain ⟨E, hE⟩ := Multiset.exists_mem_of_ne_zero hz
      have h1 : rk E ≤ ((R.erase D).map rk).sum := le_of_mem hE
      have hpE := hpos E
      have hE1 : rk E = 1 := by omega
      have hER : E ∈ R := Multiset.mem_of_mem_erase hE
      have hbE : b ∈ ten E := mem_symm hsym (hmem E hER)
      have h4 : rk b ≤ ((ten E).map rk).sum := le_of_mem hbE
      rw [hsum, hE1] at h4
      have hk : k = 0 := by omega
      obtain ⟨rfl, rfl⟩ := h0 hk
      refine h2 ⟨E, ?_, rank_one hpos hsum hE1 (by omega) hbE, hE1⟩
      rintro rfl
      have c1 : (ten b).count E = 1 := by
        rw [hsym b E, ho]
        simp
      rw [hcons, Multiset.count_cons_self] at c1
      have := Multiset.count_pos.2 hER
      omega
  · exfalso
    have hall : ∀ D ∈ R, rk D < rk b := fun D hD => by
      by_contra h
      exact norms_le_uniformBound ⟨D, hD, by omega⟩
    have H : ∀ D ∈ R, ∃ T : Finset C, D ∈ T ∧ ∀ B ∈ T, ∀ E ∈ ten B, E ∈ T ∨ E = b := fun D hD =>
      low hpos hsym hsum _ D b le_rfl (mem_symm hsym (hmem D hD)) (hall D hD)
    obtain ⟨U, hU, hUc⟩ := glue H
    refine h3 ⟨insert b (T ∪ U), by simp [hoT], ?_⟩
    intro B hB D hD
    simp only [Finset.mem_insert, Finset.mem_union] at hB ⊢
    rcases hB with rfl | hB | hB
    · rw [hcons, Multiset.mem_cons] at hD
      rcases hD with rfl | hD
      · exact Or.inr (Or.inl haT)
      · exact Or.inr (Or.inr (hU _ hD))
    · rcases hT B hB D hD with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rcases hUc B hB D hD with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h

end FusionGraphClassification
end CyclicBaseChange
end
end
section
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open FusionGraphClassification

theorem fusionGraphTrichotomy_holds : FusionGraphTrichotomy := by
  intro C ten rk o π hpos hsym hsum h1 ho
  by_cases h2 : ∃ B, B ≠ o ∧ ten B = {π} ∧ rk B = 1
  · exact Or.inr (Or.inl h2)
  by_cases h3 : ∃ T : Finset C, o ∈ T ∧ ∀ A ∈ T, ∀ B ∈ ten A, B ∈ T
  · exact Or.inr (Or.inr h3)
  left
  have hst : ∀ (k : ℕ) (p : C × C), ∃ q : C × C, Inv ten rk o π k p.1 p.2 →
      q.1 = p.2 ∧ ten p.2 = {q.2, p.1} ∧ Inv ten rk o π (k + 1) q.1 q.2 := by
    intro k p
    by_cases hp : Inv ten rk o π k p.1 p.2
    · obtain ⟨B, hB, hI⟩ := step hpos hsym hsum ho h2 h3 hp
      exact ⟨(p.2, B), fun _ => ⟨rfl, hB, hI⟩⟩
    · exact ⟨p, fun h => absurd h hp⟩
  choose g hg using hst
  let f : ℕ → C × C := fun k => Nat.rec (o, π) (fun k p => g k p) k
  have hf1 : ∀ k, f (k + 1) = g k (f k) := fun _ => rfl
  have hf : ∀ k, Inv ten rk o π k (f k).1 (f k).2 := by
    intro k
    induction k with
    | zero => exact inv_zero hsym hsum h1 ho
    | succ k ih =>
      rw [hf1]
      exact (hg k (f k) ih).2.2
  have hq : ∀ k, (f (k + 1)).1 = (f k).2 := fun k => by
    rw [hf1]
    exact (hg k (f k) (hf k)).1
  refine ⟨fun k => (f k).1, rfl, hq 0, ?_, fun k => (hf k).1⟩
  intro k
  show ten (f (k + 1)).1 = {(f (k + 1 + 1)).1, (f k).1}
  rw [hq k, hq (k + 1), hf1 k]
  exact (hg k (f k) (hf k)).2.1

end CyclicBaseChange
end
end
section
open Filter Topology Finset
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace PlacePrimeNumberTheorem

variable {ι : Type} {N : ι → ℕ} {T : ℕ → Finset ι}

lemma exists_bound (u : ι → ℂ) (K : ℝ) (h : ∀ᶠ v in cofinite, ‖u v‖ ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v, ‖u v‖ ≤ B := by
  have hf : {v | ¬ ‖u v‖ ≤ K}.Finite := Filter.eventually_cofinite.1 h
  have h0 : 0 ≤ ∑ v ∈ hf.toFinset, ‖u v‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨|K| + ∑ v ∈ hf.toFinset, ‖u v‖, by positivity, fun v => ?_⟩
  by_cases hv : ‖u v‖ ≤ K
  · linarith [le_abs_self K]
  · have := Finset.single_le_sum (f := fun v => ‖u v‖) (fun _ _ => norm_nonneg _)
      (hf.mem_toFinset.2 hv)
    have h1 := abs_nonneg K
    linarith

lemma card_le (h : Nrm N T) {d : ℕ} (hd : ∀ n X, ((T X).filter fun v => N v = n).card ≤ d)
    (X : ℕ) (Z : ℝ) (hZ : 0 ≤ Z) :
    (((T X).filter fun v => (N v : ℝ) ≤ Z).card : ℝ) ≤ d * Z := by
  set S := (T X).filter fun v => (N v : ℝ) ≤ Z with hS
  have hm : ∀ v ∈ S, N v ∈ Finset.Icc 1 ⌊Z⌋₊ := fun v hv => by
    rw [Finset.mem_Icc]
    exact ⟨(h.1 v).one_lt.le, Nat.le_floor (Finset.mem_filter.1 hv).2⟩
  have h1 : S.card = ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, (S.filter fun v => N v = n).card :=
    Finset.card_eq_sum_card_fiberwise hm
  have h2 : S.card ≤ ⌊Z⌋₊ * d := by
    rw [h1]
    refine (Finset.sum_le_card_nsmul _ _ d fun n _ => ?_).trans (by simp)
    refine (Finset.card_le_card fun v hv => ?_).trans (hd n X)
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨(Finset.mem_filter.1 hv.1).1, hv.2⟩
  have h3 : (S.card : ℝ) ≤ (⌊Z⌋₊ : ℝ) * d := by exact_mod_cast h2
  have h4 := Nat.floor_le hZ
  have h5 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

lemma key (h : Nrm N T) {d : ℕ} (hd : ∀ n X, ((T X).filter fun v => N v = n).card ≤ d)
    (w : ι → ℂ) (B δ : ℝ) (hB : 0 ≤ B) (hw : ∀ v, ‖w v‖ ≤ B) (hδ : 0 ≤ δ) (X : ℕ) (hX : 1 ≤ X) :
    ‖∑ v ∈ T X, w v * ((Real.log X - Real.log (N v) : ℝ) : ℂ)‖ ≤
      B * (δ * Real.log X * (T X).card + Real.log X * (d * (X : ℝ) ^ (1 - δ))) := by
  have hX0 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hlx : 0 ≤ Real.log X := Real.log_nonneg hX0
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ v ∈ T X, ‖w v * ((Real.log X - Real.log (N v) : ℝ) : ℂ)‖ ≤
      B * (δ * Real.log X + (if (N v : ℝ) ≤ (X : ℝ) ^ (1 - δ) then Real.log X else 0)) := by
    intro v hv
    have hp1 : (1 : ℝ) ≤ N v := by exact_mod_cast (h.1 v).one_lt.le
    have hpX : (N v : ℝ) ≤ X := by exact_mod_cast (h.2.1 X v).1 hv
    have h0 : 0 ≤ Real.log X - Real.log (N v) :=
      sub_nonneg.2 (Real.log_le_log (by linarith) hpX)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_mul (hw v) (ArtinSatoTate.Pn.log_split hδ hp1 hpX) h0 hB
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  have := card_le h hd X ((X : ℝ) ^ (1 - δ)) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right this hlx]

lemma small (h : Nrm N T) {d : ℕ} (hd : ∀ n X, ((T X).filter fun v => N v = n).card ≤ d)
    (w : ι → ℂ) (B M : ℝ) (hB : 0 ≤ B) (hw : ∀ v, ‖w v‖ ≤ B) (hM : 0 ≤ M)
    (hR : ∀ᶠ X : ℕ in atTop, ((T X).card : ℝ) * Real.log X / X ≤ M) :
    Tendsto (fun X : ℕ => (∑ v ∈ T X, w v * ((Real.log X - Real.log (N v) : ℝ) : ℂ)) / (X : ℂ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (2 * ((B + 1) * (M + 1))) with hδd
  have hδ : 0 < δ := by positivity
  have e : δ * ((B + 1) * (M + 1)) = ε / 2 := by rw [hδd]; field_simp
  have hBδ : B * δ * M ≤ ε / 2 := by
    have : B * M ≤ (B + 1) * (M + 1) := by nlinarith
    calc B * δ * M = δ * (B * M) := by ring
      _ ≤ δ * ((B + 1) * (M + 1)) := mul_le_mul_of_nonneg_left this hδ.le
      _ = ε / 2 := e
  have t2 : Tendsto (fun X : ℕ => Real.log X / (X : ℝ) ^ δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have t3 := t2.const_mul (B * d)
  rw [mul_zero] at t3
  filter_upwards [t3.eventually (gt_mem_nhds (half_pos hε)), hR, eventually_ge_atTop 2]
    with X h3 hr hX2
  have hX : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hX0 : (0 : ℝ) < X := by linarith
  have hP : 0 < (X : ℝ) ^ δ := Real.rpow_pos_of_pos hX0 _
  have k := key h hd w B δ hB hw hδ.le X (by omega)
  have hxd : (X : ℝ) ^ (1 - δ) = X / (X : ℝ) ^ δ := by
    rw [Real.rpow_sub hX0, Real.rpow_one]
  rw [dist_zero_right, norm_div, Complex.norm_natCast, div_lt_iff₀ hX0]
  refine k.trans_lt ?_
  rw [hxd]
  have e2 : B * (δ * Real.log X * (T X).card + Real.log X * (d * ((X : ℝ) / (X : ℝ) ^ δ))) =
      (B * δ * (((T X).card : ℝ) * Real.log X / X) + B * d * (Real.log X / (X : ℝ) ^ δ)) * X := by
    field_simp
  rw [e2]
  refine mul_lt_mul_of_pos_right ?_ hX0
  have := mul_le_mul_of_nonneg_left hr (show 0 ≤ B * δ by positivity)
  linarith

lemma bound_R (h : Nrm N T) {d : ℕ} (hd : ∀ n X, ((T X).filter fun v => N v = n).card ≤ d)
    (hθ : Tendsto (fun X : ℕ => (∑ v ∈ T X, Real.log (N v)) / X) atTop (𝓝 1)) :
    ∀ᶠ X : ℕ in atTop, ((T X).card : ℝ) * Real.log X / X ≤ 3 := by
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have t2 : Tendsto (fun X : ℕ => Real.log X / (X : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have t3 := (hθ.const_mul 2).add (t2.const_mul (2 * (d : ℝ)))
  rw [mul_zero, add_zero, mul_one] at t3
  filter_upwards [t3.eventually (gt_mem_nhds (show (2 : ℝ) < 3 by norm_num)), eventually_ge_atTop 2]
    with X h3 hX2
  have hX : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hX0 : (0 : ℝ) < X := by linarith
  have hP : 0 < (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have k := key h hd (fun _ => 1) 1 (1 / 2) zero_le_one (by simp) hδ.le X (by omega)
  have e : ∑ v ∈ T X, (1 : ℂ) * ((Real.log X - Real.log (N v) : ℝ) : ℂ) =
      (((T X).card * Real.log X - ∑ v ∈ T X, Real.log (N v) : ℝ) : ℂ) := by
    push_cast
    simp only [one_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [e, Complex.norm_real, Real.norm_eq_abs] at k
  have k2 := (le_abs_self _).trans k
  have hxd : (X : ℝ) ^ (1 - 1 / 2 : ℝ) = X / (X : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_sub hX0, Real.rpow_one]
  rw [hxd] at k2
  rw [div_le_iff₀ hX0]
  have e2 : (2 * ((∑ v ∈ T X, Real.log (N v)) / X) +
      2 * d * (Real.log X / (X : ℝ) ^ (1 / 2 : ℝ))) * X =
      2 * (∑ v ∈ T X, Real.log (N v)) + 2 * (Real.log X * (d * ((X : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)))) := by
    field_simp
  have h4 := mul_lt_mul_of_pos_right h3 hX0
  rw [e2] at h4
  nlinarith

end PlacePrimeNumberTheorem

theorem unl : LogWeightRemoval := by
  intro ι N T h hθ
  obtain ⟨d, hd⟩ := h.2.2
  have hR := PlacePrimeNumberTheorem.bound_R h hd hθ
  have hcast : Tendsto (fun X : ℕ => (((∑ v ∈ T X, Real.log (N v)) / X : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp hθ
  have s1 := PlacePrimeNumberTheorem.small h hd (fun _ => 1) 1 3 zero_le_one (by simp) (by norm_num) hR
  have r1 : Tendsto (fun X : ℕ => ((T X).card : ℝ) * Real.log X / X) atTop (𝓝 1) := by
    have t := (Complex.continuous_re.tendsto _).comp (s1.add hcast)
    simp only [zero_add, Complex.ofReal_one, Complex.one_re] at t
    refine t.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have e : (∑ v ∈ T X, (1 : ℂ) * ((Real.log X - Real.log (N v) : ℝ) : ℂ)) / (X : ℂ) +
        (((∑ v ∈ T X, Real.log (N v)) / X : ℝ) : ℂ) = ((((T X).card : ℝ) * Real.log X / X : ℝ) : ℂ) := by
      push_cast
      simp only [one_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← add_div]
      ring
    simp only [Function.comp]
    rw [e, Complex.ofReal_re]
  refine ⟨r1, fun u K c hu hS => ?_⟩
  obtain ⟨B, hB, hb⟩ := PlacePrimeNumberTheorem.exists_bound u K hu
  have s2 := (PlacePrimeNumberTheorem.small h hd u B 3 hB hb (by norm_num) hR).add hS
  rw [zero_add] at s2
  have r2 : Tendsto (fun X : ℕ => ((((T X).card : ℝ) * Real.log X / X : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp r1
  have q := s2.div r2 (by norm_num)
  rw [Complex.ofReal_one, div_one] at q
  unfold Mean
  refine q.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX2
  have hX : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hL : (Real.log X : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by linarith)).ne'
  have hX0 : (X : ℂ) ≠ 0 := by
    exact_mod_cast (show X ≠ 0 by omega)
  have e : (∑ v ∈ T X, u v * ((Real.log X - Real.log (N v) : ℝ) : ℂ)) / (X : ℂ) +
      (∑ v ∈ T X, u v * Real.log (N v)) / X = (∑ v ∈ T X, u v) * Real.log X / X := by
    rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by push_cast; ring
  simp only [Pi.div_apply]
  rw [e, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast,
    div_div_div_cancel_right₀ hX0, mul_div_mul_right _ _ hL]

end CyclicBaseChange
end
end
section
open Filter Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace CyclicBaseChange
namespace PlacePrimeNumberTheorem

variable {ι : Type} {N : ι → ℕ} {T : ℕ → Finset ι}

def ser (N : ι → ℕ) (T : ℕ → Finset ι) (u : ι → ℂ) : ℕ → ℂ :=
  fun n => ∑ v ∈ (T n).filter (fun v => N v = n), u v * Real.log n

lemma sum_fib (h : Nrm N T) (g : ι → ℕ → ℝ) (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, ∑ v ∈ (T n).filter (fun v => N v = n), g v n = ∑ v ∈ T X, g v (N v) := by
  have e : ∀ n ∈ Finset.Icc 1 X, (T n).filter (fun v => N v = n) = (T X).filter (fun v => N v = n) := by
    intro n hn
    ext v
    simp only [Finset.mem_filter, h.2.1]
    have := (Finset.mem_Icc.1 hn).2
    constructor
    · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
    · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
  calc _ = ∑ n ∈ Finset.Icc 1 X, ∑ v ∈ (T X).filter (fun v => N v = n), g v (N v) :=
        Finset.sum_congr rfl fun n hn => by
          rw [e n hn]
          exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun v hv => by
        rw [Finset.mem_Icc]
        exact ⟨(h.1 v).one_lt.le, (h.2.1 X v).1 hv⟩) _

lemma ser_bound {d : ℕ} (hd : ∀ n X, ((T X).filter fun v => N v = n).card ≤ d)
    (u : ι → ℂ) (B : ℝ) (hB : 0 ≤ B) (hu : ∀ v, ‖u v‖ ≤ B) (n : ℕ) :
    ‖ser N T u n‖ ≤ (d * B) * Real.log n := by
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ v ∈ (T n).filter (fun v => N v = n), ‖u v * (Real.log n : ℂ)‖ ≤ B * Real.log n := by
    intro v _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl]
    exact mul_le_mul_of_nonneg_right (hu v) hl
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hd n n

lemma lSeriesSummable_placeCoeff_of_bounded {d : ℕ} (hd : ∀ n X, ((T X).filter fun v => N v = n).card ≤ d)
    (u : ι → ℂ) (B : ℝ) (hB : 0 ≤ B) (hu : ∀ v, ‖u v‖ ≤ B) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (ser N T u) s :=
  ArtinSatoTate.Pn.lSeriesSummable_of_norm_le_log _ (d * B) (ser_bound hd u B hB hu) hs

lemma tendsto_sum_mul_log_of_wienerIkehara (w : ArtinSatoTate.WienerIkeharaChebyshev) (h : Nrm N T) (C : ℝ) (hC : ∀ X : ℕ, ∑ v ∈ T X, Real.log (N v) ≤ C * X)
    (g : ι → ℝ) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ v, 0 ≤ g v) (hgB : ∀ v, g v ≤ B) (A : ℝ) (H : ℂ → ℂ)
    (hH : ContinuousOn H {s | 1 ≤ s.re})
    (hL : ∀ s : ℂ, 1 < s.re → H s = LSeries (ser N T fun v => (g v : ℂ)) s - A / (s - 1)) :
    Tendsto (fun X : ℕ => (∑ v ∈ T X, g v * Real.log (N v)) / X) atTop (𝓝 A) := by
  have hlog : ∀ v, 0 ≤ Real.log (N v) := fun v => Real.log_natCast_nonneg _
  have := w (fun n => ∑ v ∈ (T n).filter (fun v => N v = n), g v * Real.log n) A (B * C) H
    (fun n => Finset.sum_nonneg fun v _ => mul_nonneg (hg v) (Real.log_natCast_nonneg n))
    (fun X => by
      rw [sum_fib h (fun v n => g v * Real.log n)]
      have h1 : ∑ v ∈ T X, g v * Real.log (N v) ≤ ∑ v ∈ T X, B * Real.log (N v) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hgB v) (hlog v)
      rw [← Finset.mul_sum] at h1
      have h2 := mul_le_mul_of_nonneg_left (hC X) hB
      linarith)
    hH
    (fun s hs => by
      rw [hL s hs]
      congr 2
      funext n
      simp only [ser]
      push_cast
      rfl)
  simpa only [sum_fib h (fun v n => g v * Real.log n)] using this

lemma real_limit (w : ArtinSatoTate.WienerIkeharaChebyshev) (h : Nrm N T) {d : ℕ}
    (hd : ∀ n X, ((T X).filter fun v => N v = n).card ≤ d)
    (C : ℝ) (hC : ∀ X : ℕ, ∑ v ∈ T X, Real.log (N v) ≤ C * X)
    (f : ι → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ v, |f v| ≤ B) (A : ℝ) (H G0 : ℂ → ℂ)
    (hH : ContinuousOn H {s | 1 ≤ s.re})
    (hL : ∀ s : ℂ, 1 < s.re → H s = LSeries (ser N T fun v => (f v : ℂ)) s - A / (s - 1))
    (hG0 : ContinuousOn G0 {s | 1 ≤ s.re})
    (hZ : ∀ s : ℂ, 1 < s.re → G0 s = LSeries (ser N T fun _ => 1) s - 1 / (s - 1)) :
    Tendsto (fun X : ℕ => (∑ v ∈ T X, f v * Real.log (N v)) / X) atTop (𝓝 A) := by
  have t0 := tendsto_sum_mul_log_of_wienerIkehara w h C hC (fun _ => 1) 1 zero_le_one (fun _ => zero_le_one) (fun _ => le_rfl) 1 G0
    hG0 (fun s hs => by simpa using hZ s hs)
  have t1 := tendsto_sum_mul_log_of_wienerIkehara w h C hC (fun v => B + f v) (2 * B) (by positivity)
    (fun v => by linarith [neg_abs_le (f v), hf v]) (fun v => by linarith [le_abs_self (f v), hf v])
    (B + A) (fun s => H s + B * G0 s) (hH.add (continuousOn_const.mul hG0))
    (fun s hs => by
      have s1 : LSeriesSummable (ser N T fun v => (f v : ℂ)) s :=
        lSeriesSummable_placeCoeff_of_bounded hd _ B hB (fun v => by rw [Complex.norm_real]; exact hf v) hs
      have s2 : LSeriesSummable (ser N T fun _ => 1) s :=
        lSeriesSummable_placeCoeff_of_bounded hd _ 1 zero_le_one (fun v => by simp) hs
      have e : ser N T (fun v => ((B + f v : ℝ) : ℂ)) =
          ser N T (fun v => (f v : ℂ)) + (B : ℂ) • ser N T (fun _ => 1) := by
        funext n
        simp only [ser, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Complex.ofReal_add]
        ring
      rw [e, LSeries_add s1 (s2.smul _), LSeries_smul, hL s hs, hZ s hs, Complex.ofReal_add]
      ring)
  have t2 := t1.sub (t0.const_mul B)
  rw [mul_one, add_sub_cancel_left] at t2
  refine t2.congr fun X => ?_
  rw [← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by ring

lemma ser_conj (u : ι → ℂ) : ser N T (fun v => conj (u v)) = fun n => conj (ser N T u n) := by
  funext n
  simp only [ser, map_sum, map_mul, Complex.conj_ofReal]

lemma tendsto_sum_mul_log_div_complex (w : ArtinSatoTate.WienerIkeharaChebyshev) (h : Nrm N T) {d : ℕ}
    (hd : ∀ n X, ((T X).filter fun v => N v = n).card ≤ d)
    (C : ℝ) (hC : ∀ X : ℕ, ∑ v ∈ T X, Real.log (N v) ≤ C * X)
    (u : ι → ℂ) (B : ℝ) (hB : 0 ≤ B) (hu : ∀ v, ‖u v‖ ≤ B) (A : ℝ) (G G0 : ℂ → ℂ)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hGs : ∀ s : ℂ, 1 < s.re → G s = LSeries (ser N T u) s - A / (s - 1))
    (hG0 : ContinuousOn G0 {s | 1 ≤ s.re})
    (hZ : ∀ s : ℂ, 1 < s.re → G0 s = LSeries (ser N T fun _ => 1) s - 1 / (s - 1)) :
    Tendsto (fun X : ℕ => (∑ v ∈ T X, u v * Real.log (N v)) / X) atTop (𝓝 (A : ℂ)) := by
  have sa : ∀ s : ℂ, 1 < s.re → LSeriesSummable (ser N T u) s := fun s hs =>
    lSeriesSummable_placeCoeff_of_bounded hd u B hB hu hs
  have sc : ∀ s : ℂ, 1 < s.re → LSeriesSummable (ser N T fun v => conj (u v)) s := fun s hs =>
    lSeriesSummable_placeCoeff_of_bounded hd _ B hB (fun v => by rw [Complex.norm_conj]; exact hu v) hs
  have hcc : Continuous (fun s : ℂ => conj s) := Complex.continuous_conj
  have hGc : ContinuousOn (fun s => conj (G (conj s))) {s | 1 ≤ s.re} :=
    hcc.comp_continuousOn (hG.comp hcc.continuousOn (fun s hs => by simpa using hs))
  have hGcs : ∀ s : ℂ, 1 < s.re →
      conj (G (conj s)) = LSeries (ser N T fun v => conj (u v)) s - A / (s - 1) := fun s hs => by
    rw [ser_conj, ArtinSatoTate.Pn.lseries_conj, hGs (conj s) (by simpa using hs)]
    simp [map_sub, map_div₀]
  have tre := real_limit w h hd C hC (fun v => (u v).re) B hB
    (fun v => (Complex.abs_re_le_norm _).trans (hu v)) A
    (fun s => (1 / 2 : ℂ) * (G s + conj (G (conj s)))) G0
    (continuousOn_const.mul (hG.add hGc))
    (fun s hs => by
      have e : ser N T (fun v => (((u v).re : ℝ) : ℂ)) =
          (1 / 2 : ℂ) • (ser N T u + ser N T fun v => conj (u v)) := by
        funext n
        simp only [ser, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Complex.re_eq_add_conj]
        ring
      rw [e, LSeries_smul, LSeries_add (sa s hs) (sc s hs), hGs s hs, hGcs s hs]
      ring)
    hG0 hZ
  have tim := real_limit w h hd C hC (fun v => (u v).im) B hB
    (fun v => (Complex.abs_im_le_norm _).trans (hu v)) 0
    (fun s => (1 / (2 * Complex.I)) * (G s - conj (G (conj s)))) G0
    (continuousOn_const.mul (hG.sub hGc))
    (fun s hs => by
      have e : ser N T (fun v => (((u v).im : ℝ) : ℂ)) =
          (1 / (2 * Complex.I)) • (ser N T u - ser N T fun v => conj (u v)) := by
        funext n
        simp only [ser, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Complex.im_eq_sub_conj]
        ring
      rw [e, LSeries_smul, LSeries_sub (sa s hs) (sc s hs), hGs s hs, hGcs s hs,
        Complex.ofReal_zero]
      ring)
    hG0 hZ
  have t := ((Complex.continuous_ofReal.tendsto A).comp tre).add
    (((Complex.continuous_ofReal.tendsto 0).comp tim).mul_const Complex.I)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at t
  refine t.congr fun X => ?_
  simp only [Function.comp, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  rw [div_mul_eq_mul_div, ← add_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  linear_combination (Real.log (N v) : ℂ) * Complex.re_add_im (u v)

end PlacePrimeNumberTheorem

theorem logWeightedPrimeNumberTheorem_of_cheb_logD (w : ArtinSatoTate.WienerIkeharaChebyshev) (c : Cheb) (l : EulerProductLogDerivExtension) : LogWeightedPrimeNumberTheorem := by
  intro ι N T c' m h hZ hBd hNice
  obtain ⟨d, hd⟩ := h.2.2
  obtain ⟨n, hn⟩ := id hBd
  obtain ⟨B, hB, hu⟩ := PlacePrimeNumberTheorem.exists_bound (fun v => (c' v).sum) n (hn.mono fun v hv =>
    (ArtinSatoTate.Pn.sum_norm_le _ hv.2).trans (by exact_mod_cast hv.1))
  obtain ⟨C, hC⟩ := c ι N T h
  obtain ⟨G, hG, hGs⟩ := l c ι N T c' m h hBd hNice
  obtain ⟨G0, hG0, hZs⟩ := l c ι N T (fun _ => {1}) 1 h
    ⟨1, Eventually.of_forall fun v => by simp⟩ hZ
  have := PlacePrimeNumberTheorem.tendsto_sum_mul_log_div_complex w h hd C hC (fun v => (c' v).sum) B hB hu (m : ℝ) G G0 hG
    (fun s hs => by
      rw [hGs s hs, Complex.ofReal_natCast]
      rfl)
    hG0
    (fun s hs => by
      rw [hZs s hs, Nat.cast_one]
      simp only [Multiset.sum_singleton]
      rfl)
  simpa using this

end CyclicBaseChange
end
end
section
end
section
open Filter Topology MeasureTheory Set Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace WeylEvenEquidistribution

variable {ι : Type}

def A (Q : ℕ → Finset ι) (D : ℕ → ℝ) (x : ι → ℝ) (f : ℝ → ℝ) (X : ℕ) : ℝ :=
  (∑ v ∈ Q X, f (x v)) / D X

def Good (Q : ℕ → Finset ι) (D : ℕ → ℝ) (d : ℝ) (x : ι → ℝ) (f : ℝ → ℝ) : Prop :=
  Tendsto (A Q D x f) atTop (𝓝 (d * ArtinSatoTate.WeylEquidistribution.mu f))

variable {Q : ℕ → Finset ι} {D : ℕ → ℝ} {d : ℝ} {x : ι → ℝ}

lemma A_add (f g : ℝ → ℝ) (X : ℕ) :
    A Q D x (fun t => f t + g t) X = A Q D x f X + A Q D x g X := by
  unfold A
  rw [Finset.sum_add_distrib, add_div]

lemma A_smul (c : ℝ) (f : ℝ → ℝ) (X : ℕ) :
    A Q D x (fun t => c * f t) X = c * A Q D x f X := by
  unfold A
  rw [← Finset.mul_sum, mul_div_assoc]

lemma A_mono (hD : ∀ X, 0 ≤ D X) (hx : ∀ X, ∀ v ∈ Q X, x v ∈ Icc (-2 : ℝ) 2) {f g : ℝ → ℝ}
    (h : ∀ t ∈ Icc (-2 : ℝ) 2, f t ≤ g t) (X : ℕ) : A Q D x f X ≤ A Q D x g X := by
  unfold A
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp => h _ (hx X p hp)) (hD X)

lemma good_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h1 : Good Q D d x f) (h2 : Good Q D d x g) : Good Q D d x (fun t => f t + g t) := by
  unfold Good at *
  rw [ArtinSatoTate.WeylEquidistribution.mu_add hf hg, mul_add, show A Q D x (fun t => f t + g t) =
    fun X => A Q D x f X + A Q D x g X from funext (A_add f g)]
  exact Tendsto.add h1 h2

lemma good_smul (c : ℝ) {f : ℝ → ℝ} (h : Good Q D d x f) : Good Q D d x (fun t => c * f t) := by
  unfold Good at *
  rw [ArtinSatoTate.WeylEquidistribution.mu_smul, show A Q D x (fun t => c * f t) = fun X => c * A Q D x f X from
    funext (A_smul c f), mul_left_comm]
  exact Tendsto.const_mul c h

def Hyp (Q : ℕ → Finset ι) (D : ℕ → ℝ) (d : ℝ) (x : ι → ℝ) : Prop := ∀ k : ℕ,
  Tendsto (fun X => (∑ v ∈ Q X, (Chebyshev.S ℝ k).eval (x v)) / D X) atTop
    (𝓝 (if k = 0 then d else 0))

lemma good_S (hk : Hyp Q D d x) (k : ℕ) : Good Q D d x (fun t => (Chebyshev.S ℝ k).eval t) := by
  unfold Good
  rw [ArtinSatoTate.WeylEquidistribution.mu_S]
  have e : d * (if k = 0 then (1 : ℝ) else 0) = if k = 0 then d else 0 := by
    split_ifs <;> simp
  rw [e]
  exact hk k

lemma good_poly (hk : Hyp Q D d x) (p : ℝ[X]) : Good Q D d x (fun t => p.eval t) := by
  have hp : p ∈ ArtinSatoTate.WeylEquidistribution.W := ArtinSatoTate.WeylEquidistribution.all_mem p
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨k, rfl⟩ := hq
    exact good_S hk k
  | zero =>
    have := good_smul (Q := Q) (D := D) (d := d) (x := x) 0 (good_S hk 0)
    simpa using this
  | add a b _ _ ha hb =>
    have := good_add a.continuous b.continuous ha hb
    simpa using this
  | smul c a _ ha =>
    have := good_smul c ha
    simpa using this

lemma small (hd : 0 ≤ d) {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0, d * ε < δ := by
  refine ⟨δ / (d + 1), by positivity, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

lemma sandwich (hd : 0 ≤ d) (hD : ∀ X, 0 ≤ D X) (hx : ∀ X, ∀ v ∈ Q X, x v ∈ Icc (-2 : ℝ) 2)
    (I : ℝ → ℝ) (m : ℝ)
    (H : ∀ ε > 0, ∃ g h, Good Q D d x g ∧ Good Q D d x h ∧
      (∀ t ∈ Icc (-2 : ℝ) 2, g t ≤ I t ∧ I t ≤ h t) ∧
      m - ε ≤ ArtinSatoTate.WeylEquidistribution.mu g ∧ ArtinSatoTate.WeylEquidistribution.mu h ≤ m + ε) : Tendsto (A Q D x I) atTop (𝓝 (d * m)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨ε, hε, hs⟩ := small hd (sub_pos.2 ha)
    obtain ⟨g, h, hg, -, hb, h1, -⟩ := H ε hε
    have h3 := mul_le_mul_of_nonneg_left h1 hd
    have h4 : d * (m - ε) = d * m - d * ε := by ring
    filter_upwards [(tendsto_order.1 hg).1 a (by linarith)] with X hX
    exact hX.trans_le (A_mono hD hx (fun t ht => (hb t ht).1) X)
  · intro a ha
    obtain ⟨ε, hε, hs⟩ := small hd (sub_pos.2 ha)
    obtain ⟨g, h, -, hh, hb, -, h2⟩ := H ε hε
    have h3 := mul_le_mul_of_nonneg_left h2 hd
    have h4 : d * (m + ε) = d * m + d * ε := by ring
    filter_upwards [(tendsto_order.1 hh).2 a (by linarith)] with X hX
    exact (A_mono hD hx (fun t ht => (hb t ht).2) X).trans_lt hX

lemma good_cont (hd : 0 ≤ d) (hD : ∀ X, 0 ≤ D X) (hx : ∀ X, ∀ v ∈ Q X, x v ∈ Icc (-2 : ℝ) 2)
    (hk : Hyp Q D d x) {f : ℝ → ℝ} (hf : Continuous f) : Good Q D d x f := by
  refine sandwich hd hD hx f (ArtinSatoTate.WeylEquidistribution.mu f) fun ε hε => ?_
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-2) 2 f hf.continuousOn (ε / 2)
    (by linarith)
  refine ⟨fun t => (P - C (ε / 2)).eval t, fun t => (P + C (ε / 2)).eval t, good_poly hk _,
    good_poly hk _, fun t ht => ?_, ?_, ?_⟩
  · have := abs_lt.1 (hP t ht)
    simp only [eval_sub, eval_add, eval_C]
    constructor <;> linarith [this.1, this.2]
  · have h1 : ArtinSatoTate.WeylEquidistribution.mu (fun t => f t + (-ε)) ≤ ArtinSatoTate.WeylEquidistribution.mu (fun t => (P - C (ε / 2)).eval t) := by
      refine ArtinSatoTate.WeylEquidistribution.mu_mono (by fun_prop) (P - C (ε / 2)).continuous fun t ht => ?_
      have := abs_lt.1 (hP t ht)
      simp only [eval_sub, eval_C]
      linarith [this.1]
    rw [ArtinSatoTate.WeylEquidistribution.mu_add hf continuous_const, ArtinSatoTate.WeylEquidistribution.mu_const] at h1
    linarith
  · have h1 : ArtinSatoTate.WeylEquidistribution.mu (fun t => (P + C (ε / 2)).eval t) ≤ ArtinSatoTate.WeylEquidistribution.mu (fun t => f t + ε) := by
      refine ArtinSatoTate.WeylEquidistribution.mu_mono (P + C (ε / 2)).continuous (by fun_prop) fun t ht => ?_
      have := abs_lt.1 (hP t ht)
      simp only [eval_add, eval_C]
      linarith [this.2]
    rw [ArtinSatoTate.WeylEquidistribution.mu_add hf continuous_const, ArtinSatoTate.WeylEquidistribution.mu_const] at h1
    linarith

theorem core (hd : 0 ≤ d) (hD : ∀ X, 0 ≤ D X) (hx : ∀ X, ∀ v ∈ Q X, x v ∈ Icc (-2 : ℝ) 2)
    (hk : Hyp Q D d x) {α β : ℝ} (h1 : -2 ≤ α) (h2 : α ≤ β) (h3 : β ≤ 2) :
    Tendsto (fun X => (((Q X).filter fun v => x v ∈ Icc α β).card : ℝ) / D X) atTop
      (𝓝 (d * ∫ t in α..β, ArtinSatoTate.WeylEquidistribution.w t)) := by
  set I : ℝ → ℝ := (Icc α β).indicator (fun _ => 1) with hI
  have hA : (fun X => (((Q X).filter fun v => x v ∈ Icc α β).card : ℝ) / D X) = A Q D x I := by
    funext X
    unfold A
    simp only [hI, Set.indicator_apply]
    rw [Finset.sum_boole]
  rw [hA]
  refine sandwich hd hD hx I _ fun ε hε => ?_
  obtain ⟨N, hN1, hN2⟩ := (((tendsto_order.1 (ArtinSatoTate.WeylEquidistribution.mu_lim h1 h2 h3 0)).1 _
    (sub_lt_self _ hε)).and ((tendsto_order.1 (ArtinSatoTate.WeylEquidistribution.mu_lim h1 h2 h3 1)).2 _
    (lt_add_of_pos_right _ hε))).exists
  have hc : ∀ c : ℝ, Continuous fun t => ArtinSatoTate.WeylEquidistribution.cl (c + N * ArtinSatoTate.WeylEquidistribution.e α β t) := fun c =>
    ArtinSatoTate.WeylEquidistribution.cl_cont.comp (continuous_const.add (continuous_const.mul (ArtinSatoTate.WeylEquidistribution.e_cont α β)))
  refine ⟨_, _, good_cont hd hD hx hk (hc 0), good_cont hd hD hx hk (hc 1), fun t _ => ?_,
    hN1.le, hN2.le⟩
  by_cases ht : t ∈ Icc α β
  · have he : 0 ≤ ArtinSatoTate.WeylEquidistribution.e α β t := le_min (by linarith [ht.1]) (by linarith [ht.2])
    have hn : 0 ≤ (N : ℝ) * ArtinSatoTate.WeylEquidistribution.e α β t := by positivity
    simp only [hI, Set.indicator_of_mem ht]
    exact ⟨ArtinSatoTate.WeylEquidistribution.cl_le_one _, (ArtinSatoTate.WeylEquidistribution.cl_of_one_le (by linarith)).ge⟩
  · have he : ArtinSatoTate.WeylEquidistribution.e α β t ≤ 0 := by
      by_contra hp
      have hp' := not_le.1 hp
      have a1 := (lt_min_iff.1 hp').1
      have a2 := (lt_min_iff.1 hp').2
      exact ht ⟨by linarith, by linarith⟩
    have hn : (N : ℝ) * ArtinSatoTate.WeylEquidistribution.e α β t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) he
    simp only [hI, Set.indicator_of_notMem ht]
    exact ⟨(ArtinSatoTate.WeylEquidistribution.cl_of_nonpos (by linarith)).le, ArtinSatoTate.WeylEquidistribution.cl_nonneg _⟩

end WeylEvenEquidistribution
end CyclicBaseChange
end
end
section
open Filter Topology MeasureTheory Set Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace WeylEvenEquidistribution

variable {ι : Type}

lemma mean_re {T : ℕ → Finset ι} {r : ι → ℝ} {u : ι → ℂ} {c : ℂ} (h : Mean T u c)
    (hu : ∀ v, (u v).re = r v) :
    Tendsto (fun X => (∑ v ∈ T X, r v) / ((T X).card : ℝ)) atTop (𝓝 c.re) := by
  have := (Complex.continuous_re.tendsto c).comp h
  refine this.congr fun X => ?_
  simp [Complex.div_natCast_re, hu]

lemma transfer {T : ℕ → Finset ι} (hT : Tendsto (fun X => (T X).card) atTop atTop) {u u' : ι → ℝ}
    (h : ∀ᶠ v in cofinite, u v = u' v) {c : ℝ}
    (H : Tendsto (fun X => (∑ v ∈ T X, u v) / ((T X).card : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun X => (∑ v ∈ T X, u' v) / ((T X).card : ℝ)) atTop (𝓝 c) := by
  have hE : {v | ¬ u v = u' v}.Finite := eventually_cofinite.1 h
  set E := hE.toFinset with hEd
  set B : ℝ := ∑ v ∈ E, |u' v - u v| with hB
  have hb : ∀ X, |∑ v ∈ T X, (u' v - u v)| ≤ B := by
    intro X
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e1 : ∑ v ∈ T X ∩ E, |u' v - u v| = ∑ v ∈ T X, |u' v - u v| := by
      refine Finset.sum_subset Finset.inter_subset_left fun v hv hn => ?_
      have : u v = u' v := by
        by_contra hne
        exact hn (Finset.mem_inter.2 ⟨hv, hE.mem_toFinset.2 hne⟩)
      simp [this]
    rw [← e1]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun _ _ _ => abs_nonneg _
  have hz : Tendsto (fun X => (∑ v ∈ T X, (u' v - u v)) / ((T X).card : ℝ)) atTop (𝓝 0) := by
    have hc : Tendsto (fun X => ((T X).card : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hT
    refine squeeze_zero_norm (fun X => ?_) (tendsto_const_nhds.div_atTop hc : Tendsto
      (fun X => B / ((T X).card : ℝ)) atTop (𝓝 0))
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hb X) (Nat.cast_nonneg _)
  have := H.add hz
  rw [add_zero] at this
  refine this.congr fun X => ?_
  rw [← add_div, ← Finset.sum_add_distrib]
  simp

lemma chebyshevS_eval_neg_and_succ (n : ℕ) (t : ℝ) : (Chebyshev.S ℝ (n : ℤ)).eval (-t) =
      (-1) ^ n * (Chebyshev.S ℝ (n : ℤ)).eval t ∧
    (Chebyshev.S ℝ ((n + 1 : ℕ) : ℤ)).eval (-t) =
      (-1) ^ (n + 1) * (Chebyshev.S ℝ ((n + 1 : ℕ) : ℤ)).eval t := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨a, b⟩ := ih
    have h := Chebyshev.S_add_two ℝ (n : ℤ)
    push_cast at b ⊢
    rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, h]
    simp only [eval_sub, eval_mul, eval_X, a, b]
    ring

lemma S_even (n : ℕ) (t : ℝ) : (Chebyshev.S ℝ ((2 * n : ℕ) : ℤ)).eval (-t) =
    (Chebyshev.S ℝ ((2 * n : ℕ) : ℤ)).eval t := by
  rw [(chebyshevS_eval_neg_and_succ (2 * n) t).1, pow_mul]
  simp

lemma S_odd (n : ℕ) (t : ℝ) : (Chebyshev.S ℝ ((2 * n + 1 : ℕ) : ℤ)).eval (-t) =
    -(Chebyshev.S ℝ ((2 * n + 1 : ℕ) : ℤ)).eval t := by
  rw [(chebyshevS_eval_neg_and_succ (2 * n + 1) t).1, pow_succ, pow_mul]
  simp

def signDoubling (y : ι → ℝ) (p : ι × Bool) : ℝ := if p.2 then y p.1 else -y p.1

lemma sum_prod_bool_signed {M : Type} [AddCommMonoid M] (T : Finset ι) (y : ι → ℝ) (f : ℝ → M) :
    ∑ p ∈ T ×ˢ (Finset.univ : Finset Bool), f (signDoubling y p) = ∑ v ∈ T, (f (y v) + f (-y v)) := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [signDoubling]

lemma weyl_hypothesis_signed {T : ℕ → Finset ι} (hT : Tendsto (fun X => (T X).card) atTop atTop) {y : ι → ℝ}
    (hk : ∀ k : ℕ, 1 ≤ k → Tendsto (fun X => (∑ v ∈ T X, (Chebyshev.S ℝ (2 * k : ℕ)).eval (y v)) /
      ((T X).card : ℝ)) atTop (𝓝 0)) :
    Hyp (fun X => T X ×ˢ (Finset.univ : Finset Bool)) (fun X => ((T X).card : ℝ)) 2 (signDoubling y) := by
  intro k
  simp only [sum_prod_bool_signed (f := fun t => (Chebyshev.S ℝ (k : ℤ)).eval t)]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · by_cases hj : j = 0
    · subst hj
      rw [if_pos (by simp)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hT.eventually_gt_atTop 0] with X hX
      have hX' : ((T X).card : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
      simp
      field_simp
      ring
    · rw [if_neg (by omega)]
      have := (hk j (Nat.one_le_iff_ne_zero.2 hj)).const_mul 2
      rw [mul_zero] at this
      refine this.congr fun X => ?_
      simp only [S_even]
      rw [Finset.sum_add_distrib, ← mul_div_assoc]
      congr 1
      ring
  · rw [if_neg (by omega)]
    refine tendsto_const_nhds.congr fun X => ?_
    simp only [S_odd]
    simp

lemma signed_mem_Icc_neg_two_two {y : ι → ℝ} (hy : ∀ v, y v ∈ Icc (0 : ℝ) 2) (p : ι × Bool) :
    signDoubling y p ∈ Icc (-2 : ℝ) 2 := by
  obtain ⟨v, b⟩ := p
  have h1 := (hy v).1
  have h2 := (hy v).2
  cases b <;> simp only [signDoubling, Bool.false_eq_true, if_true, if_false, mem_Icc] <;>
    constructor <;> linarith

lemma w_neg (t : ℝ) : ArtinSatoTate.WeylEquidistribution.w (-t) = ArtinSatoTate.WeylEquidistribution.w t := by simp [ArtinSatoTate.WeylEquidistribution.w]

lemma w_even (β : ℝ) : ∫ t in (-β)..β, ArtinSatoTate.WeylEquidistribution.w t = 2 * ∫ t in (0 : ℝ)..β, ArtinSatoTate.WeylEquidistribution.w t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := β) ArtinSatoTate.WeylEquidistribution.w
  rw [neg_zero] at h
  simp only [w_neg] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (ArtinSatoTate.WeylEquidistribution.w_cont.intervalIntegrable _ _) (ArtinSatoTate.WeylEquidistribution.w_cont.intervalIntegrable _ _), ← h]
  ring

theorem even_core {T : ℕ → Finset ι} (hT : Tendsto (fun X => (T X).card) atTop atTop) {y : ι → ℝ}
    (hy : ∀ v, y v ∈ Icc (0 : ℝ) 2)
    (hk : ∀ k : ℕ, 1 ≤ k → Tendsto (fun X => (∑ v ∈ T X, (Chebyshev.S ℝ (2 * k : ℕ)).eval (y v)) /
      ((T X).card : ℝ)) atTop (𝓝 0)) {α β : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ β) (h2 : β ≤ 2) :
    Tendsto (fun X => (((T X).filter fun v => y v ∈ Icc α β).card : ℝ) / ((T X).card : ℝ)) atTop
      (𝓝 (2 * ∫ t in α..β, ArtinSatoTate.WeylEquidistribution.w t)) := by
  have hc := fun {a b : ℝ} (ha : -2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) =>
    core (Q := fun X => T X ×ˢ (Finset.univ : Finset Bool)) (D := fun X => ((T X).card : ℝ))
      (d := 2) (x := signDoubling y) (by norm_num) (fun _ => Nat.cast_nonneg _) (fun _ p _ => signed_mem_Icc_neg_two_two hy p)
      (weyl_hypothesis_signed hT hk) ha hab hb
  rcases h0.lt_or_eq with hα | rfl
  · have hcard : ∀ X, (((T X ×ˢ (Finset.univ : Finset Bool)).filter
        fun p => signDoubling y p ∈ Icc α β).card) = ((T X).filter fun v => y v ∈ Icc α β).card := by
      intro X
      rw [Finset.card_filter, Finset.card_filter,
        sum_prod_bool_signed (f := fun t => if t ∈ Icc α β then 1 else 0)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have : -y v ∉ Icc α β := fun h => by linarith [h.1, (hy v).1]
      simp [this]
    simpa only [hcard] using hc (by linarith) h1 h2
  · have hβ : 0 ≤ β := h1
    have hcard : ∀ X, (((T X ×ˢ (Finset.univ : Finset Bool)).filter
        fun p => signDoubling y p ∈ Icc (-β) β).card) =
        2 * ((T X).filter fun v => y v ∈ Icc (0 : ℝ) β).card := by
      intro X
      rw [Finset.card_filter, Finset.card_filter,
        sum_prod_bool_signed (f := fun t => if t ∈ Icc (-β) β then 1 else 0), Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have a0 := (hy v).1
      by_cases hv : y v ≤ β
      · have e1 : y v ∈ Icc (-β) β := ⟨by linarith, hv⟩
        have e2 : -y v ∈ Icc (-β) β := ⟨by linarith, by linarith⟩
        have e3 : y v ∈ Icc (0 : ℝ) β := ⟨a0, hv⟩
        simp [e1, e2, e3]
      · have e1 : y v ∉ Icc (-β) β := fun h => hv h.2
        have e2 : -y v ∉ Icc (-β) β := fun h => hv (by linarith [h.1])
        have e3 : y v ∉ Icc (0 : ℝ) β := fun h => hv h.2
        simp [e1, e2, e3]
    have h3 := (hc (a := -β) (b := β) (by linarith) (by linarith) h2).const_mul (1 / 2 : ℝ)
    rw [w_even, show (1 / 2 : ℝ) * (2 * (2 * ∫ t in (0 : ℝ)..β, ArtinSatoTate.WeylEquidistribution.w t)) =
      2 * ∫ t in (0 : ℝ)..β, ArtinSatoTate.WeylEquidistribution.w t by ring] at h3
    refine h3.congr fun X => ?_
    rw [hcard X]
    push_cast
    ring

end WeylEvenEquidistribution
end CyclicBaseChange
end
end
section
open Filter Topology MeasureTheory Set Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange

theorem weylCriterionDensity_holds : WeylCriterionDensity := by
  intro ι T P d x hT hx hk α β h1 h2 h3
  have hk' : ∀ k : ℕ, Tendsto (fun X => (∑ v ∈ T X, if P v then (Chebyshev.S ℝ k).eval (x v)
      else 0) / ((T X).card : ℝ)) atTop (𝓝 (if k = 0 then d else 0)) := by
    intro k
    have := WeylEvenEquidistribution.mean_re (r := fun v => if P v then (Chebyshev.S ℝ k).eval (x v) else 0) (hk k)
      (fun v => by split_ifs <;> simp only [Complex.ofReal_re, Complex.zero_re])
    convert this using 2
    split_ifs <;> simp
  have hd : 0 ≤ d := by
    have h0 := hk' 0
    rw [if_pos rfl] at h0
    refine ge_of_tendsto' h0 fun X => div_nonneg (Finset.sum_nonneg fun v _ => ?_)
      (Nat.cast_nonneg _)
    split_ifs <;> simp
  set P' : ι → Prop := fun v => P v ∧ x v ∈ Icc (-2 : ℝ) 2 with hP'
  have hH : WeylEvenEquidistribution.Hyp (fun X => (T X).filter P') (fun X => ((T X).card : ℝ)) d x := by
    intro k
    simp only [Finset.sum_filter]
    refine WeylEvenEquidistribution.transfer hT ?_ (hk' k)
    filter_upwards [hx] with v hv
    by_cases hp : P v
    · have hq : P' v := ⟨hp, hv hp⟩
      rw [if_pos hp, if_pos hq]
    · have hq : ¬ P' v := fun h => hp h.1
      rw [if_neg hp, if_neg hq]
  have hc := WeylEvenEquidistribution.core hd (fun _ => Nat.cast_nonneg _)
    (fun X v hv => (Finset.mem_filter.1 hv).2.2) hH h1 h2 h3
  have he : ∀ X, ((T X).filter fun v => P v ∧ x v ∈ Icc α β) =
      ((T X).filter P').filter fun v => x v ∈ Icc α β := by
    intro X
    ext v
    simp only [Finset.mem_filter, hP']
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨⟨a, b, h1.trans c.1, c.2.trans h3⟩, c⟩
    · rintro ⟨⟨a, b, _⟩, c⟩
      exact ⟨a, b, c⟩
  simp only [he]
  exact hc

theorem weylCriterionEven_holds : WeylCriterionEven := by
  intro _ ι T x hT hx hk α β h0 h1 h2
  set y : ι → ℝ := fun v => if x v ∈ Icc (0 : ℝ) 2 then x v else 0 with hyd
  have hy : ∀ v, y v ∈ Icc (0 : ℝ) 2 := by
    intro v
    by_cases hv : x v ∈ Icc (0 : ℝ) 2
    · have e : y v = x v := if_pos hv
      rw [e]
      exact hv
    · have e : y v = 0 := if_neg hv
      rw [e]
      exact ⟨le_refl _, by norm_num⟩
  have hxy : ∀ᶠ v in cofinite, x v = y v := by
    filter_upwards [hx] with v hv
    exact (if_pos hv).symm
  have hk' : ∀ k : ℕ, 1 ≤ k → Tendsto (fun X => (∑ v ∈ T X,
      (Chebyshev.S ℝ (2 * k : ℕ)).eval (y v)) / ((T X).card : ℝ)) atTop (𝓝 0) := by
    intro k hk1
    have := WeylEvenEquidistribution.mean_re (r := fun v => (Chebyshev.S ℝ (2 * k : ℕ)).eval (x v)) (hk k hk1)
      (fun v => Complex.ofReal_re _)
    rw [Complex.zero_re] at this
    refine WeylEvenEquidistribution.transfer hT ?_ this
    filter_upwards [hxy] with v hv
    rw [hv]
  have hc := WeylEvenEquidistribution.even_core hT hy hk' h0 h1 h2
  have hI : ∫ t in α..β, 1 / Real.pi * √(4 - t ^ 2) = 2 * ∫ t in α..β, ArtinSatoTate.WeylEquidistribution.w t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have := Real.pi_ne_zero
    simp only [ArtinSatoTate.WeylEquidistribution.w]
    field_simp
  rw [hI]
  simp only [← Finset.sum_boole] at hc ⊢
  refine WeylEvenEquidistribution.transfer hT ?_ hc
  filter_upwards [hxy] with v hv
  rw [hv]

end CyclicBaseChange
end
end
section
open Filter Topology Set Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.L
namespace EulerProductPowerSums

theorem cpow_real (q σ : ℝ) (hq : 0 < q) : (q : ℂ) ^ (-(σ : ℂ)) = ((q ^ (-σ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow hq.le]
  simp

theorem eulP : Eul := by
  intro ι q t N B D hq ht hB hD
  have hq0 : ∀ v, 0 < q v := fun v => by linarith [hq v]
  have hq1 : ∀ v, 1 ≤ q v := fun v => by linarith [hq v]
  have ht1 : ∀ v, ∀ a ∈ t v, ‖a‖ = 1 := fun v => (ht v).2
  have lim : ∀ s : ℂ, 1 < s.re → Tendsto (fun T : Finset ι =>
      ∏ v ∈ T, ‖(dF (W (t v)) ((q v : ℂ) ^ (-s)))⁻¹‖) atTop (𝓝 ‖D s‖) := by
    intro s hs
    have h : Tendsto (fun T : Finset ι => ∏ v ∈ T, (dF (W (t v)) ((q v : ℂ) ^ (-s)))⁻¹) atTop (𝓝 (D s)) := by
      simpa [HasProd, W] using hD s hs
    simpa [norm_prod] using h.norm
  have hx : ∀ v (σ : ℝ), 1 < σ → 0 ≤ q v ^ (-σ) ∧ q v ^ (-σ) < 1 := fun v σ h =>
    ⟨(Real.rpow_pos_of_pos (hq0 v) _).le,
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith [hq v]) (by linarith)⟩
  have key : ∀ v (σ σ' : ℝ), 1 < σ → σ ≤ σ' →
      1 ≤ ‖(dF (W (t v)) ((q v : ℂ) ^ (-(σ' : ℂ))))⁻¹‖ ∧
      ‖(dF (W (t v)) ((q v : ℂ) ^ (-(σ' : ℂ))))⁻¹‖ ≤ ‖(dF (W (t v)) ((q v : ℂ) ^ (-(σ : ℂ))))⁻¹‖ := by
    intro v σ σ' h1 h2
    rw [cpow_real _ _ (hq0 v), cpow_real _ _ (hq0 v), norm_inv, norm_inv]
    have hle : q v ^ (-σ') ≤ q v ^ (-σ) :=
      Real.rpow_le_rpow_of_exponent_le (hq1 v) (by linarith)
    obtain ⟨p1, p2, p3⟩ := loc (t v) (ht1 v) _ _ (hx v σ' (by linarith)).1 hle (hx v σ h1).2
    obtain ⟨r1, r2, r3⟩ := loc (t v) (ht1 v) _ _ (hx v σ h1).1 le_rfl (hx v σ h1).2
    exact ⟨(one_le_inv₀ p1).2 p3, inv_anti₀ r1 p2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ σ' hσ' hle
    have hσ1 : 1 < σ := hσ
    have hσ2 : 1 < σ' := hσ'
    exact le_of_tendsto_of_tendsto' (lim σ' (by simpa using hσ2)) (lim σ (by simpa using hσ1))
      fun T => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => (key v σ σ' hσ1 hle).2
  · intro σ hσ
    refine ge_of_tendsto' (lim σ (by simpa using hσ)) fun T => ?_
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ => (key v σ σ hσ le_rfl).1
  · intro s hs
    refine le_of_tendsto' (lim s (by linarith)) fun T => ?_
    have hb : ∀ v, ‖(dF (W (t v)) ((q v : ℂ) ^ (-s)))⁻¹‖
        ≤ Real.exp (2 * (N : ℝ) ^ 2 * q v ^ (-2 : ℝ)) := by
      intro v
      have nz : ‖(q v : ℂ) ^ (-s)‖ ≤ q v ^ (-2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (hq0 v)]
        exact Real.rpow_le_rpow_of_exponent_le (hq1 v) (by simpa using hs)
      have q2 : q v ^ (-2 : ℝ) ≤ 1 / 2 := by
        have e : q v ^ (-2 : ℝ) = ((q v) ^ 2)⁻¹ := by
          rw [Real.rpow_neg (hq0 v).le]
          norm_num
        rw [e, one_div]
        exact inv_anti₀ (by norm_num) (by nlinarith [hq v])
      have hc : (Multiset.card (W (t v)) : ℝ) ≤ (N : ℝ) ^ 2 := by
        have h1 : Multiset.card (W (t v)) ≤ N ^ 2 := by
          rw [W, card_tensor_multiset, Multiset.card_map, sq]
          exact Nat.mul_le_mul (ht v).1 (ht v).1
        exact_mod_cast h1
      refine (inv_bd _ (W_norm _ (ht1 v)) _ (nz.trans q2)).trans (Real.exp_le_exp.2 ?_)
      have hq2 : 0 ≤ q v ^ (-2 : ℝ) := (Real.rpow_pos_of_pos (hq0 v) _).le
      have : (Multiset.card (W (t v)) : ℝ) * ‖(q v : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ 2 * q v ^ (-2 : ℝ) :=
        mul_le_mul hc nz (norm_nonneg _) (by positivity)
      linarith
    calc ∏ v ∈ T, ‖(dF (W (t v)) ((q v : ℂ) ^ (-s)))⁻¹‖
        ≤ ∏ v ∈ T, Real.exp (2 * (N : ℝ) ^ 2 * q v ^ (-2 : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hb v
      _ = Real.exp (2 * (N : ℝ) ^ 2 * ∑ v ∈ T, q v ^ (-2 : ℝ)) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp (2 * (N : ℝ) ^ 2 * B) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hB T) (by positivity))

theorem two_le (F : Type) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    2 ≤ Ideal.absNorm v.asIdeal := by
  have a : Ideal.absNorm v.asIdeal ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot
  have b : Ideal.absNorm v.asIdeal ≠ 1 := by simpa [Ideal.absNorm_eq_one_iff] using v.isPrime.ne_top
  omega

theorem sq_sum (S : Finset ℕ) (hS : ∀ n ∈ S, 2 ≤ n) : ∑ n ∈ S, (((n : ℝ)) ^ 2)⁻¹ ≤ 1 := by
  have hsub : S ⊆ Finset.Ioc 1 (S.sup id + 1) := by
    intro n hn
    have h1 := hS n hn
    have h2 : n ≤ S.sup id := Finset.le_sup (f := id) hn
    simp only [Finset.mem_Ioc]
    omega
  have h1 : ∑ n ∈ S, (((n : ℝ)) ^ 2)⁻¹ ≤ ∑ n ∈ Finset.Ioc 1 (S.sup id + 1), (((n : ℝ)) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h2 := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := S.sup id + 1) one_ne_zero (by omega)
  have h3 : (0 : ℝ) ≤ (((S.sup id + 1 : ℕ) : ℝ))⁻¹ := by positivity
  simp only [Nat.cast_one, inv_one] at h2
  linarith

theorem zBP : InverseSquareNormSumBound := by
  intro F _ _ T
  obtain ⟨d, hdd⟩ : ∃ d : ℝ, d = ((Module.finrank ℚ F : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hdd]
  have hd : 0 ≤ d := by rw [hdd]; exact Nat.cast_nonneg _
  let nm := fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) =>
    Ideal.absNorm v.asIdeal
  have h1 : ∑ v ∈ T, (nm v : ℝ) ^ (-2 : ℝ) = ∑ n ∈ T.image nm, ∑ v ∈ T with nm v = n, (nm v : ℝ) ^ (-2 : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem nm hv) _).symm
  have h2 : ∀ n ∈ T.image nm, ∑ v ∈ T with nm v = n, (nm v : ℝ) ^ (-2 : ℝ) ≤ d * (((n : ℝ)) ^ 2)⁻¹ := by
    intro n _
    have e : ∑ v ∈ T with nm v = n, (nm v : ℝ) ^ (-2 : ℝ)
        = ∑ v ∈ T with nm v = n, (((n : ℝ)) ^ 2)⁻¹ := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [(Finset.mem_filter.1 hv).2, Real.rpow_neg (Nat.cast_nonneg n)]
      norm_num
    rw [e, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hdd]
    exact_mod_cast CyclicBaseChange.ZetaPlaceCount.card_le F n (T.filter fun v => nm v = n)
      fun v hv => (Finset.mem_filter.1 hv).2
  change ∑ v ∈ T, (nm v : ℝ) ^ (-2 : ℝ) ≤ d
  rw [h1]
  calc _ ≤ ∑ n ∈ T.image nm, d * (((n : ℝ)) ^ 2)⁻¹ := Finset.sum_le_sum h2
    _ = d * ∑ n ∈ T.image nm, (((n : ℝ)) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ d * 1 := mul_le_mul_of_nonneg_left (sq_sum _ fun n hn => by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hn
        exact two_le F v) hd
    _ = d := mul_one d

end EulerProductPowerSums
end CyclicBaseChange.L
end
end
section
noncomputable section
namespace CyclicBaseChange.L
theorem eul : Eul := EulerProductPowerSums.eulP
theorem zB : InverseSquareNormSumBound := EulerProductPowerSums.zBP
end CyclicBaseChange.L
end
end
