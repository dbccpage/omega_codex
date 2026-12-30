import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.IntegrandFactors
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FactorAbsoluteConvergence
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

def PairingSummableBounded {B : Places} (u v : B.P → ℂ) (b : ℝ) : Prop := Summable (fun p => u p * v (bar p)) ∧ ‖pr u v‖ ≤ b

lemma pairingSummableBounded_zero_right {B : Places} (u : B.P → ℂ) : PairingSummableBounded u 0 0 ∧ pr u 0 = 0 := by
  simp [PairingSummableBounded, pr]

lemma pairingSummableBounded_zero_left {B : Places} (v : B.P → ℂ) : PairingSummableBounded 0 v 0 ∧ pr 0 v = 0 := by
  simp [PairingSummableBounded, pr]

lemma pairingSummableBounded_add_right {B : Places} {u v v' : B.P → ℂ} {b b' : ℝ} (h : PairingSummableBounded u v b) (h' : PairingSummableBounded u v' b') :
    PairingSummableBounded u (v + v') (b + b') ∧ pr u (v + v') = pr u v + pr u v' := by
  have e : pr u (v + v') = pr u v + pr u v' := by
    simp only [pr, Pi.add_apply, mul_add]
    exact h.1.tsum_add h'.1
  refine ⟨⟨?_, ?_⟩, e⟩
  · simp only [Pi.add_apply, mul_add]
    exact h.1.add h'.1
  · rw [e]
    exact (norm_add_le _ _).trans (add_le_add h.2 h'.2)

lemma pairingSummableBounded_sub_right {B : Places} {u v v' : B.P → ℂ} {b b' : ℝ} (h : PairingSummableBounded u v b) (h' : PairingSummableBounded u v' b') :
    PairingSummableBounded u (v - v') (b + b') ∧ pr u (v - v') = pr u v - pr u v' := by
  have e : pr u (v - v') = pr u v - pr u v' := by
    simp only [pr, Pi.sub_apply, mul_sub]
    exact h.1.tsum_sub h'.1
  refine ⟨⟨?_, ?_⟩, e⟩
  · simp only [Pi.sub_apply, mul_sub]
    exact h.1.sub h'.1
  · rw [e]
    exact (norm_sub_le _ _).trans (add_le_add h.2 h'.2)

lemma pairingSummableBounded_add_left {B : Places} {u u' v : B.P → ℂ} {b b' : ℝ} (h : PairingSummableBounded u v b) (h' : PairingSummableBounded u' v b') :
    PairingSummableBounded (u + u') v (b + b') ∧ pr (u + u') v = pr u v + pr u' v := by
  have e : pr (u + u') v = pr u v + pr u' v := by
    simp only [pr, Pi.add_apply, add_mul]
    exact h.1.tsum_add h'.1
  refine ⟨⟨?_, ?_⟩, e⟩
  · simp only [Pi.add_apply, add_mul]
    exact h.1.add h'.1
  · rw [e]
    exact (norm_add_le _ _).trans (add_le_add h.2 h'.2)

lemma pairingSummableBounded_sub_left {B : Places} {u u' v : B.P → ℂ} {b b' : ℝ} (h : PairingSummableBounded u v b) (h' : PairingSummableBounded u' v b') :
    PairingSummableBounded (u - u') v (b + b') ∧ pr (u - u') v = pr u v - pr u' v := by
  have e : pr (u - u') v = pr u v - pr u' v := by
    simp only [pr, Pi.sub_apply, sub_mul]
    exact h.1.tsum_sub h'.1
  refine ⟨⟨?_, ?_⟩, e⟩
  · simp only [Pi.sub_apply, sub_mul]
    exact h.1.sub h'.1
  · rw [e]
    exact (norm_sub_le _ _).trans (add_le_add h.2 h'.2)

section basic
variable {B : Places} (M : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.HasBoundedNormMultiplicity)
include M hB

lemma norm_bar_eq_norm (p : B.P) : nm (bar p) = nm p := ((M B hB).1 p).2.1
lemma place_bar_eq_place (p : B.P) : pl (bar p) = pl p := ((M B hB).1 p).2.2.1
lemma bar_bar' (p : B.P) : bar (bar p) = p := ((M B hB).1 p).1
lemma two_le_nm₂ (p : B.P) : (2 : ℝ) ≤ (nm p : ℝ) := by exact_mod_cast ((M B hB).1 p).2.2.2
lemma cast_nm_ne_zero (p : B.P) : (nm p : ℂ) ≠ 0 := by
  have h := ((M B hB).1 p).2.2.2
  exact_mod_cast (show nm p ≠ 0 by omega)
lemma pairing_comm_data (u v : B.P → ℂ) : pr u v = pr v u := (M B hB).2.2.2.2.2.1 u v

lemma norm_sh (u : B.P → ℂ) (z : ℂ) (p : B.P) : ‖sh u z p‖ = ‖u p‖ * (nm p : ℝ) ^ (-z.re) := by
  have h := ((M B hB).1 p).2.2.2
  simp only [sh, norm_mul, Complex.norm_natCast_cpow_of_pos (show 0 < nm p by omega), Complex.neg_re]

lemma sh_sh (u : B.P → ℂ) (w z : ℂ) : sh (sh u w) z = sh u (z + w) := by
  funext p
  simp only [sh, mul_assoc, ← Complex.cpow_add _ _ (cast_nm_ne_zero M hB p)]
  ring_nf

lemma sh_bar (u : B.P → ℂ) (z : ℂ) (p : B.P) : sh u z (bar p) = u (bar p) * (nm p : ℂ) ^ (-z) := by
  simp only [sh, norm_bar_eq_norm M hB]

lemma term_split (u v : B.P → ℂ) (z₁ z₂ : ℂ) (p : B.P) :
    sh u z₁ p * sh v z₂ (bar p) = u p * v (bar p) * (nm p : ℂ) ^ (-(z₁ + z₂)) := by
  rw [sh_bar M hB, neg_add, Complex.cpow_add _ _ (cast_nm_ne_zero M hB p)]
  simp only [sh]
  ring

lemma pairing_shift_shift_eq_of_add_eq (u v : B.P → ℂ) {z₁ z₂ z₁' z₂' : ℂ} (h : z₁ + z₂ = z₁' + z₂') :
    pr (sh u z₁) (sh v z₂) = pr (sh u z₁') (sh v z₂') := by
  simp only [pr, term_split M hB, h]

omit M hB in
lemma sh_zero (u : B.P → ℂ) : sh u 0 = u := by
  funext p
  simp [sh]

lemma pairingSummableBounded_shift (u v : B.P → ℂ) (z₁ z₂ w₁ w₂ : ℂ) (η b : ℝ) (hb : 0 ≤ b) (hz : z₁ + z₂ = w₁ + w₂)
    (hw₁ : η ≤ w₁.re) (hw₂ : η ≤ w₂.re)
    (hu : Summable (fun p => ‖sh u (η : ℂ) p‖ ^ 2) ∧ nsq (sh u (η : ℂ)) ≤ b)
    (hv : Summable (fun p => ‖sh v (η : ℂ) p‖ ^ 2) ∧ nsq (sh v (η : ℂ)) ≤ b) :
    PairingSummableBounded (sh u z₁) (sh v z₂) b := by
  have key : ∀ (a : B.P → ℂ) (w : ℂ), η ≤ w.re →
      Summable (fun p => ‖sh a (η : ℂ) p‖ ^ 2) → nsq (sh a (η : ℂ)) ≤ b →
      Summable (fun p => ‖sh a w p‖ ^ 2) ∧ nsq (sh a w) ≤ b := by
    intro a w hw hs hn
    have hle : ∀ p, ‖sh a w p‖ ^ 2 ≤ ‖sh a (η : ℂ) p‖ ^ 2 := by
      intro p
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_sh M hB, norm_sh M hB, Complex.ofReal_re]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [two_le_nm₂ M hB p]) (by linarith)
    have hs' : Summable fun p => ‖sh a w p‖ ^ 2 := Summable.of_nonneg_of_le (fun p => by positivity) hle hs
    exact ⟨hs', le_trans (hs'.tsum_le_tsum hle hs) hn⟩
  obtain ⟨hs1, hn1⟩ := key u w₁ hw₁ hu.1 hu.2
  obtain ⟨hs2, hn2⟩ := key v w₂ hw₂ hv.1 hv.2
  obtain ⟨hsum, hbd⟩ := (M B hB).2.2.2.2.2.2.1 _ _ hs1 hs2
  constructor
  · have h1 := hsum.of_norm
    simp only [term_split M hB] at h1 ⊢
    rw [hz]
    exact h1
  · rw [pairing_shift_shift_eq_of_add_eq M hB u v hz]
    have h2 : nsq (sh u w₁) * nsq (sh v w₂) ≤ b * b :=
      mul_le_mul hn1 hn2 (tsum_nonneg fun p => by positivity) hb
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hb (two_ne_zero)).1 (by nlinarith [hbd, h2])

end basic

section world
variable {B : Base} {c : Consts} {W : TowerWithFamilies B} (M : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c)
include hW

lemma pool_star {i : W.Fam} {π : B.Form} (h : W.Pool c i π) : W.Pool c i (B.star π) := by
  obtain ⟨-, h1, h2, -⟩ := hW.a4.star π
  exact ⟨by rw [h1]; exact h.1, by rw [h2]; exact h.2⟩

include M

lemma st_dat (π : B.Form) : st (W.dat π) = W.dat (B.star π) := by
  funext p
  simp only [TowerWithFamilies.dat, st, off, (hW.a4.star π).2.2.2, place_bar_eq_place M hW.pl]
  split_ifs <;> simp

lemma DL_eq_D_shift_star {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) {z : ℂ} (hz : 0 < z.re) :
    W.DL π π' z = D (sh (W.dat π) z) (W.dat (B.star π')) := by
  rw [hW.a4.eq π π' h h' z hz, st_dat M hW]

omit M in
lemma dat_small {δ : ℝ} (hδ : 0 < δ) : ∃ T₀ : ℝ, ∀ i, T₀ ≤ W.T i → 4 ≤ W.𝓛 i ∧ ∀ π, W.Pool c i π →
    ∀ x : ℝ, W.ι i / 4 ≤ x → Summable (fun p => ‖sh (W.dat π) (x : ℂ) p‖ ^ 2) ∧
      nsq (sh (W.dat π) (x : ℂ)) ≤ δ * W.𝓛 i := by
  obtain ⟨T₁, h⟩ := hW.a4.b43 c.C₁ δ hδ
  refine ⟨max T₁ (Real.exp 4), fun i hi => ?_⟩
  have hT : Real.exp 4 ≤ W.T i := le_trans (le_max_right _ _) hi
  have hL : 4 ≤ W.𝓛 i := by
    have := Real.log_le_log (Real.exp_pos 4) hT
    rwa [Real.log_exp] at this
  refine ⟨hL, fun π hπ x hx => ?_⟩
  have hι : 0 < W.ι i := div_pos one_pos (by linarith)
  refine ⟨hW.a4.summ π hπ.1 x (by linarith), ?_⟩
  refine (h _ (le_trans (le_max_left _ _) hi) x ?_).2 π hπ.1 hπ.2
  refine le_trans ?_ hx
  have e : W.ι i / 4 = 1 / (4 * W.𝓛 i) := by
    unfold TowerWithFamilies.ι
    field_simp
  rw [e]
  change W.𝓛 i ^ (-10 : ℝ) ≤ 1 / (4 * W.𝓛 i)
  rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity : (0 : ℝ) ≤ W.𝓛 i),
    Real.rpow_natCast, one_div]
  refine inv_anti₀ (by linarith) ?_
  have h2 : W.𝓛 i ^ 2 ≤ W.𝓛 i ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  change 4 * W.𝓛 i ≤ W.𝓛 i ^ 10
  nlinarith

end world
end ArtinGaloisProofs.FactorAbsoluteConvergence
