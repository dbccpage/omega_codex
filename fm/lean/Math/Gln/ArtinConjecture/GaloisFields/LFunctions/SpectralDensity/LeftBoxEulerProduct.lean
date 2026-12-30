import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.DirichletSeriesBounds
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGaloisProofs.EmptyConfigurationTerm ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem diffAt_prod {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} (u : Finset ι)
    (f : ι → E → ℂ) (x : E) (h : ∀ i ∈ u, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun y => ∏ i ∈ u, f i y) x := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {m : ℕ}

theorem diff_coord (a : Fin m) {h : ℂ → ℂ} {v : Fin m → ℂ} (hh : DifferentiableAt ℂ h (v a)) :
    DifferentiableAt ℂ (fun w : Fin m → ℂ => h (w a)) v :=
  hh.comp v (differentiableAt_apply a v)

theorem diff_lin (a b : Fin m) (c₁ c₂ : ℂ) {h : ℂ → ℂ} {v : Fin m → ℂ} (hh : DifferentiableAt ℂ h (c₁ * v a + c₂ * v b)) :
    DifferentiableAt ℂ (fun w : Fin m → ℂ => h (c₁ * w a + c₂ * w b)) v :=
  hh.comp v (((differentiableAt_apply a v).const_mul c₁).add ((differentiableAt_apply b v).const_mul c₂))

theorem PolynomiallyBoundedOnBox.bdd {lo hi : Fin m → ℝ} (f : (Fin m → ℂ) → ℂ) (C : ℝ) (hC : ∀ σ ∈ Icc lo hi, ∀ s, ‖f (ln σ s)‖ ≤ C) :
    PolynomiallyBoundedOnBox lo hi f := ⟨C, 0, le_refl _, fun σ hσ s => by simpa using hC σ hσ s⟩

theorem PolynomiallyBoundedOnBox.ite {lo hi : Fin m → ℝ} (P : Prop) [Decidable P] (f : (Fin m → ℂ) → ℂ) (hf : P → PolynomiallyBoundedOnBox lo hi f) :
    PolynomiallyBoundedOnBox lo hi fun v => if P then f v else 1 := by
  by_cases hP : P
  · simpa [hP] using hf hP
  · simpa [hP] using PolynomiallyBoundedOnBox.const (lo := lo) (hi := hi) (1 : ℂ)

theorem PolynomiallyBoundedOnBox.auxProperty {lo hi : Fin m → ℝ} (f : Fin m → Fin m → (Fin m → ℂ) → ℂ) (hf : ∀ a b, a < b → PolynomiallyBoundedOnBox lo hi (f a b)) :
    PolynomiallyBoundedOnBox lo hi fun v => pp fun a b => f a b v := by
  unfold pp
  exact PolynomiallyBoundedOnBox.prod _ _ fun a _ => PolynomiallyBoundedOnBox.prod _ _ fun b _ => PolynomiallyBoundedOnBox.ite _ _ (hf a b)

theorem le_pair (z w : ℂ) : ‖z‖ + ‖w‖ ≤ (1 + ‖z‖) * (1 + ‖w‖) := by
  nlinarith [norm_nonneg z, norm_nonneg w, mul_nonneg (norm_nonneg z) (norm_nonneg w)]

theorem PolynomiallyBoundedOnBox.dif {lo hi : Fin m → ℝ} {B : Base} (π : Fin m → B.Form) : PolynomiallyBoundedOnBox lo hi (Dif π) := by
  unfold Dif
  refine PolynomiallyBoundedOnBox.prod _ _ fun a _ => PolynomiallyBoundedOnBox.prod _ _ fun b _ => PolynomiallyBoundedOnBox.ite _ _ fun _ => ?_
  refine PolynomiallyBoundedOnBox.pair a b (fun z w => z - w) 1 1 (by norm_num) fun σ _ s => ?_
  rw [Real.rpow_one, one_mul]
  exact le_trans (norm_sub_le _ _) (le_pair _ _)

theorem PolynomiallyBoundedOnBox.coord_id {lo hi : Fin m → ℝ} (a : Fin m) : PolynomiallyBoundedOnBox lo hi fun v => v a :=
  PolynomiallyBoundedOnBox.coord a id 1 1 (by norm_num) fun σ _ s => by simp

theorem diff_dif {B : Base} (π : Fin m → B.Form) (v : Fin m → ℂ) : DifferentiableAt ℂ (Dif π) v := by
  unfold Dif
  refine diffAt_prod _ _ v fun a _ => diffAt_prod _ _ v fun b _ => ?_
  split
  · exact (differentiableAt_apply a v).sub (differentiableAt_apply b v)
  · exact differentiableAt_const _

theorem differentiableAt_pairProduct {f : Fin m → Fin m → (Fin m → ℂ) → ℂ} {v : Fin m → ℂ}
    (hf : ∀ a b, a < b → DifferentiableAt ℂ (f a b) v) : DifferentiableAt ℂ (fun w => pp fun a b => f a b w) v := by
  unfold pp
  refine diffAt_prod _ _ v fun a _ => diffAt_prod _ _ v fun b _ => ?_
  split
  · exact hf a b ‹_›
  · exact differentiableAt_const _

variable {B : Base}

def S0 (K θ : ℝ) : ℝ := ∑' p : B.P, K * (nm p : ℝ) ^ (-(1 + θ / 2))

theorem tsum_sh_le (hB : B.toPlaces.HasBoundedNormMultiplicity) {d : B.P → ℂ} {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ)
    (hd : ∀ p, ‖d p‖ ≤ K * (nm p : ℝ) ^ (-θ)) {u : ℂ} (hu : 1 - θ / 2 ≤ u.re) :
    (Summable fun p => ‖sh d u p‖) ∧ (∀ p, ‖sh d u p‖ ≤ K) ∧ ∑' p, ‖sh d u p‖ ≤ S0 (B := B) K θ := by
  have h := summable_norm_sh_and_norm_sh_le hB hK hd (x := 1 - θ / 2) (by linarith) hu
  have e : ∀ p : B.P, K * (nm p : ℝ) ^ (-(θ + (1 - θ / 2))) = K * (nm p : ℝ) ^ (-(1 + θ / 2)) := fun p => by
    congr 2; ring
  refine ⟨h.1, fun p => le_trans (h.2 p) ?_, ?_⟩
  · have := rpow_neg_le_one hB p (y := θ + (1 - θ / 2)) (by linarith); nlinarith
  · unfold S0
    refine h.1.tsum_le_tsum (fun p => by rw [← e]; exact h.2 p) ?_
    exact (ArtinGaloisProofs.A6Mono.summable_placeNorm_rpow_neg hB (1 + θ / 2) (by linarith)).mul_left K

theorem S0_nonneg {K : ℝ} (hK : 0 ≤ K) (θ : ℝ) : 0 ≤ S0 (B := B) K θ :=
  tsum_nonneg fun p => mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem norm_asaiProduct_shift_le_exp (hB : B.toPlaces.HasBoundedNormMultiplicity) (c : ℤˣ) {d : B.P → ℂ} {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ)
    (hd : ∀ p, ‖d p‖ ≤ K * (nm p : ℝ) ^ (-θ)) {u : ℂ} (hu : 1 - θ / 2 ≤ u.re) :
    ‖Apm c (sh d u)‖ ≤ Real.exp (S0 (B := B) K θ + K * S0 (B := B) K θ) := by
  obtain ⟨h1, h2, h3⟩ := tsum_sh_le hB hK hθ hd hu
  refine le_trans (norm_asaiProduct_le_exp_tsum hB c _ K h1 h2) (Real.exp_le_exp.2 ?_)
  nlinarith

theorem sh_inv_le (hB : B.toPlaces.HasBoundedNormMultiplicity) (c : ℤˣ) {d : B.P → ℂ} {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ)
    (hd : ∀ p, ‖d p‖ ≤ K * (nm p : ℝ) ^ (-θ)) {u : ℂ} (hu : 1 - θ / 2 ≤ u.re) :
    ‖(Apm c (sh d u))⁻¹‖ ≤ Real.exp (S0 (B := B) K θ + K * S0 (B := B) K θ) := by
  obtain ⟨h1, h2, h3⟩ := tsum_sh_le hB hK hθ hd hu
  refine le_trans (norm_inv_asaiProduct_le_exp_tsum hB c _ K h1 h2) (Real.exp_le_exp.2 ?_)
  nlinarith

theorem norm_exp_pairing_le (hB : B.toPlaces.HasBoundedNormMultiplicity) {x y : B.P → ℂ} {K : ℝ} (hx : Summable fun p => ‖x p‖) (hy : ∀ p, ‖y p‖ ≤ K)
    {S : ℝ} (hS : ∑' p, ‖x p‖ ≤ S) (hK : 0 ≤ K) : ‖exp (pr x y)‖ ≤ Real.exp (K * S) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 (le_trans (Complex.re_le_norm _) ?_)
  have hsP : Summable fun p => ‖x p * y (bar p)‖ :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hy _) (norm_nonneg _))
      (hx.mul_right K)
  unfold pr
  refine le_trans (norm_tsum_le_tsum_norm hsP) (le_trans (hsP.tsum_le_tsum (f := fun p => ‖x p * y (bar p)‖)
    (g := fun p => K * ‖x p‖) (fun p => ?_) (hx.mul_left K)) ?_)
  · rw [norm_mul, mul_comm K]; exact mul_le_mul_of_nonneg_left (hy _) (norm_nonneg _)
  · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hS hK

variable (W : TowerWithFamilies B) (π : Fin m → B.Form)

theorem openReg (c : ℝ) : IsOpen {v : Fin m → ℂ | ∀ a, (v a).re < c} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun a => isOpen_lt (Complex.continuous_re.comp (continuous_apply a)) continuous_const

theorem continuous_verticalLine₃ (σ : Fin m → ℝ) : Continuous (ln σ) := by
  unfold ln; exact continuous_pi fun k => by fun_prop

theorem re_verticalLine (σ s : Fin m → ℝ) (a : Fin m) : (ln σ s a).re = σ a := by simp [ln]

theorem box_P0 (hB : B.toPlaces.HasBoundedNormMultiplicity) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hd' : ∀ a p, ‖W.dat (B.star (π a)) p‖ ≤ K * (nm p : ℝ) ^ (-θ))
    (hstar : ∀ a, W.dat (B.star (π a)) = st (W.dat (π a)))
    (hDE : ∀ a b, IsEntireRankinSelbergExtension W (B.star (π a)) (π b) (DEz W (B.star (π a)) (π b)))
    (γ : Fin m → ℂ → ℂ) (hγd : ∀ a z, -3 < z.re → z.re < -1 + θ / 2 → DifferentiableAt ℂ (γ a) z)
    (Cγ Nγ : ℝ) (hNγ : 0 ≤ Nγ) (hγb : ∀ a z, -2 ≤ z.re → z.re ≤ -1 → ‖γ a z‖ ≤ Cγ * (1 + ‖z‖) ^ Nγ) :
    Box (P0 W π γ) (fun _ => -2) (fun _ => -1) := by
  set Q : (Fin m → ℂ) → ℂ := fun v => exp (∑ a, v a ^ 2) * P1 W π γ v with hQ
  have hEq : ∀ v : Fin m → ℂ, (∀ a, (v a).re ≤ -1 + θ / 2) → P0 W π γ v = Q v := fun v hv =>
    P0_eq hB hK hθ hθ1 hd' hstar hDE γ v hv
  have hU : ∀ v : Fin m → ℂ, (∀ a, -3 < (v a).re ∧ (v a).re < -1 + θ / 2) → DifferentiableAt ℂ Q v := by
    intro v hv
    refine DifferentiableAt.mul ?_ ?_
    · exact (DifferentiableAt.fun_sum fun a _ => (differentiableAt_apply a v).pow 2).cexp
    unfold P1
    refine DifferentiableAt.mul (DifferentiableAt.mul (DifferentiableAt.mul (differentiableAt_const _) ?_) ?_) (diff_dif π v)
    · refine diffAt_prod _ _ v fun a _ => diff_coord a (h := fun z => z * γ a z * DualAsaiPlusFactor W π a z) ?_
      refine (differentiableAt_id.mul (hγd a (v a) (hv a).1 (hv a).2)).mul ?_
      have := differentiableAt_asaiProduct_shift hB 1 hK hθ (hd' a) (z₀ := -v a) (by simp; linarith [(hv a).2])
      exact this.comp (v a) differentiableAt_id.neg
    · refine differentiableAt_pairProduct fun a b _ => ?_
      refine ((differentiableAt_apply a v).add (differentiableAt_apply b v)).mul ?_
      unfold cross
      have hz : -v a - v b ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith [(hv a).2, (hv b).2]
      have hlin : DifferentiableAt ℂ (fun w : Fin m → ℂ => -w a - w b) v :=
        (differentiableAt_apply a v).neg.sub (differentiableAt_apply b v)
      refine DifferentiableAt.comp (g := fun z => DEz W (B.star (π a)) (π b) z / ee (B.star (π a)) (π b) z) v ?_ hlin
      refine DifferentiableAt.div (hDE a b).1.differentiableAt ?_ ?_
      · unfold ee; split
        · exact differentiableAt_id
        · exact differentiableAt_const _
      · unfold ee; split
        · exact hz
        · exact one_ne_zero
  have hPB : PolynomiallyBoundedOnBox (fun _ => -2) (fun _ => -1) (P1 W π γ) := by
    have hprod : PolynomiallyBoundedOnBox (fun _ => -2) (fun _ => -1) fun v => ∏ a, v a * γ a (v a) * DualAsaiPlusFactor W π a (v a) := by
      refine PolynomiallyBoundedOnBox.prod _ _ fun a _ => PolynomiallyBoundedOnBox.coord a (fun z => z * γ a z * DualAsaiPlusFactor W π a z)
        (Cγ * Real.exp (S0 (B := B) K θ + K * S0 (B := B) K θ)) (Nγ + 1) (by linarith) fun σ hσ s => ?_
      set z := ln σ s a
      have hre : z.re = σ a := re_verticalLine σ s a
      have h1 : -2 ≤ z.re := by rw [hre]; exact hσ.1 a
      have h2 : z.re ≤ -1 := by rw [hre]; exact hσ.2 a
      have hg := hγb a z h1 h2
      have hA := norm_asaiProduct_shift_le_exp hB 1 hK hθ (hd' a) (u := -z) (by simp; linarith)
      have hC0 : 0 ≤ Cγ := by
        have : 0 < (1 + ‖z‖) ^ Nγ := Real.rpow_pos_of_pos (by positivity) _
        nlinarith [norm_nonneg (γ a z)]
      show ‖z * γ a z * Apm 1 (sh (W.dat (B.star (π a))) (-z))‖ ≤ _
      rw [norm_mul, norm_mul, Real.rpow_add (by positivity), Real.rpow_one]
      have hz1 : ‖z‖ ≤ 1 + ‖z‖ := by linarith
      calc ‖z‖ * ‖γ a z‖ * ‖Apm 1 (sh (W.dat (B.star (π a))) (-z))‖
          ≤ (1 + ‖z‖) * (Cγ * (1 + ‖z‖) ^ Nγ) * Real.exp (S0 (B := B) K θ + K * S0 (B := B) K θ) := by
            gcongr
        _ = _ := by ring
    have hpp : PolynomiallyBoundedOnBox (fun _ => -2) (fun _ => -1) fun v => pp fun a b => (v a + v b) * cross W π a b v := by
      refine PolynomiallyBoundedOnBox.auxProperty _ fun a b _ => ?_
      refine PolynomiallyBoundedOnBox.pair a b (fun z w => (z + w) * (DEz W (B.star (π a)) (π b) (-z - w) / ee (B.star (π a)) (π b) (-z - w)))
        (Real.exp (K * S0 (B := B) K θ)) 1 (by norm_num) fun σ hσ s => ?_
      have hra : (ln σ s a).re ≤ -1 := by rw [re_verticalLine]; exact hσ.2 a
      have hrb : (ln σ s b).re ≤ -1 := by rw [re_verticalLine]; exact hσ.2 b
      have hz : 0 < (-ln σ s a - ln σ s b).re := by simp; linarith
      show ‖(ln σ s a + ln σ s b) * cross W π a b (ln σ s)‖ ≤ _
      rw [cross_eq W π hB hstar hDE a b _ hz, norm_mul, Real.rpow_one]
      obtain ⟨x1, -, x3⟩ := tsum_sh_le hB hK hθ (hd' a) (u := -ln σ s a) (by simp; linarith)
      obtain ⟨-, y2, -⟩ := tsum_sh_le hB hK hθ (hd' b) (u := -ln σ s b) (by simp; linarith)
      have he := norm_exp_pairing_le hB x1 y2 x3 hK
      calc ‖ln σ s a + ln σ s b‖ * ‖exp (pr (sh (W.dat (B.star (π a))) (-ln σ s a)) (sh (W.dat (B.star (π b))) (-ln σ s b)))‖
          ≤ ((1 + ‖ln σ s a‖) * (1 + ‖ln σ s b‖)) * Real.exp (K * S0 (B := B) K θ) :=
            mul_le_mul (le_trans (norm_add_le _ _) (le_pair _ _)) he (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have := (((PolynomiallyBoundedOnBox.const (2 ^ m : ℂ)).mul hprod).mul hpp).mul (PolynomiallyBoundedOnBox.dif (lo := fun _ => (-2 : ℝ)) (hi := fun _ => -1) π)
    exact this
  obtain ⟨CB, hCB⟩ := hPB.gauss
  have hin : ∀ σ ∈ Icc (fun _ : Fin m => (-2 : ℝ)) (fun _ => -1), ∀ s (a : Fin m), (ln σ s a).re ≤ -1 + θ / 2 :=
    fun σ hσ s a => by rw [re_verticalLine]; linarith [hσ.2 a]
  refine ⟨fun σ hσ _ => ?_, fun q hq k _ => ?_, ⟨CB, fun σ hσ s => ?_⟩⟩
  · have e : (fun s => P0 W π γ (ln σ s)) = fun s => Q (ln σ s) := funext fun s => hEq _ (hin σ hσ s)
    rw [e]
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun s => ?_)
    refine (hU _ fun a => ⟨?_, ?_⟩).continuousAt.comp (continuous_verticalLine₃ σ).continuousAt
    · rw [re_verticalLine]; linarith [hσ.1 a]
    · rw [re_verticalLine]; linarith [hσ.2 a]
  · refine differentiableAt_update ?_ k
    have hq' : ∀ a, -2 ≤ (q a).re ∧ (q a).re ≤ -1 := fun a => ⟨hq.1 a, hq.2 a⟩
    refine (hU q fun a => ⟨by linarith [(hq' a).1], by linarith [(hq' a).2]⟩).congr_of_eventuallyEq ?_
    refine Filter.eventuallyEq_of_mem ((openReg (-1 + θ / 2)).mem_nhds fun a => by linarith [(hq' a).2]) ?_
    intro v hv
    exact hEq v fun a => (hv a).le
  · rw [hEq _ (hin σ hσ s)]
    exact hCB σ hσ s

end ArtinGaloisProofs.a12_s4
