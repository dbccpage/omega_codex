import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open Filter Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Triv
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

variable {B : Places}

def Bd (w : (B.P →₀ ℕ) → ℝ) (F : MvPowerSeries B.P ℂ) (A : ℝ) : Prop :=
  ∀ s : Finset (B.P →₀ ℕ), ∑ μ ∈ s, w μ * ‖MvPowerSeries.coeff μ F‖ ≤ A

theorem Bd.mul {w : (B.P →₀ ℕ) → ℝ} (hm : ∀ μ ν, w (μ + ν) = w μ * w ν) (h0 : ∀ μ, 0 ≤ w μ)
    {F G : MvPowerSeries B.P ℂ} {A A' : ℝ} (hF : Bd w F A) (hG : Bd w G A') : Bd w (F * G) (A * A') := by
  intro s
  let f := fun μ => w μ * ‖MvPowerSeries.coeff μ F‖
  let g := fun μ => w μ * ‖MvPowerSeries.coeff μ G‖
  have hf : ∀ μ, 0 ≤ f μ := fun μ => mul_nonneg (h0 _) (norm_nonneg _)
  have hg : ∀ μ, 0 ≤ g μ := fun μ => mul_nonneg (h0 _) (norm_nonneg _)
  let U := s.biUnion fun μ => Finset.HasAntidiagonal.antidiagonal μ
  calc ∑ μ ∈ s, w μ * ‖MvPowerSeries.coeff μ (F * G)‖
      ≤ ∑ μ ∈ s, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ, f x.1 * g x.2 := by
        apply Finset.sum_le_sum; intro μ _
        rw [MvPowerSeries.coeff_mul]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (h0 μ)).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [norm_mul, ← hx, hm]; simp only [f, g]; ring
    _ = ∑ x ∈ U, f x.1 * g x.2 := by
        rw [Finset.sum_biUnion]
        intro μ _ ν _ hne
        simp only [Function.onFun, Finset.disjoint_left, Finset.HasAntidiagonal.mem_antidiagonal]
        intro x h1 h2; exact hne (h1.symm.trans h2)
    _ ≤ ∑ x ∈ (U.image Prod.fst) ×ˢ (U.image Prod.snd), f x.1 * g x.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => mul_nonneg (hf _) (hg _)
        intro x hx; exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
    _ ≤ A * A' := by
        rw [Finset.sum_product, ← Finset.sum_mul_sum]
        exact mul_le_mul (hF _) (hG _) (Finset.sum_nonneg fun μ _ => hg μ)
          (le_trans (by simp) (hF ∅))

theorem Bd.pow {w : (B.P →₀ ℕ) → ℝ} (hm : ∀ μ ν, w (μ + ν) = w μ * w ν) (h0 : ∀ μ, 0 ≤ w μ) (h1 : w 0 = 1)
    {F : MvPowerSeries B.P ℂ} {A : ℝ} (hF : Bd w F A) : ∀ k : ℕ, Bd w (F ^ k) (A ^ k)
  | 0 => by
    intro s
    simp only [pow_zero, MvPowerSeries.coeff_one, apply_ite, norm_one, norm_zero, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    split <;> simp [h1]
  | k + 1 => by
    rw [pow_succ, pow_succ]; exact (Bd.pow hm h0 h1 hF k).mul hm h0 hF

theorem Bd.exp {w : (B.P →₀ ℕ) → ℝ} (hm : ∀ μ ν, w (μ + ν) = w μ * w ν) (h0 : ∀ μ, 0 ≤ w μ) (h1 : w 0 = 1)
    {L : MvPowerSeries B.P ℂ} {A : ℝ} (hL : Bd w L A) : Bd w (powerSeriesExp L) (Real.exp A) := by
  intro s
  have hA : 0 ≤ A := le_trans (by simp) (hL ∅)
  let n := s.sup fun μ => μ.sum fun _ k => k
  calc ∑ μ ∈ s, w μ * ‖MvPowerSeries.coeff μ (powerSeriesExp L)‖
      ≤ ∑ μ ∈ s, ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * (w μ * ‖MvPowerSeries.coeff μ (L ^ k)‖) := by
        apply Finset.sum_le_sum; intro μ hμ
        have e : MvPowerSeries.coeff μ (powerSeriesExp L) = ∑ k ∈ Finset.range (μ.sum (fun _ k => k) + 1),
          ((k.factorial : ℂ)⁻¹) • MvPowerSeries.coeff μ (L ^ k) := rfl
        rw [e]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (h0 μ)).trans ?_
        rw [Finset.mul_sum]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_) fun k _ _ => ?_)
        · rw [norm_smul, norm_inv, Complex.norm_natCast]; ring
        · exact Nat.add_le_add_right (Finset.le_sup (f := fun μ : B.P →₀ ℕ => μ.sum fun _ k => k) hμ) 1
        · have := h0 μ; positivity
    _ = ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * ∑ μ ∈ s, w μ * ‖MvPowerSeries.coeff μ (L ^ k)‖ := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (n + 1), A ^ k / k.factorial := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left ((hL.pow hm h0 h1 k) s) (by positivity)
    _ ≤ Real.exp A := Real.sum_le_exp_of_nonneg hA _

theorem bd_shape (w : (B.P →₀ ℕ) → ℝ) (h0 : ∀ μ, 0 ≤ w μ) (e : B.P → (B.P →₀ ℕ)) (c : B.P → ℝ)
    (hc : ∀ p, 0 ≤ c p) (hs : Summable fun p => w (e p) * c p) (s : Finset (B.P →₀ ℕ)) :
    ∑ μ ∈ s, w μ * ∑ p ∈ μ.support, (if μ = e p then c p else 0) ≤ ∑' p, w (e p) * c p := by
  let U := s.biUnion fun μ => μ.support
  calc _ ≤ ∑ μ ∈ s, ∑ p ∈ U, (if μ = e p then w (e p) * c p else 0) := by
        refine Finset.sum_le_sum fun μ hμ => ?_
        rw [Finset.mul_sum]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem (fun μ => μ.support) hμ) fun p _ _ => ?_)
        · split
          · next h => rw [← h]
          · simp
        · split
          · exact mul_nonneg (h0 _) (hc _)
          · exact le_rfl
    _ ≤ ∑ p ∈ U, w (e p) * c p := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [Finset.sum_ite_eq']
        split
        · exact le_rfl
        · exact mul_nonneg (h0 _) (hc _)
    _ ≤ _ := hs.sum_le_tsum _ fun p _ => mul_nonneg (h0 _) (hc _)

theorem triv (hM : ArtinGalois.MeanValueSeriesProperties.Mono) : ArtinGalois.MeanValueSeriesProperties.Triv := by
  intro B hB M x ε hx hε
  obtain ⟨hbar, -, hsum, hlen, hsh, -, -, hexp⟩ := hM B hB
  set z : ℝ := 1 + x + ε with hz
  set m : ℝ := |M|
  have hm0 : 0 ≤ m := abs_nonneg M
  have hS := hsum (1 + ε) (by linarith)
  set S := ∑' p : B.P, (nm p : ℝ) ^ (-(1 + ε))
  refine ⟨Real.exp (m * m * S + 1 / 2 * (m * m * S)) + Real.exp (m * S), ?_⟩
  intro l a Y s hY hla hs
  set b : B.P → ℂ := sh a (z : ℂ) with hbdef
  have hn : ∀ p : B.P, (1 : ℝ) ≤ nm p := fun p => by exact_mod_cast le_trans one_le_two (hbar p).2.2.2
  have hnr : ∀ p : B.P, (nm p : ℝ) ^ (-(1 + ε)) ≤ 1 := fun p =>
    Real.rpow_le_one_of_one_le_of_nonpos (hn p) (by linarith)
  have hb : ∀ p, ‖b p‖ ≤ m * (nm p : ℝ) ^ (-(1 + ε)) := fun p => by
    have hp : (0 : ℝ) < nm p := by linarith [hn p]
    have e : ((nm p : ℂ)) = ((nm p : ℝ) : ℂ) := by norm_cast
    simp only [hbdef, sh, norm_mul]
    rw [e, Complex.norm_cpow_eq_rpow_re_of_pos hp]
    calc ‖a p‖ * (nm p : ℝ) ^ (-(z : ℂ)).re ≤ m * (nm p : ℝ) ^ x * (nm p : ℝ) ^ (-(z : ℂ)).re :=
          mul_le_mul_of_nonneg_right ((hla p).2.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)))
            (by positivity)
      _ = m * (nm p : ℝ) ^ (-(1 + ε)) := by
          rw [mul_assoc, ← Real.rpow_add hp]; congr 2; simp [hz]; ring
  have hl : ∀ p, ‖l p‖ ≤ m := fun p => (hla p).1.trans (le_abs_self M)
  let w := fun μ : B.P →₀ ℕ => ‖mono b μ‖
  have hwm : ∀ μ ν, w (μ + ν) = w μ * w ν := fun μ ν => by simp only [w, (hlen μ ν).2.2 b, norm_mul]
  have hw0 : ∀ μ, 0 ≤ w μ := fun μ => norm_nonneg _
  have hw1 : w 0 = 1 := by simp [w, mono]
  have hws : ∀ p, w (Finsupp.single p 1) = ‖b p‖ := fun p => by
    simp [w, mono, Finsupp.prod_single_index]
  have h1 : Bd w (lin l) (m * m * S) := by
    have hle : ∀ p, w (Finsupp.single p 1) * ‖l p‖ ≤ m * m * (nm p : ℝ) ^ (-(1 + ε)) := fun p => by
      rw [hws]
      calc ‖b p‖ * ‖l p‖ ≤ (m * (nm p : ℝ) ^ (-(1 + ε))) * m :=
            mul_le_mul (hb p) (hl p) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hs' : Summable fun p => w (Finsupp.single p 1) * ‖l p‖ :=
      (hS.mul_left (m * m)).of_nonneg_of_le (fun p => by positivity) hle
    intro t
    refine le_trans (Finset.sum_le_sum fun μ _ => ?_)
      ((bd_shape w hw0 (fun p => Finsupp.single p 1) (fun p => ‖l p‖) (fun p => norm_nonneg _) hs' t).trans
        ((hs'.tsum_le_tsum hle (hS.mul_left _)).trans_eq tsum_mul_left))
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))) (hw0 μ)
    split <;> simp
  have h2 : Bd w (quad (B := B) (R := ℂ)) (m * m * S) := by
    let e := fun p : B.P => Finsupp.single p 1 + Finsupp.single (bar p) 1
    have hle : ∀ p, w (e p) * 1 ≤ m * m * (nm p : ℝ) ^ (-(1 + ε)) := fun p => by
      simp only [e, hwm, hws, mul_one]
      calc ‖b p‖ * ‖b (bar p)‖ ≤ (m * (nm p : ℝ) ^ (-(1 + ε))) * (m * 1) :=
            mul_le_mul (hb p) ((hb _).trans (mul_le_mul_of_nonneg_left (hnr _) hm0)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hs' : Summable fun p => w (e p) * (1 : ℝ) :=
      (hS.mul_left (m * m)).of_nonneg_of_le (fun p => by positivity) hle
    intro t
    refine le_trans (Finset.sum_le_sum fun μ _ => ?_)
      ((bd_shape w hw0 e (fun _ => 1) (fun _ => zero_le_one) hs' t).trans
        ((hs'.tsum_le_tsum hle (hS.mul_left _)).trans_eq tsum_mul_left))
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))) (hw0 μ)
    split <;> simp
  have hV : Bd w (QuadraticExpSeries l) (Real.exp (m * m * S + 1 / 2 * (m * m * S))) := by
    refine Bd.exp hwm hw0 hw1 fun t => ?_
    calc _ ≤ ∑ μ ∈ t, (w μ * ‖MvPowerSeries.coeff μ (lin l)‖ + 1 / 2 * (w μ * ‖MvPowerSeries.coeff μ (quad (B := B) (R := ℂ))‖)) := by
          refine Finset.sum_le_sum fun μ _ => ?_
          refine (mul_le_mul_of_nonneg_left (le_of_eq_of_le (by rw [map_sub]) (norm_sub_le _ _)) (hw0 μ)).trans_eq ?_
          rw [map_smul, norm_smul]; norm_num; ring
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; gcongr
          exacts [h1 t, h2 t]
  have hY0 : 0 < Y := by linarith
  have key : ∀ μ ∈ s, ‖mono a μ‖ ≤ Y ^ z * w μ := fun μ hμ => by
    have hl1 : (1 : ℝ) ≤ len μ := by exact_mod_cast (hlen μ μ).2.1
    have hp : (0 : ℝ) < len μ := by linarith
    have e : ((len μ : ℂ)) = ((len μ : ℝ) : ℂ) := by norm_cast
    simp only [w, hbdef, hsh μ a (z : ℂ), norm_mul]
    rw [e, Complex.norm_cpow_eq_rpow_re_of_pos hp]
    have h : (len μ : ℝ) ^ z ≤ Y ^ z := Real.rpow_le_rpow hp.le (hs μ hμ) (by positivity)
    have hr : (-(z : ℂ)).re = -z := by simp
    rw [hr, Real.rpow_neg hp.le]
    calc ‖mono a μ‖ = (len μ : ℝ) ^ z * (‖mono a μ‖ * ((len μ : ℝ) ^ z)⁻¹) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have hYz : 0 ≤ Y ^ z := by positivity
  constructor
  · calc _ ≤ ∑ μ ∈ s, Y ^ z * (w μ * ‖MvPowerSeries.coeff μ (QuadraticExpSeries l)‖) := by
          refine Finset.sum_le_sum fun μ hμ => ?_
          rw [norm_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (key μ hμ) (norm_nonneg _)
      _ ≤ Y ^ z * (Real.exp (m * m * S + 1 / 2 * (m * m * S)) + Real.exp (m * S)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left ((hV s).trans (le_add_of_nonneg_right (Real.exp_pos _).le)) hYz
      _ = _ := mul_comm _ _
  · have hsb : Summable fun p => ‖b p‖ := (hS.mul_left m).of_nonneg_of_le (fun p => norm_nonneg _) hb
    have hh := (hexp b hsb).2
    calc _ ≤ ∑ μ ∈ s, Y ^ z * (w μ / fact μ) := by
          refine Finset.sum_le_sum fun μ hμ => ?_
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (key μ hμ) (Nat.cast_nonneg _)
      _ ≤ Y ^ z * (Real.exp (m * m * S + 1 / 2 * (m * m * S)) + Real.exp (m * S)) := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hYz
          refine (sum_le_hasSum s (fun μ _ => by positivity) hh).trans ?_
          refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
          exact (hsb.tsum_le_tsum hb (hS.mul_left m)).trans_eq tsum_mul_left
      _ = _ := mul_comm _ _

end ArtinGaloisProofs.A6Triv
