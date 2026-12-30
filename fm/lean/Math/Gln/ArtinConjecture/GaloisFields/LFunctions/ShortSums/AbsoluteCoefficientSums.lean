import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.SeriesAverages
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.WeightedCoefficientSums
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.FormalExponential
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Short
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.CutoffMomentBound

variable {B : Places}

def dgr (μ : B.P →₀ ℕ) : ℕ := μ.sum fun _ k => k

theorem coeff_mexp_lin_add_quad_apply {X : Type} (l : B.P → X → ℂ) (s : ℂ) (z : X) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (powerSeriesExp (lin l + s • quad) : MvPowerSeries B.P (X → ℂ)) z =
      MvPowerSeries.coeff μ (powerSeriesExp (lin (fun p => l p z) + s • quad)) := by
  refine (algHom_coeff_mexp (Pi.evalAlgHom ℂ (fun _ : X => ℂ) z) _ μ).trans ?_
  refine congrArg _ (congrArg powerSeriesExp ?_)
  ext ν
  rw [MvPowerSeries.coeff_map]
  change ((lin l ν : X → ℂ) + (s • (quad ν : X → ℂ))) z =
    lin (fun p => l p z) ν + s * quad ν
  simp only [lin, quad, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  · exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  · congr 1; exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp

theorem lin_add {R : Type} [CommRing R] [Algebra ℂ R] (l l' : B.P → R) :
    lin (B := B) (fun p => l p + l' p) = lin l + lin l' := by
  ext μ
  rw [map_add]
  change lin _ μ = lin l μ + lin l' μ
  simp only [lin, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp

theorem lq_split {R : Type} [CommRing R] [Algebra ℂ R] (b l : B.P → R) (s : ℂ) :
    powerSeriesExp (lin (B := B) (fun p => b p + l p) + s • quad) = powerSeriesExp (lin b) * powerSeriesExp (lin l + s • quad) := by
  rw [lin_add, add_assoc, ArtinGaloisProofs.FormalExponentialFacts.mexp_add_eq_mul (ArtinGaloisProofs.FormalExponentialFacts.lin_zero b)]
  rw [map_add, ArtinGaloisProofs.FormalExponentialFacts.lin_zero, ArtinGaloisProofs.FormalExponentialFacts.coeff_cs, ArtinGaloisProofs.FormalExponentialFacts.quad_zero, smul_zero, add_zero]

theorem coeff_mexp_lin_eq_smul_prod_pow {R : Type} [CommRing R] [Algebra ℂ R] (b : B.P → R) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (powerSeriesExp (lin b)) = ((fact μ : ℂ)⁻¹) • μ.prod fun p j => b p ^ j := by
  rw [ArtinGaloisProofs.FormalExponentialFacts.coeff_formalExp_eq_sum_range]
  simp only [ArtinGaloisProofs.FormalExponentialFacts.lin_pow, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_self, if_true, smul_smul]
  congr 1
  have : ((ArtinGaloisProofs.FormalExponentialFacts.dg μ).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

variable (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.HasBoundedNormMultiplicity)
include hM hB

omit hM hB in
theorem pow_dgr_le_len {Z : ℝ} (hZ : 0 ≤ Z) {μ : B.P →₀ ℕ} (h : ∀ p ∈ μ.support, Z < nm p) :
    Z ^ dgr μ ≤ (len μ : ℝ) := by
  simp only [dgr, Finsupp.sum, len, Finsupp.prod, Nat.cast_prod, Nat.cast_pow, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun p _ => pow_nonneg hZ _) fun p hp => pow_le_pow_left₀ hZ (h p hp).le _

omit hM hB in
theorem dgr_le_of_len_le {Z Y : ℝ} (hZ : 1 < Z) {D : ℕ} (hY : Y < Z ^ (D + 1)) {μ : B.P →₀ ℕ}
    (hlen : (len μ : ℝ) ≤ Y) (h : ∀ p ∈ μ.support, Z < nm p) : dgr μ ≤ D := by
  by_contra hc
  have h1 := pow_dgr_le_len (zero_le_one.trans hZ.le) h
  have h2 : Z ^ (D + 1) ≤ Z ^ dgr μ := pow_le_pow_right₀ hZ.le (by omega)
  linarith

theorem lin_sum_le (a b : B.P → ℂ) (c : B.P → ℝ) {Q Y Z S : ℝ} (hQ : 1 ≤ Q) (hZ : 1 < Z) {D : ℕ}
    (hY : Y < Z ^ (D + 1)) (hc0 : ∀ p, 0 ≤ c p) (hcs : Summable c) (hS : ∑' p, c p ≤ S)
    (hc : ∀ p, (nm p : ℝ) ≤ Y → ‖a p * b p‖ ≤ Q * c p)
    (hb : ∀ p, (nm p : ℝ) ≤ Z → b p = 0) (s : Finset (B.P →₀ ℕ)) (hs : ∀ μ ∈ s, (len μ : ℝ) ≤ Y) :
    ∑ μ ∈ s, ‖mono a μ * MvPowerSeries.coeff μ (powerSeriesExp (lin b))‖ ≤ Q ^ D * Real.exp S := by
  have hn : ∀ p, ‖(c p : ℂ)‖ = c p := fun p => by simp [abs_of_nonneg (hc0 p)]
  have hh := (hM B hB).2.2.2.2.2.2.2 (fun p => (c p : ℂ)) (by simpa only [hn] using hcs)
  have key : ∀ μ ∈ s, ‖mono a μ * MvPowerSeries.coeff μ (powerSeriesExp (lin b))‖ ≤
      Q ^ D * (‖mono (fun p => (c p : ℂ)) μ‖ / fact μ) := by
    intro μ hμ
    rw [coeff_mexp_lin_eq_smul_prod_pow, norm_mul, norm_smul, norm_inv, Complex.norm_natCast, ← mul_assoc,
      mul_comm ‖mono a μ‖, mul_assoc, ← norm_mul, ← mul_div_assoc, ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    by_cases hsup : ∀ p ∈ μ.support, Z < nm p
    · have hd := dgr_le_of_len_le hZ hY (hs μ hμ) hsup
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ hd) (norm_nonneg _))
      simp only [mono, dgr, Finsupp.prod, Finsupp.sum, ← Finset.prod_mul_distrib, norm_prod,
        ← Finset.prod_pow_eq_pow_sum, ← mul_pow, norm_pow, hn]
      refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => pow_le_pow_left₀ (norm_nonneg _) (hc p ?_) _
      refine le_trans ?_ (hs μ hμ)
      have h1 : 0 < len μ := ((hM B hB).2.2.2.1 μ μ).2.1
      exact_mod_cast Nat.le_of_dvd h1 ((dvd_pow_self _ (Finsupp.mem_support_iff.1 hp)).trans
        (Finset.dvd_prod_of_mem (fun q => nm q ^ μ q) hp))
    · push Not at hsup
      obtain ⟨p, hp, hpZ⟩ := hsup
      rw [show (μ.prod fun p j => b p ^ j) = 0 from Finset.prod_eq_zero hp
        (by simp [hb p hpZ, Finsupp.mem_support_iff.1 hp]), mul_zero, norm_zero]
      have : 0 ≤ Q := zero_le_one.trans hQ
      positivity
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hQ) _)
  refine le_trans ?_ (Real.exp_le_exp.2 hS)
  have h2 := sum_le_hasSum s (fun μ _ => by positivity) hh.2
  simpa only [hn] using h2

theorem series_bound (M : ℝ) : ∃ K, 0 ≤ K ∧ ∀ (a b l : B.P → ℂ) (s : ℂ) (Λ Y Z : ℝ) (D : ℕ) (S : Finset (B.P →₀ ℕ)),
    1 ≤ Λ → 1 < Z → 1 ≤ Y → Y < Z ^ (D + 1) → ‖s‖ ≤ 1 → (∀ p, ‖l p‖ ≤ M) → (∀ p, ‖a p‖ ≤ M * nm p) →
    (∀ p, ‖b p‖ ≤ Λ) → (∀ p, (nm p : ℝ) ≤ Z → b p = 0) → (∀ μ ∈ S, (len μ : ℝ) ≤ Y) →
    ∑ μ ∈ S, ‖mono a μ * MvPowerSeries.coeff μ (powerSeriesExp (lin b) * powerSeriesExp (lin l + s • quad))‖ ≤ K * Λ ^ D * Y ^ 3 := by
  obtain ⟨hbar, -, hsum, hlen, -, -, -, -⟩ := hM B hB
  have hS2 := hsum 2 one_lt_two
  have hn : ∀ p : B.P, (1 : ℝ) ≤ nm p := fun p => by exact_mod_cast le_trans one_le_two (hbar p).2.2.2
  have hnr : ∀ p : B.P, (nm p : ℝ) ^ (-(2 : ℝ)) ≤ 1 := fun p =>
    Real.rpow_le_one_of_one_le_of_nonpos (hn p) (by norm_num)
  obtain ⟨m, hm, hm0, hm1⟩ : ∃ m : ℝ, M ≤ m ∧ 0 ≤ m ∧ 1 ≤ m :=
    ⟨max M 1, le_max_left _ _, zero_le_one.trans (le_max_right _ _), le_max_right _ _⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑' p : B.P, (nm p : ℝ) ^ (-(2 : ℝ)) := ⟨_, rfl⟩
  refine ⟨Real.exp (m * T) * Real.exp (2 * (m * m * T)), by positivity, ?_⟩
  intro a b l s Λ Y Z D S hΛ hZ hY hYZ hs hl ha hb hbZ hSl
  let c : B.P → ℝ := fun p => m * (nm p : ℝ) ^ (-(2 : ℝ))
  let bb : B.P → ℂ := fun p => (c p : ℂ)
  have hc0 : ∀ p, 0 ≤ c p := fun p => mul_nonneg hm0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hbb : ∀ p, ‖bb p‖ = c p := fun p => by simp [bb, abs_of_nonneg (hc0 p)]
  let w := fun μ : B.P →₀ ℕ => ‖mono bb μ‖
  have hwm : ∀ μ ν, w (μ + ν) = w μ * w ν := fun μ ν => by simp only [w, (hlen μ ν).2.2 bb, norm_mul]
  have hw0 : ∀ μ, 0 ≤ w μ := fun μ => norm_nonneg _
  have hw1 : w 0 = 1 := by simp [w, mono]
  have hws : ∀ p, w (Finsupp.single p 1) = c p := fun p => by
    simp [w, mono, Finsupp.prod_single_index, hbb]
  let G : MvPowerSeries B.P ℂ := fun ν =>
    if (len ν : ℝ) ≤ Y then MvPowerSeries.coeff ν (powerSeriesExp (lin b)) else 0
  have hcG : ∀ ν, MvPowerSeries.coeff ν G =
      if (len ν : ℝ) ≤ Y then MvPowerSeries.coeff ν (powerSeriesExp (lin b)) else 0 := fun ν => rfl
  have hG : ArtinGaloisProofs.A6Triv.Bd w G (Λ ^ D * Real.exp (m * T)) := fun t => by
    rw [← Finset.sum_filter_of_ne (p := fun μ => (len μ : ℝ) ≤ Y) (fun μ _ h => by
      by_contra h'
      exact h (by rw [hcG, if_neg h', norm_zero, mul_zero]))]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun μ hμ => ?_))
      (lin_sum_le hM hB bb b c hΛ hZ hYZ hc0 (hS2.mul_left m) (le_of_eq ((tsum_mul_left).trans (by rw [hT])))
        (fun p _ => by rw [norm_mul, hbb, mul_comm]; exact mul_le_mul_of_nonneg_right (hb p) (hc0 p)) hbZ
        (t.filter fun μ => (len μ : ℝ) ≤ Y) fun μ hμ => (Finset.mem_filter.1 hμ).2)
    rw [hcG, if_pos (Finset.mem_filter.1 hμ).2, norm_mul]
  have h1 : ArtinGaloisProofs.A6Triv.Bd w (lin l) (m * m * T) := by
    have hle : ∀ p, w (Finsupp.single p 1) * ‖l p‖ ≤ m * m * (nm p : ℝ) ^ (-(2 : ℝ)) := fun p => by
      rw [hws]
      calc c p * ‖l p‖ ≤ c p * m := mul_le_mul_of_nonneg_left ((hl p).trans hm) (hc0 p)
        _ = _ := by simp only [c]; ring
    have hs' : Summable fun p => w (Finsupp.single p 1) * ‖l p‖ :=
      (hS2.mul_left (m * m)).of_nonneg_of_le (fun p => by positivity) hle
    intro t
    refine le_trans (Finset.sum_le_sum fun μ _ => ?_)
      ((ArtinGaloisProofs.A6Triv.bd_shape w hw0 (fun p => Finsupp.single p 1) (fun p => ‖l p‖) (fun p => norm_nonneg _) hs' t).trans
        ((hs'.tsum_le_tsum hle (hS2.mul_left _)).trans_eq (tsum_mul_left.trans (by rw [hT]))))
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))) (hw0 μ)
    split <;> simp
  have h2 : ArtinGaloisProofs.A6Triv.Bd w (quad (B := B) (R := ℂ)) (m * m * T) := by
    let e := fun p : B.P => Finsupp.single p 1 + Finsupp.single (bar p) 1
    have hle : ∀ p, w (e p) * 1 ≤ m * m * (nm p : ℝ) ^ (-(2 : ℝ)) := fun p => by
      simp only [e, hwm, hws, mul_one, c]
      calc _ ≤ (m * (nm p : ℝ) ^ (-(2 : ℝ))) * (m * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hnr _) hm0) (hc0 p)
        _ = _ := by ring
    have hs' : Summable fun p => w (e p) * (1 : ℝ) :=
      (hS2.mul_left (m * m)).of_nonneg_of_le (fun p => by positivity) hle
    intro t
    refine le_trans (Finset.sum_le_sum fun μ _ => ?_)
      ((ArtinGaloisProofs.A6Triv.bd_shape w hw0 e (fun _ => 1) (fun _ => zero_le_one) hs' t).trans
        ((hs'.tsum_le_tsum hle (hS2.mul_left _)).trans_eq (tsum_mul_left.trans (by rw [hT]))))
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))) (hw0 μ)
    split <;> simp
  have hF : ArtinGaloisProofs.A6Triv.Bd w (powerSeriesExp (lin l + s • quad)) (Real.exp (2 * (m * m * T))) := by
    refine ArtinGaloisProofs.A6Triv.Bd.exp hwm hw0 hw1 fun t => ?_
    calc _ ≤ ∑ μ ∈ t, (w μ * ‖MvPowerSeries.coeff μ (lin l)‖ +
          w μ * ‖MvPowerSeries.coeff μ (quad (B := B) (R := ℂ))‖) := by
          refine Finset.sum_le_sum fun μ _ => ?_
          rw [← mul_add, map_add, map_smul, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) (hw0 μ)
          rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hs
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, two_mul]
          exact add_le_add (h1 t) (h2 t)
  have hGF := ArtinGaloisProofs.A6Triv.Bd.mul hwm hw0 hG hF
  have key : ∀ μ ∈ S, ‖mono a μ * MvPowerSeries.coeff μ (powerSeriesExp (lin b) * powerSeriesExp (lin l + s • quad))‖ ≤
      Y ^ 3 * (w μ * ‖MvPowerSeries.coeff μ (G * powerSeriesExp (lin l + s • quad))‖) := by
    intro μ hμ
    have he : MvPowerSeries.coeff μ (powerSeriesExp (lin b) * powerSeriesExp (lin l + s • quad)) =
        MvPowerSeries.coeff μ (G * powerSeriesExp (lin l + s • quad)) := by
      rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hcG, if_pos]
      refine le_trans ?_ (hSl μ hμ)
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, (hlen x.1 x.2).1, Nat.cast_mul]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast (hlen x.2 x.2).2.1)
    rw [norm_mul, he, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hSl μ hμ) 3) (hw0 μ))
    simp only [w, mono, len, Finsupp.prod, norm_prod, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p _ => ?_
    rw [norm_pow, norm_pow, hbb, Nat.cast_pow, ← pow_mul, mul_comm (μ p) 3, pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((ha p).trans ?_) _
    have hp : (0 : ℝ) < nm p := by linarith [hn p]
    simp only [c]
    rw [Real.rpow_neg hp.le, Real.rpow_two]
    calc M * (nm p : ℝ) ≤ m * nm p := mul_le_mul_of_nonneg_right hm hp.le
      _ = _ := by field_simp
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hGF S) (pow_nonneg (zero_le_one.trans hY) 3)).trans (le_of_eq ?_)
  ring

end ArtinGaloisProofs.A6Short
