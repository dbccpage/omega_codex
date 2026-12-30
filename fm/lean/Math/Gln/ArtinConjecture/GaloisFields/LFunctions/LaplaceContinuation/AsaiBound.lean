import Gln.ArtinConjecture.GaloisFields.LFunctions.LaplaceContinuation.ResidueBound
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.a12_s3
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.PW

theorem summable_inv_primeNorm_rpow {B : Places} (hB : B.HasBoundedNormMultiplicity) {s : ℝ} (hs : 1 < s) : Summable fun p : B.P => ((nm p : ℝ) ^ s)⁻¹ := by
  obtain ⟨h2, M, hM⟩ := hB
  have hz := Real.summable_nat_rpow_inv.2 hs
  refine summable_of_sum_le (c := M * ∑' n : ℕ, ((n : ℝ) ^ s)⁻¹) (fun p => by positivity) fun F => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := F.image nm) (g := nm) (fun p hp => Finset.mem_image_of_mem _ hp)]
  refine le_trans (Finset.sum_le_sum (g := fun m : ℕ => (M : ℝ) * ((m : ℝ) ^ s)⁻¹) fun m _ => ?_) ?_
  · refine le_trans (Finset.sum_le_card_nsmul _ _ (((m : ℝ) ^ s)⁻¹) fun p hp => ?_) ?_
    · rw [(Finset.mem_filter.1 hp).2]
    · rw [nsmul_eq_mul]
      gcongr
      have hc : (F.filter (fun p => nm p = m)).card ≤ {p : B.P | nm p = m}.ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun p hp => by simpa using (Finset.mem_filter.1 hp).2) (hM m).1
      exact_mod_cast hc.trans (hM m).2
  · rw [← Finset.mul_sum]
    gcongr
    exact hz.sum_le_tsum _ (fun n _ => by positivity)

theorem one_le_primeNorm_of_ax {B : Places} (hB : B.HasBoundedNormMultiplicity) (p : B.P) : (1 : ℝ) ≤ nm p := by
  have h2 := hB.1 (pl p)
  unfold nm
  have : 1 ≤ B.q (pl p) ^ deg p := Nat.one_le_pow _ _ (by omega)
  exact_mod_cast this

theorem norm_asaiProduct_shift_inv_le_exp {B : Base} (hB : B.toPlaces.HasBoundedNormMultiplicity) {d : B.P → ℂ} {K θ σ : ℝ} (hθ : 0 < θ) (hσ : 1 ≤ σ)
    (hd : ∀ p, ‖d p‖ ≤ K * (nm p : ℝ) ^ (-θ)) (c : ℤˣ) :
    ContinuousOn (fun u => Apm c (sh d u)) {u | σ ≤ u.re} ∧ ∀ u : ℂ, σ ≤ u.re →
      ‖Apm c (sh d u)‖ ≤ Real.exp (|K| * (∑' p : B.P, ((nm p : ℝ) ^ (1 + θ))⁻¹) + |K| * |K| * (∑' p : B.P, ((nm p : ℝ) ^ (1 + θ))⁻¹) / 2) ∧
      ‖(Apm c (sh d u))⁻¹‖ ≤ Real.exp (|K| * (∑' p : B.P, ((nm p : ℝ) ^ (1 + θ))⁻¹) + |K| * |K| * (∑' p : B.P, ((nm p : ℝ) ^ (1 + θ))⁻¹) / 2) := by
  set e : B.P → ℝ := fun p => ((nm p : ℝ) ^ (1 + θ))⁻¹ with he
  have hes : Summable e := summable_inv_primeNorm_rpow hB (by linarith)
  have hn1 := one_le_primeNorm_of_ax hB
  have he1 : ∀ p, e p ≤ 1 := fun p => inv_le_one_of_one_le₀ (Real.one_le_rpow (hn1 p) (by linarith))
  have he0 : ∀ p, 0 ≤ e p := fun p => by positivity
  have hsh : ∀ u : ℂ, σ ≤ u.re → ∀ p, ‖sh d u p‖ ≤ |K| * e p := by
    intro u hu p
    have hp0 : (0 : ℝ) < nm p := by linarith [hn1 p]
    unfold sh
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hp0), Complex.neg_re]
    have h1 : (nm p : ℝ) ^ (-u.re) ≤ (nm p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hn1 p) (by linarith)
    have h2 : (nm p : ℝ) ^ (-θ) * (nm p : ℝ) ^ (-1 : ℝ) = e p := by
      rw [← Real.rpow_add hp0, he]; simp only; rw [← Real.rpow_neg hp0.le]; ring_nf
    calc ‖d p‖ * (nm p : ℝ) ^ (-u.re) ≤ (|K| * (nm p : ℝ) ^ (-θ)) * (nm p : ℝ) ^ (-1 : ℝ) := by
          gcongr
          · exact (hd p).trans (by gcongr; exact le_abs_self K)
      _ = |K| * e p := by rw [mul_assoc, h2]
  have hcont : ∀ p, Continuous fun u : ℂ => sh d u p := by
    intro p
    have hp0 : (nm p : ℂ) ≠ 0 := by
      have : (0 : ℝ) < nm p := by linarith [hn1 p]
      exact_mod_cast this.ne'
    exact continuous_const.mul (continuous_neg.const_cpow (Or.inl hp0))
  have hmu : ∀ p : B.P, ‖(mu p : ℂ)‖ ≤ 1 := by
    intro p; unfold mu; split_ifs <;> simp
  have hdeg : ∀ p : B.P, 1 ≤ ‖((Real.sqrt (deg p) : ℝ) : ℂ)‖ := by
    intro p
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have : (1 : ℝ) ≤ deg p := by
      unfold deg; exact_mod_cast p.1.2.2.pos
    exact Real.one_le_sqrt.2 this
  have hX : ∀ u : ℂ, σ ≤ u.re → ∀ p, ‖mu p * sh d u p / (Real.sqrt (deg p) : ℂ)‖ ≤ |K| * e p := by
    intro u hu p
    rw [norm_div, norm_mul]
    calc ‖(mu p : ℂ)‖ * ‖sh d u p‖ / ‖((Real.sqrt (deg p) : ℝ) : ℂ)‖ ≤ 1 * ‖sh d u p‖ / 1 := by
          gcongr
          · exact hmu p
          · exact hdeg p
      _ ≤ |K| * e p := by rw [one_mul, div_one]; exact hsh u hu p
  have hY : ∀ u : ℂ, σ ≤ u.re → ∀ p, ‖sh d u p * sh d u (bar p)‖ ≤ |K| * |K| * e p := by
    intro u hu p
    rw [norm_mul]
    calc ‖sh d u p‖ * ‖sh d u (bar p)‖ ≤ (|K| * e p) * (|K| * 1) := by
          gcongr
          · exact hsh u hu p
          · exact (hsh u hu (bar p)).trans (by gcongr; exact he1 _)
      _ = |K| * |K| * e p := by ring
  set S := ∑' p, e p
  refine ⟨?_, fun u hu => ?_⟩
  · have h1 : ContinuousOn (fun u : ℂ => ∑' p, mu p * sh d u p / (Real.sqrt (deg p) : ℂ)) {u | σ ≤ u.re} :=
      continuousOn_tsum (fun p => (continuous_const.mul (hcont p)).div_const _ |>.continuousOn)
        (hes.mul_left |K|) (fun p u hu => hX u hu p)
    have h2 : ContinuousOn (fun u : ℂ => pr (sh d u) (sh d u)) {u | σ ≤ u.re} :=
      continuousOn_tsum (fun p => ((hcont p).mul (hcont (bar p))).continuousOn)
        (hes.mul_left (|K| * |K|)) (fun p u hu => hY u hu p)
    exact ((continuousOn_const.mul h1).add (h2.div_const 2)).cexp
  · have bX : ‖∑' p, mu p * sh d u p / (Real.sqrt (deg p) : ℂ)‖ ≤ |K| * S :=
      tsum_of_norm_bounded (hes.hasSum.mul_left |K|) (hX u hu)
    have bY : ‖pr (sh d u) (sh d u)‖ ≤ |K| * |K| * S :=
      tsum_of_norm_bounded (hes.hasSum.mul_left (|K| * |K|)) (hY u hu)
    have hc : ‖(((c : ℤ) : ℂ))‖ = 1 := by
      rcases Int.units_eq_one_or c with h | h <;> simp [h]
    set z := ((c : ℤ) : ℂ) * ∑' p, mu p * sh d u p / (Real.sqrt (deg p) : ℂ) + pr (sh d u) (sh d u) / 2
    have hz : ‖z‖ ≤ |K| * S + |K| * |K| * S / 2 := by
      calc ‖z‖ ≤ ‖((c : ℤ) : ℂ) * ∑' p, mu p * sh d u p / (Real.sqrt (deg p) : ℂ)‖ + ‖pr (sh d u) (sh d u) / 2‖ :=
            norm_add_le _ _
        _ ≤ |K| * S + |K| * |K| * S / 2 := by
            rw [norm_mul, hc, one_mul, norm_div]
            have : ‖(2 : ℂ)‖ = 2 := by simp
            rw [this]
            gcongr
    have hA : Apm c (sh d u) = cexp z := rfl
    rw [hA]
    constructor
    · rw [Complex.norm_exp]
      exact Real.exp_le_exp.2 ((Complex.re_le_norm z).trans hz)
    · rw [← Complex.exp_neg, Complex.norm_exp]
      refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
      rw [norm_neg]; exact hz

theorem asaiUniformBound_holds : ArtinGalois.AutomorphicHeckeAnalysis.AsaiUniformBound := by
  intro hA k _ _ k' L K _ _ hS T gc hb R σ Tw n hσ
  obtain ⟨K₀, hK₀⟩ := (hA.b41 k k' L K hS T gc hb).1 R
  have hth : 0 < th R := by unfold th; positivity
  refine ⟨Real.exp (|(|K₀|)| * (∑' p : (base T).P, ((nm p : ℝ) ^ (1 + th R))⁻¹) +
    |(|K₀|)| * |(|K₀|)| * (∑' p : (base T).P, ((nm p : ℝ) ^ (1 + th R))⁻¹) / 2), fun c π hπ => ?_⟩
  refine norm_asaiProduct_shift_inv_le_exp (B := base T) (hA.pl k) (d := (W0 T Tw n gc).dat π) (K := |K₀|) hth hσ (fun p => ?_) c
  have hb := hK₀ π p hπ
  have h0 : 0 ≤ |K₀| * (nm p : ℝ) ^ (-th R) := by positivity
  show ‖off (PlacesOfRealSubfield Tw) ((base T).dat π) p‖ ≤ _
  unfold off
  split_ifs
  · rw [norm_zero]; exact h0
  · exact hb.trans (by gcongr; exact le_abs_self _)

end ArtinGaloisProofs.a12_s3
