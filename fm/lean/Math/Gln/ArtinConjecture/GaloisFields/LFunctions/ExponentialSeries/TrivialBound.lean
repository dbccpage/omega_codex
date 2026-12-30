import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.WeightedCoefficientSums
set_option autoImplicit false
open Filter Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Triv
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

theorem norm_nat_cpow (n : ℕ) (hn : 2 ≤ n) (u : ℂ) : ‖(n : ℂ) ^ u‖ = (n : ℝ) ^ u.re := by
  have e : ((n : ℂ)) = ((n : ℝ) : ℂ) := by norm_cast
  rw [e, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]

theorem summable_norm_sh_phi_sq {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (x : ℝ) (hx : 0 < x)
    (hn2 : ∀ p : B.P, 2 ≤ nm p) : Summable fun p => ‖sh W.φ x p‖ ^ 2 := by
  obtain ⟨b, r, G, K, -, hb, -, -, -, -, hz⟩ := hW.a4.maj
  obtain ⟨M, hM⟩ := hW.pl.2
  have hx2 : ((2 * x : ℝ) : ℂ).re = 2 * x := by simp
  have hs := (hz ((2 * x : ℝ) : ℂ) (by rw [hx2]; linarith)).1
  rw [hx2] at hs
  have hb0 : ∀ m, 0 ≤ b m := fun m => le_trans (finsum_nonneg fun p => finsum_nonneg fun _ => sq_nonneg _) (hb m)
  refine summable_of_sum_le (c := ∑' m : ℕ, b m * (m : ℝ) ^ (-(2 * x))) (fun p => sq_nonneg _) fun U => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := U.image nm) (g := nm) (fun p hp => Finset.mem_image_of_mem _ hp)]
  refine le_trans (Finset.sum_le_sum fun m _ => ?_) (hs.sum_le_tsum _ fun m _ => mul_nonneg (hb0 m) (by positivity))
  have hfin : Set.Finite {p : B.P | nm p = m} := (hM m).1
  have he : ∑ᶠ (p) (_ : nm p = m), ‖W.φ p‖ ^ 2 = ∑ p ∈ hfin.toFinset, ‖W.φ p‖ ^ 2 :=
    finsum_mem_eq_finite_toFinset_sum _ hfin
  calc _ = (∑ p ∈ U.filter (fun p => nm p = m), ‖W.φ p‖ ^ 2) * (m : ℝ) ^ (-(2 * x)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hp
        simp only [sh, norm_mul, norm_nat_cpow _ (hn2 p), mul_pow]
        rw [← Real.rpow_natCast ((nm p : ℝ) ^ (-(x : ℂ)).re) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 2; simp; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ((le_trans ?_ (le_of_eq he.symm)).trans (hb m)) (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => sq_nonneg _
        simpa using (Finset.mem_filter.1 hp).2

theorem e61 (hM : ArtinGalois.MeanValueSeriesProperties.Mono) : ArtinGalois.A6.TameDataBound := by
  intro B c W hW nB
  obtain ⟨hbar, -, -, -, -, -, -, -⟩ := hM B.toPlaces hW.pl
  have hn1 : ∀ p : B.P, (1 : ℝ) ≤ nm p := fun p => by exact_mod_cast le_trans one_le_two (hbar p).2.2.2
  let σ : B.P ≃ B.P := ⟨bar, bar, fun p => (hbar p).1, fun p => (hbar p).1⟩
  have hst : ∀ (d : B.P → ℂ) (x : ℂ) p, ‖sh (st d) x p‖ = ‖sh d x (σ p)‖ := fun d x p => by
    have e : σ p = bar p := rfl
    simp [sh, st, e, (hbar p).2.1]
  have hterm : ∀ (i : W.Fam) a, ArtinGalois.A6.Tame W c i nB a → ∃ (m : ℕ) (d : Fin m → B.P → ℂ), m ≤ nB ∧
      (∀ k, d k = W.φ ∨ d k = st W.φ ∨ ∃ π, W.Pool c i π ∧ d k = W.dat π) ∧ ∀ p, ‖a p‖ ≤ ∑ k, ‖d k p‖ := by
    rintro i a ⟨m, s, d, u, J, hm, h, rfl⟩
    refine ⟨m, d, hm, fun k => (h k).2.2.2, fun p => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)⟩
    split
    · have : ‖s k‖ = 1 := by rcases (h k).1 with e | e <;> simp [e]
      rw [norm_mul, this, one_mul, sh, norm_mul, norm_nat_cpow _ (hbar p).2.2.2]
      refine mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (hn1 p) ?_)
      rw [Complex.neg_re]; linarith [(h k).2.1]
    · simp
  have hsq : ∀ δ > (0 : ℝ), ∃ T₀, ∀ i, T₀ ≤ W.T i → 0 < W.𝓛 i ∧ ∀ a, ArtinGalois.A6.Tame W c i nB a →
      Summable (fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2) ∧ nsq (sh a (W.ι i / 2 : ℝ)) ≤ δ * W.𝓛 i := by
    intro δ hδ
    set δ' := δ / ((nB : ℝ) ^ 2 + 1)
    have hδ' : 0 < δ' := by positivity
    obtain ⟨T₀, hT₀⟩ := hW.a4.b43 c.C₁ δ' hδ'
    refine ⟨max T₀ (Real.exp 2), fun i hi => ?_⟩
    have hL2 : 2 ≤ W.𝓛 i := by
      have h := Real.log_le_log (Real.exp_pos 2) ((le_max_right _ _).trans hi)
      rwa [Real.log_exp] at h
    have hL : 0 < W.𝓛 i := by linarith
    refine ⟨hL, fun a ha => ?_⟩
    set x : ℝ := W.ι i / 2 with hxdef
    have hxι : x = 1 / (2 * W.𝓛 i) := by rw [hxdef, TowerWithFamilies.ι]; field_simp
    have hx : 0 < x := by rw [hxι]; positivity
    have hxge : Real.log (W.T i) ^ (-10 : ℝ) ≤ x := by
      change W.𝓛 i ^ (-10 : ℝ) ≤ x
      calc W.𝓛 i ^ (-10 : ℝ) ≤ W.𝓛 i ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 1 / (W.𝓛 i * W.𝓛 i) := by
          rw [Real.rpow_neg hL.le, Real.rpow_two, one_div, sq]
        _ ≤ x := by rw [hxι]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    obtain ⟨hφ, hπ⟩ := hT₀ _ ((le_max_left _ _).trans hi) x hxge
    have hsφ := summable_norm_sh_phi_sq hW x hx fun p => (hbar p).2.2.2
    obtain ⟨m, d, hm, hd, hab⟩ := hterm i a ha
    have hdk : ∀ k, Summable (fun p => ‖sh (d k) x p‖ ^ 2) ∧ ∑' p, ‖sh (d k) x p‖ ^ 2 ≤ δ' * W.𝓛 i := by
      intro k
      rcases hd k with e | e | ⟨π, hP, e⟩ <;> rw [e]
      · exact ⟨hsφ, hφ⟩
      · simp only [hst]
        exact ⟨(σ.summable_iff (f := fun p => ‖sh W.φ x p‖ ^ 2)).2 hsφ,
          (σ.tsum_eq fun p => ‖sh W.φ x p‖ ^ 2).trans_le hφ⟩
      · exact ⟨hW.a4.summ π hP.1 x hx, hπ π hP.1 hP.2⟩
    have hle : ∀ p, ‖sh a x p‖ ^ 2 ≤ m * ∑ k, ‖sh (d k) x p‖ ^ 2 := fun p => by
      have h : ‖sh a x p‖ ≤ ∑ k, ‖sh (d k) x p‖ := by
        simp only [sh, norm_mul, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hab p) (norm_nonneg _)
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sq_sum_le_card_mul_sum_sq.trans_eq ?_)
      simp
    have hsum : Summable fun p => (m : ℝ) * ∑ k, ‖sh (d k) x p‖ ^ 2 :=
      (summable_sum fun k _ => (hdk k).1).mul_left _
    have hs := hsum.of_nonneg_of_le (fun p => sq_nonneg _) hle
    refine ⟨hs, ?_⟩
    calc nsq (sh a x) ≤ ∑' p, (m : ℝ) * ∑ k, ‖sh (d k) x p‖ ^ 2 := hs.tsum_le_tsum hle hsum
      _ = m * ∑ k, ∑' p, ‖sh (d k) x p‖ ^ 2 := by rw [tsum_mul_left, Summable.tsum_finsetSum fun k _ => (hdk k).1]
      _ ≤ m * ∑ _k : Fin m, δ' * W.𝓛 i := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (hdk k).2) (Nat.cast_nonneg _)
      _ = ((m : ℝ) * m) * δ' * W.𝓛 i := by simp; ring
      _ ≤ ((nB : ℝ) ^ 2 + 1) * δ' * W.𝓛 i := by
          have : (m : ℝ) ≤ nB := by exact_mod_cast hm
          have : (m : ℝ) * m ≤ (nB : ℝ) ^ 2 + 1 := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
          gcongr
      _ = δ * W.𝓛 i := by simp only [δ']; field_simp
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨K, hK, hKφ⟩ := hW.a4.b41
    refine ⟨nB * |K|, fun i a ha p => ?_⟩
    obtain ⟨m, d, hm, hd, hab⟩ := hterm i a ha
    have hoff : ∀ (f : B.P → ℂ) (q : B.P), ‖f q‖ ≤ K * (nm q : ℝ) ^ (-c.ϑ) →
        ‖off W.S f q‖ ≤ |K| * (nm q : ℝ) ^ (-c.ϑ) := fun f q hq => by
      unfold off; split
      · rw [norm_zero]; positivity
      · exact hq.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
    refine (hab p).trans ((Finset.sum_le_card_nsmul _ _ (|K| * (nm p : ℝ) ^ (-c.ϑ)) fun k _ => ?_).trans ?_)
    · rcases hd k with e | e | ⟨π, hP, e⟩ <;> rw [e]
      · exact hoff _ _ (hKφ p)
      · have := hoff B.φ (bar p) (hKφ _)
        rw [(hbar p).2.1] at this
        simpa [st, TowerWithFamilies.φ] using this
      · exact hoff _ _ (hK π hP.1 p)
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  · intro δ hδ
    set E : ℝ := Real.exp (W.N * c.A) with hE
    have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    obtain ⟨T₀, hT⟩ := hsq (δ / E) (by positivity)
    refine ⟨1, T₀, one_pos, fun i hi a ha => ?_⟩
    obtain ⟨hL, h⟩ := hT i hi
    obtain ⟨hs, hn⟩ := h a ha
    refine ⟨hs, hn.trans (mul_le_mul_of_nonneg_right (div_le_self hδ.le hE1) hL.le), ?_⟩
    have hι : 0 < W.ι i := by rw [TowerWithFamilies.ι]; positivity
    have hTp : 0 < W.T i := by linarith [hW.T1 i]
    have hX : (W.X i ^ c.A) ^ W.ι i = E := by
      have h0 : 0 < W.X i ^ c.A := by rw [TowerWithFamilies.X]; positivity
      rw [Real.rpow_def_of_pos h0, hE, TowerWithFamilies.X, Real.log_pow, Real.log_pow, TowerWithFamilies.ι]
      change Real.exp (_ * (_ * W.𝓛 i) * _) = _
      congr 1; field_simp
    have hle : ∀ p, ‖part 0 (W.X i ^ c.A) a p‖ ^ 2 ≤ E * ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2 := fun p => by
      unfold part; split
      · next h =>
        simp only [sh, norm_mul, mul_pow, norm_nat_cpow _ (hbar p).2.2.2]
        rw [← Real.rpow_natCast ((nm p : ℝ) ^ (-(((W.ι i / 2 : ℝ)) : ℂ)).re) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
        have e : (-(((W.ι i / 2 : ℝ)) : ℂ)).re * ((2 : ℕ) : ℝ) = -W.ι i := by simp
        rw [e, Real.rpow_neg (Nat.cast_nonneg _)]
        have h1 : (nm p : ℝ) ^ W.ι i ≤ E := hX ▸ Real.rpow_le_rpow (Nat.cast_nonneg _) h.2 hι.le
        have h2 : 0 < (nm p : ℝ) ^ W.ι i := Real.rpow_pos_of_pos (by linarith [hn1 p]) _
        calc ‖a p‖ ^ 2 = (nm p : ℝ) ^ W.ι i * (‖a p‖ ^ 2 * ((nm p : ℝ) ^ W.ι i)⁻¹) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
      · rw [norm_zero, zero_pow two_ne_zero]; exact mul_nonneg (zero_le_one.trans hE1) (sq_nonneg _)
    calc nsq (part 0 (W.X i ^ c.A) a) ≤ ∑' p, E * ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2 :=
          ((hs.mul_left E).of_nonneg_of_le (fun p => sq_nonneg _) hle).tsum_le_tsum hle (hs.mul_left E)
      _ = E * nsq (sh a (W.ι i / 2 : ℝ)) := tsum_mul_left
      _ ≤ E * (δ / E * W.𝓛 i) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = δ * W.𝓛 i := by field_simp
  · intro ε hε
    obtain ⟨T₀, hT⟩ := hsq ε hε
    refine ⟨1, T₀, one_pos, fun i hi a a' ha ha' z hz => ?_⟩
    obtain ⟨hL, h⟩ := hT i hi
    obtain ⟨hs, hn⟩ := h a ha
    obtain ⟨hs', hn'⟩ := h a' ha'
    set x : ℝ := W.ι i / 2 with hx
    have hs'' : Summable fun p => ‖sh a' x (σ p)‖ ^ 2 := (σ.summable_iff (f := fun p => ‖sh a' x p‖ ^ 2)).2 hs'
    have hb : HasSum (fun p => 1 / 2 * (‖sh a x p‖ ^ 2 + ‖sh a' x (σ p)‖ ^ 2)) (1 / 2 * (nsq (sh a x) + nsq (sh a' x))) := by
      refine (hs.hasSum.add ?_).mul_left _
      exact (σ.hasSum_iff (f := fun p => ‖sh a' x p‖ ^ 2)).2 hs'.hasSum
    have hpr : ‖pr (sh a z) a'‖ ≤ ε * W.𝓛 i := by
      refine (tsum_of_norm_bounded hb fun p => ?_).trans (by linarith)
      refine le_trans ?_
        (by nlinarith [two_mul_le_add_sq ‖sh a x p‖ ‖sh a' x (σ p)‖] :
          ‖sh a x p‖ * ‖sh a' x (σ p)‖ ≤ 1 / 2 * (‖sh a x p‖ ^ 2 + ‖sh a' x (σ p)‖ ^ 2))
      have e : σ p = bar p := rfl
      simp only [e, sh, norm_mul, norm_nat_cpow _ (hbar p).2.2.2, (hbar p).2.1]
      have h1 : (nm p : ℝ) ^ (-z).re ≤ (nm p : ℝ) ^ (-(x : ℂ)).re * (nm p : ℝ) ^ (-(x : ℂ)).re := by
        rw [← Real.rpow_add (by linarith [hn1 p])]
        refine Real.rpow_le_rpow_of_exponent_le (hn1 p) ?_
        simp [hx]; linarith
      calc _ ≤ ‖a p‖ * ((nm p : ℝ) ^ (-(x : ℂ)).re * (nm p : ℝ) ^ (-(x : ℂ)).re) * ‖a' (bar p)‖ := by
            gcongr
        _ = _ := by ring
    rw [D, Complex.norm_exp, one_mul]
    refine (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans hpr)).trans_eq ?_
    rw [Real.rpow_def_of_pos (by linarith [hW.T1 i]), mul_comm]
    rfl

end ArtinGaloisProofs.A6Triv

namespace ArtinGalois.MeanValueTheory
theorem triv_holds : ArtinGalois.MeanValueTheory.Triv := fun hM _ => ArtinGaloisProofs.A6Triv.triv hM
theorem tameDataBoundReduction_holds : ArtinGalois.MeanValueTheory.TameDataBoundReduction := ArtinGaloisProofs.A6Triv.e61
end ArtinGalois.MeanValueTheory
