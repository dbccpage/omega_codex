import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitZetaContinuation.MonomialInverse
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Polynomial
namespace ArtinGaloisProofs.SplitFoldComputation
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_x3

set_option maxHeartbeats 800000 in
theorem main : ArtinGalois.EllipticWhittakerLocal.SplitCoprimeFoldingOfParts := by
  intro F k _ _ _ _ _ hF hC
  intro G m r' hodd hlt Q a εf rr hL hN hNy
  classical
  obtain ⟨c, hfold⟩ := hF G m r' hodd hlt Q a εf rr hL hN hNy
  obtain ⟨C', hcont⟩ := hC G m r' hodd hlt Q hN hNy
  refine ⟨fun i => (c i)⁻¹, C', ?_⟩
  intro ω Φ hT σ₁ σ₂ ω₁ ω₂ hgen₁ hgen₂ hexp₁ hexp₂ hcc₁ hcc₂ pa pb descentField2 W₁ hW₁ W₂ hW₂
  obtain ⟨A, w, C₀, hFa, hPF, hPV⟩ := hfold ω Φ hT σ₁ σ₂ ω₁ ω₂ hgen₁ hgen₂ hexp₁ hexp₂ hcc₁ hcc₂ W₁ hW₁ W₂ hW₂
  obtain ⟨d0, cf, hser⟩ := hcont ω Φ hT σ₁ σ₂ hgen₁ hgen₂ hexp₁ hexp₂ W₁ hW₁ W₂ hW₂
  have hqx := ArtinGaloisProofs.a5_x3.q_gt Q.x
  have hqy := ArtinGaloisProofs.a5_x3.q_gt Q.y
  have hdat := fun i : A => descentField2.2 (fun h => W₁ (h * i.1.1)) (tr_mem σ₁ _ W₁ hW₁ i.1.1)
    (fun h => W₂ (h * i.1.2)) (tr_mem σ₂ _ W₂ hW₂ i.1.2)
    (Q.SplitPartialOrbitalIntegral (m + 1) (r' + 1) Φ i.1.1.val i.1.2.val) (hFa i i.2).1 (hFa i i.2).2
  choose ra₀ rb₀ rda rdb hrb hrdb hra hrda hfe using hdat
  choose cF hcF using hra
  choose cD hcD using hrda
  have habs := fun i : A => exists_norm_det_mul_cpow_eq_zpow Q i.1
  choose v hv using habs
  obtain ⟨K, e1, hK, hdot⟩ := exists_dotF_eq_monomial Q c ω₁ ω₂
  set u : ℂ := (Q.y.q : ℂ) ^ (-1 : ℂ) with hu
  have hu0 : u ≠ 0 := q_cpow_ne hqy 1
  set ra : A → ℂ[X] := fun i => Polynomial.expand ℂ 2 (ra₀ i) with hradef
  set rb : A → ℂ[X] := fun i => Polynomial.expand ℂ 2 (rb₀ i) with hrbdef
  set N : A → ℕ := fun i => max (rda i).natDegree (rdb i).natDegree with hN'
  set Ra : A → ℂ[X] := fun i => Polynomial.expand ℂ 2 (reversalAt (rda i) u (N i)) with hRadef
  set Rb : A → ℂ[X] := fun i => Polynomial.expand ℂ 2 (reversalAt (rdb i) u (N i)) with hRbdef
  set M : ℕ := ((∑ i, |v i|) + |e1|).toNat with hMdef
  have hM : ∀ i, 0 ≤ v i + e1 + M := fun i => by
    have h1 : |v i| ≤ ∑ i, |v i| := Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
    have h2 : ((∑ i, |v i|) + |e1|) ≤ (M : ℤ) := Int.self_le_toNat _
    have h3 := neg_abs_le (v i)
    have h4 := neg_abs_le e1
    omega
  have hP0 : denB M rb Rb ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ =>
      mul_ne_zero ((Polynomial.expand_ne_zero two_pos).2 (hrb i))
        ((Polynomial.expand_ne_zero two_pos).2 (reversalAt_ne_zero _ _ _ (le_max_right _ _) (hrdb i) hu0))) (pow_ne_zero _ X_ne_zero)
  have hyX : ∀ s : ℂ, (Q.y.q : ℂ) ^ (-(2 * s)) = ((Q.x.q : ℂ) ^ (-s)) ^ 2 := fun s => by
    simpa [Polynomial.expand_eval] using y_eval Q Polynomial.X s
  have hZ : ∀ s : ℂ, (Q.y.q : ℂ) ^ (-(1 - 2 * s)) = u / ((Q.x.q : ℂ) ^ (-s)) ^ 2 := fun s => by
    rw [dual_cpow _ hqy, hyX]
  have hrev : ∀ (p : ℂ[X]) (n : ℕ) (_ : p.natDegree ≤ n) (s : ℂ),
      p.eval (u / ((Q.x.q : ℂ) ^ (-s)) ^ 2) * (((Q.x.q : ℂ) ^ (-s)) ^ 2) ^ n =
      (Polynomial.expand ℂ 2 (reversalAt p u n)).eval ((Q.x.q : ℂ) ^ (-s)) := fun p n hn s => by
    rw [Polynomial.expand_eval]
    exact eval_div_mul_pow_eq_eval_reversalAt _ _ _ hn _ (pow_ne_zero _ (q_cpow_ne hqx s))
  have hsumD : 0 ≤ ∑ i, |cD i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsumF : 0 ≤ ∑ i, |cF i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hDle : ∀ i, |cD i| ≤ ∑ i, |cD i| := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (cD j)) (Finset.mem_univ i)
  have hFle : ∀ i, |cF i| ≤ ∑ i, |cF i| := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (cF j)) (Finset.mem_univ i)
  simp only [y_eval]
  refine final_shape hqx _ _ (fun s => Q.splitProportionalityFactor (fun i => (c i)⁻¹) ω₁ ω₂ s) _ _
    (numA K e1 M (fun i : A => w i) v rb Ra Rb) (denB M rb Rb) hP0 (-|C₀| - ∑ i, |cD i| - 1) C'
    (|C₀| + ∑ i, |cF i| + 1) K⁻¹ (-e1) d0 cf ?_ (fun s hs => hser s hs) ?_ ?_
  · intro s hs
    have hs0 : s.re < -C₀ := by have := le_abs_self C₀; linarith
    have hsD : ∀ i, cD i < (1 - 2 * s).re := fun i => by
      have := le_abs_self (cD i); have := hDle i; have := abs_nonneg C₀
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re]; norm_num; linarith
    rw [hPV s hs0, ← Finset.sum_coe_sort A, hdot s]
    simp only [hv]
    refine sum_mul_commonDenominator_eq_numerator (ι := A) ((Q.x.q : ℂ) ^ (-s)) K (q_cpow_ne hqx s) e1 M (fun i => w i) v
      (fun i => Q.dualFlickerIntegral (fun h => W₁ (h * i.1.1)) (fun h => W₂ (h * i.1.2)) (Q.SplitPartialOrbitalIntegral (m + 1) (r' + 1) Φ i.1.1.val i.1.2.val)
        (1 - 2 * s)) rb Ra Rb hM fun i => ?_
    have h := hcD i (1 - 2 * s) (hsD i)
    rw [hZ] at h
    simp only [hRadef, hRbdef]
    rw [← hrev _ _ (le_max_left _ _) s, ← hrev _ _ (le_max_right _ _) s, ← h]
    ring
  · intro s hs
    have hs0 : C₀ < s.re := by have := le_abs_self C₀; linarith
    have hsF : ∀ i, cF i < (2 * s).re := fun i => by
      have := le_abs_self (cF i); have := hFle i; have := abs_nonneg C₀
      simp only [Complex.mul_re]; norm_num; linarith
    rw [hPF s hs0, ← Finset.sum_coe_sort A, dotF_inv₂, hdot s, mul_inv, ← _root_.zpow_neg]
    simp only [hv]
    refine mul_sum_mul_commonDenominator_eq (ι := A) ((Q.x.q : ℂ) ^ (-s)) K (q_cpow_ne hqx s) hK e1 M (fun i => w i) v
      (fun i => Q.flickerIntegral (fun h => W₁ (h * i.1.1)) (fun h => W₂ (h * i.1.2)) (Q.SplitPartialOrbitalIntegral (m + 1) (r' + 1) Φ i.1.1.val i.1.2.val)
        (2 * s)) rb ra Ra Rb _ _ hM (fun i => ?_) (fun i => ?_)
    · simp only [hradef, hrbdef, ← y_eval]
      exact hcF i (2 * s) (hsF i)
    · have h := hfe i (2 * s)
      rw [hZ] at h
      simp only [hradef, hrbdef, hRadef, hRbdef]
      rw [← hrev _ _ (le_max_left _ _) s, ← hrev _ _ (le_max_right _ _) s]
      simp only [← y_eval]
      linear_combination ((((Q.x.q : ℂ) ^ (-s)) ^ 2) ^ (N i)) * h
  · intro s
    show Q.splitProportionalityFactor (fun i => (c i)⁻¹) ω₁ ω₂ s = _
    rw [dotF_inv₂, hdot s, mul_inv, ← _root_.zpow_neg]

end ArtinGaloisProofs.SplitFoldComputation
