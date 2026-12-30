import Gln.ArtinConjecture.GaloisFields.LFunctions.Rationality.FactorMonomial
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Polynomial
namespace ArtinGaloisProofs.a5_x3
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

set_option maxHeartbeats 800000 in
theorem main : ArtinGalois.EllipticWhittakerLocal.X3c := by
  intro F k _ _ _ _ _ hF hC
  intro G m r' hodd hlt Q a εf rr lam hL hLam hNx hNy
  classical
  obtain ⟨c, j, hfold⟩ := hF G m r' hodd hlt Q a εf rr lam hL hLam hNx hNy
  obtain ⟨C', hcont⟩ := hC G m r' hodd hlt Q hNx hNy
  refine ⟨fun i => (c i)⁻¹, -j, C', ?_⟩
  intro ω Φ hT σ' ωP hgen hexp hcc pa pb descentField2 W' hW'
  obtain ⟨A, w, C₀, hFa, hPF, hPV⟩ := hfold ω ωP Φ hT σ' hgen hexp hcc W' hW'
  obtain ⟨d0, cf, hser⟩ := hcont ω Φ hT σ' hgen hexp W' hW'
  have hqx := q_gt Q.x
  have hqy := q_gt Q.y
  have hdat := fun i : A => descentField2.2 (fun h => W' (h * (i : Q.x.G (r' + 1)))) (tr_mem σ' _ W' hW' i)
    (Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ (i : Q.x.G (r' + 1)).val) (hFa i i.2).1 (hFa i i.2).2
  choose ra rb rda rdb hrb hrdb hra hrda hfe using hdat
  choose cF hcF using hra
  choose cD hcD using hrda
  have habs := fun i : A => exists_absDet_eq_zpow Q (i : Q.x.G (r' + 1))
  choose v hv using habs
  obtain ⟨K, e1, hK, hdot⟩ := localFactor_eq_monomial Q c j lam ωP (lam_ne Q hL hLam)
  set u : ℂ := (Q.y.q : ℂ) ^ (-1 : ℂ) with hu
  have hu0 : u ≠ 0 := q_cpow_ne hqy 1
  set N : A → ℕ := fun i => max (rda i).natDegree (rdb i).natDegree with hN
  set Ra : A → ℂ[X] := fun i => reversalAt (rda i) u (N i) with hRadef
  set Rb : A → ℂ[X] := fun i => reversalAt (rdb i) u (N i) with hRbdef
  set M : ℕ := ((∑ i, |v i|) + |e1|).toNat with hMdef
  have hM : ∀ i, 0 ≤ v i + e1 + M := fun i => by
    have h1 : |v i| ≤ ∑ i, |v i| := Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
    have h2 : ((∑ i, |v i|) + |e1|) ≤ (M : ℤ) := Int.self_le_toNat _
    have h3 := neg_abs_le (v i)
    have h4 := neg_abs_le e1
    omega
  have hP0 : denB M rb Rb ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ =>
      mul_ne_zero (hrb i) (reversalAt_ne_zero _ _ _ (le_max_right _ _) (hrdb i) hu0)) (pow_ne_zero _ X_ne_zero)
  have hZ : ∀ s : ℂ, (Q.y.q : ℂ) ^ (-(1 - 2 * s)) = u / (Q.x.q : ℂ) ^ (-s) := fun s => by
    rw [dual_cpow _ hqy, inert_eq]
  have hRa : ∀ (i : A) (s : ℂ), (rda i).eval (u / (Q.x.q : ℂ) ^ (-s)) * ((Q.x.q : ℂ) ^ (-s)) ^ (N i) =
      (Ra i).eval ((Q.x.q : ℂ) ^ (-s)) := fun i s =>
    eval_div_mul_pow_eq_eval_reversalAt _ _ _ (le_max_left _ _) _ (q_cpow_ne hqx s)
  have hRb : ∀ (i : A) (s : ℂ), (rdb i).eval (u / (Q.x.q : ℂ) ^ (-s)) * ((Q.x.q : ℂ) ^ (-s)) ^ (N i) =
      (Rb i).eval ((Q.x.q : ℂ) ^ (-s)) := fun i s =>
    eval_div_mul_pow_eq_eval_reversalAt _ _ _ (le_max_right _ _) _ (q_cpow_ne hqx s)
  have hsumD : 0 ≤ ∑ i, |cD i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsumF : 0 ≤ ∑ i, |cF i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hDle : ∀ i, |cD i| ≤ ∑ i, |cD i| := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (cD j)) (Finset.mem_univ i)
  have hFle : ∀ i, |cF i| ≤ ∑ i, |cF i| := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (cF j)) (Finset.mem_univ i)
  simp only [inert_eq]
  refine final_shape hqx _ _ (fun s => Q.inertProportionalityFactor (fun i => (c i)⁻¹) (-j) lam ωP s) pa pb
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
      (fun i => Q.dualFlickerIntegral (fun h => W' (h * (i : Q.x.G (r' + 1)))) (Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ (i : Q.x.G (r' + 1)).val)
        (1 - 2 * s)) rb Ra Rb hM fun i => ?_
    have h := hcD i (1 - 2 * s) (hsD i)
    rw [hZ] at h
    rw [← hRa i s, ← hRb i s, ← h]
    ring
  · intro s hs
    have hs0 : C₀ < s.re := by have := le_abs_self C₀; linarith
    have hsF : ∀ i, cF i < (2 * s).re := fun i => by
      have := le_abs_self (cF i); have := hFle i; have := abs_nonneg C₀
      simp only [Complex.mul_re]; norm_num; linarith
    rw [hPF s hs0, ← Finset.sum_coe_sort A, localFactor_inv, hdot s, mul_inv, ← _root_.zpow_neg]
    simp only [hv]
    refine mul_sum_mul_commonDenominator_eq (ι := A) ((Q.x.q : ℂ) ^ (-s)) K (q_cpow_ne hqx s) hK e1 M (fun i => w i) v
      (fun i => Q.flickerIntegral (fun h => W' (h * (i : Q.x.G (r' + 1)))) (Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ (i : Q.x.G (r' + 1)).val)
        (2 * s)) rb ra Ra Rb _ _ hM (fun i => ?_) (fun i => ?_)
    · have h := hcF i (2 * s) (hsF i)
      rwa [inert_eq] at h
    · have h := hfe i (2 * s)
      rw [hZ, inert_eq] at h
      rw [← hRa i s, ← hRb i s]
      linear_combination (((Q.x.q : ℂ) ^ (-s)) ^ (N i)) * h
  · intro s
    show Q.inertProportionalityFactor (fun i => (c i)⁻¹) (-j) lam ωP s = _
    rw [localFactor_inv, hdot s, mul_inv, ← _root_.zpow_neg]

end ArtinGaloisProofs.a5_x3
