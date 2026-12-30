import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.DoubleCosetEquivalence
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2

theorem theta_series_holds : CuspFormsFiniteSupport → AdelicPoissonSummation₂ → AdelicVectorChangeOfVariables → G0 → RiemannRochForAdelicFamily → ThetaSeriesTransformation := by
  intro hFS hPO hVC hG0 hRR ka K Om _ _ _ _ gen K0 om ψ k hFr N Φ Φ' hFT hAu
  obtain ⟨D₁, -, -, -, hΦ, -⟩ := id hFT
  obtain ⟨-, hPOΦ⟩ := hPO ka K Om gen K0 om ψ (k + 1) hFr (Fin (k + 1)) Φ
  obtain ⟨-, ⟨D₁', hΦ'⟩, -, -⟩ := hPOΦ Φ' hFT
  have hG := hG0 ka K Om gen K0 om ψ (k + 1) hFr
  by_cases hpl : ∃ V₀ : P ka K, 0 < V₀.deg
  swap
  · push Not at hpl
    refine ⟨1, fun d g φ _ _ hd _ => ?_⟩
    obtain ⟨D, hD, -⟩ := hd
    have h0 : D.deg = 0 := by
      unfold B.HDiv.deg
      exact Finset.sum_eq_zero fun V _ => by simp [Nat.le_zero.1 (hpl V)]
    exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  obtain ⟨V₀, he⟩ := hpl
  obtain ⟨t, ht⟩ := hFr.2.2.2.2.1.2.2.1 V₀
  have ht0 : t ≠ 0 := fun h => B.Voc_unif_ne_zero V₀ ht (by rw [h, map_zero])
  set tu : Kˣ := Units.mk0 t ht0 with htudef
  have htu : B.IsUnif V₀ (tu : K) := ht
  set E : ℤ := ((k + 1 : ℕ) : ℤ) * (V₀.deg : ℤ) with hEdef
  have hE : 0 < E := Int.mul_pos (by omega) (by exact_mod_cast he)
  set C : Set (Cls N (k + 1)) := {c | IsAdelicFamily (Quot.out c) ∧ (∃ r, 0 ≤ r ∧ r < E ∧ IsDeg (Quot.out c) r) ∧
    ∃ φ : Fam ka K (k + 1) → Om, IsCuspFormWithoutCentralCharacter N φ ∧ φ (Quot.out c) ≠ 0} with hC
  have hCfin : C.Finite := by
    refine (Set.Finite.biUnion (Set.finite_Ico (0 : ℤ) E) fun r _ => hFS ka K Om gen K0 om ψ (k + 1) hFr N r).subset ?_
    rintro c ⟨h1, ⟨r, h0, hr, hd⟩, h3⟩
    exact Set.mem_biUnion (x := r) ⟨h0, hr⟩ ⟨h1, hd, h3⟩
  have hthr : ∀ c ∈ C, ∀ᶠ n₁ in Filter.atTop,
      (∀ n ≤ -n₁, ∀ y, Φ (rv y (CentralElementAtPlace V₀ tu n * Quot.out c)) ≠ 0 → y = 0) ∧
      (∀ n, n₁ ≤ n → ∀ y, Φ' (mv (fun V => ((CentralElementAtPlace V₀ tu n * Quot.out c : Fam ka K (k + 1)) V)⁻¹.val) (cV y)) ≠ 0 → y = 0) := by
    rintro c ⟨h1, ⟨r, -, -, hd⟩, -⟩
    obtain ⟨n₀, hA, hB⟩ := exists_theta_vanishing_threshold hG0 hRR hFr V₀ tu htu Φ Φ' D₁ D₁' hΦ hΦ' (Quot.out c) h1 r hd
    exact Filter.eventually_atTop.2 ⟨n₀, fun n₁ hn₁ => ⟨fun n hn => hA n (by omega), fun n hn => hB n (by omega)⟩⟩
  obtain ⟨n₁, hn₁, hn₁0⟩ := (((Filter.eventually_all_finite hCfin).2 hthr).and (Filter.eventually_ge_atTop (0 : ℤ))).exists
  refine ⟨E * n₁, fun d g φ hφ hg hd hφg => ?_⟩
  have hdr : d = E * (d / E) + d % E := by
    first | exact (Int.emod_add_ediv d E).symm.trans (add_comm _ _) | exact (Int.mul_ediv_add_emod d E).symm
  have hr0 : 0 ≤ d % E := Int.emod_nonneg d hE.ne'
  have hrE : d % E < E := Int.emod_lt_of_pos d hE
  set n := d / E
  set r := d % E
  have hzA : ∀ m, IsAdelicFamily (CentralElementAtPlace V₀ tu m : Fam ka K (k + 1)) := fun m => isAdelicFamily_centralElementAtPlace V₀ tu m
  set g₀ := (CentralElementAtPlace V₀ tu (-n) : Fam ka K (k + 1)) * g with hg₀def
  have hg₀ : IsAdelicFamily g₀ := adelic_mul (hzA _) hg
  have hdg₀ : IsDeg g₀ r := by
    have := isDeg_mul_add₂ (isDeg_centralElementAtPlace V₀ tu htu (-n) (k := k + 1)) hd
    convert this using 1
    rw [hEdef] at hdr
    linear_combination (-1 : ℤ) * hdr
  have hφ₀ := cuspForm_central_translate V₀ tu n hφ
  have hback : (CentralElementAtPlace V₀ tu n : Fam ka K (k + 1)) * g₀ = g := by
    rw [hg₀def, ← mul_assoc, centralElementAtPlace_add, add_neg_cancel, centralElementAtPlace_zero, one_mul]
  have hN0 : 0 ≤ N := hφ.1
  have heq := equivalence_adelic_doubleCoset (hG.2.2 N hN0).1
  set c : Cls N (k + 1) := Quot.mk _ g₀ with hcdef
  have hrel : ∃ γ h, IsInPrincipalCongruenceLevel N h ∧ g₀ = cst γ * Quot.out c * h :=
    (heq.eqvGen_iff).1 (Quot.eqvGen_exact (Quot.out_eq c))
  obtain ⟨γ, h, hh, hg₀eq⟩ := hrel
  obtain ⟨γ', h', hh', hceq⟩ := heq.symm ⟨γ, h, hh, hg₀eq⟩
  have hcst : ∀ γ : GL (Fin (k + 1)) K, IsAdelicFamily (cst γ : Fam ka K (k + 1)) ∧ IsDeg (cst γ : Fam ka K (k + 1)) 0 := hG.2.1
  have hA1 : IsAdelicFamily (cst γ' * g₀) := adelic_mul (hcst γ').1 hg₀
  have hAdc : IsAdelicFamily (Quot.out c) := by rw [hceq]; exact adelic_mul hA1 (ad_of_kn hh')
  have hdc : IsDeg (Quot.out c) r := by
    rw [hceq]
    have := isDeg_mul_add₂ (isDeg_mul_add₂ (hcst γ').2 hdg₀) (isDeg_zero_of_kn hh')
    simpa using this
  have hcC : c ∈ C := by
    refine ⟨hAdc, ⟨r, hr0, hrE, hdc⟩, ⟨_, hφ₀, ?_⟩⟩
    have e1 := hφ₀.2.2.1 _ h' hA1 hh'
    have e2 := hφ₀.2.1 g₀ hg₀ γ'
    beta_reduce at e1 e2 ⊢
    rw [hceq, e1, e2, hback]
    exact hφg
  obtain ⟨hA, hB⟩ := hn₁ c hcC
  set c₀ := Quot.out c with hc₀def
  set g₁ := (CentralElementAtPlace V₀ tu n : Fam ka K (k + 1)) * c₀ with hg₁def
  have hgeq : g = cst γ * g₁ * h := by
    rw [← hback, hg₀eq, hg₁def]
    simp only [← mul_assoc]
    rw [centralElementAtPlace_mul_comm V₀ tu n (cst γ)]
  have hg₁ : IsAdelicFamily g₁ := adelic_mul (hzA n) hAdc
  have hΘ : Θ Φ g = Θ Φ g₁ := by
    rw [hgeq]; exact theta_const_mul_mul_congruence Φ N hAu γ g₁ h (adelic_mul (hcst γ).1 hg₁) hh
  have hdg₁ : IsDeg g₁ d := by
    have := isDeg_mul_add₂ (isDeg_centralElementAtPlace V₀ tu htu n (k := k + 1)) hdc
    convert this using 1
    rw [hEdef] at hdr
    linear_combination hdr
  refine ⟨fun hd₀ => ?_, fun hd₀ => ?_⟩
  · have hn : n₁ ≤ n := by
      by_contra hlt
      push Not at hlt
      have : E * (n + 1) ≤ E * n₁ := mul_le_mul_of_nonneg_left (by omega) hE.le
      linarith
    obtain ⟨hfin, hsum⟩ := theta_poisson_summation hPO hVC hFr Φ Φ' hFT g₁ hg₁ d hdg₁
    have hs1 : ∑ᶠ y, Φ' (mv (fun V => (g₁ V)⁻¹.val) (cV y)) = Φ' 0 := by
      rw [finsum_eq_single _ 0 (fun y hy => by_contra fun h0 => hy (hB n hn y h0))]
      congr 1
      funext i V
      simp [mv, cV]
    rw [finsum_eq_zero_term_add_finsum_ne_zero _ hfin, hs1] at hsum
    have h0 : rv 0 g₁ = 0 := by funext i V; simp [rv]
    rw [h0] at hsum
    rw [hΘ]
    show ∑ᶠ (y) (_ : y ≠ 0), Φ (rv y g₁) = _
    rw [eq_sub_iff_add_eq, add_comm]
    exact hsum
  · have hn : n ≤ -n₁ := by
      by_contra hlt
      push Not at hlt
      have : E * (-n₁ + 1) ≤ E * n := mul_le_mul_of_nonneg_left (by omega) hE.le
      linarith
    rw [hΘ]
    unfold Θ
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    rw [finsum_eq_if]
    split_ifs with hy
    · by_contra h0
      exact hy (hA n hn y h0)
    · rfl
end PadicSections.G.FunctionFieldLanglands.B2
