import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.RadialRange
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolynomialRepresentations.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

theorem latticeSumPointwiseBound_holds : LatticeSumPointwiseBound := by
  intro K _ _ N X η' η hη' hη φ hφ C' C A' A hC'k hC'c hCk hCc
  obtain ⟨⟨P, hP⟩, hpull⟩ := ArtinGalois.Z.pullM_holds ArtinGalois.Z.polHi_holds ArtinGalois.Z.polLo_holds ArtinGalois.Z.theta_decay_at_infinity_holds K N X
  set SA' := A'.image (fun g => (QuotientGroup.mk g : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out) with hSA'
  set SA := A.image (fun g => (QuotientGroup.mk g : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out) with hSA
  obtain ⟨smin, isMaximal_smul_of_isMaximal, hsmin, hsr⟩ := x_range X C' hC'k hC'c A'
  set K1 : Set X.H := (fun p : ℝ × X.H => p.1 • p.2) '' (Set.Icc smin isMaximal_smul_of_isMaximal ×ˢ C') with hyp195
  have hK1 : IsCompact K1 := (isCompact_Icc.prod hC'k).image (continuous_fst.smul continuous_snd)
  have hK1c : K1 ⊆ X.cone := by
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact cone_smul X (hC'c hp2) (lt_of_lt_of_le hsmin hp1.1)
  have hne : ∀ x ∈ X.cone, x ≠ 0 := fun x hx h => zero_not_cone X (h ▸ hx)
  have hxK1 : ∀ z ∈ Ray X C' A' ∩ DeterminantSlab₃ X, z.1 ∈ K1 := fun z hz =>
    ⟨(‖z.1‖, dir X z.1), ⟨hsr z hz, hz.1.2.1⟩, smul_dir X z.1 (hne _ hz.1.1)⟩
  have hη'b : ∀ a, ∃ B : ℝ, ∀ x ∈ K1, ‖η' x a‖ ≤ B := fun a =>
    IsCompact.exists_bound_of_continuousOn (f := fun x => η' x a) hK1 ((hη'.smooth a).continuousOn.mono hK1c)
  have hηb : ∀ a, ∃ B : ℝ, ∀ x ∈ C, ‖η x a‖ ≤ B := fun a =>
    IsCompact.exists_bound_of_continuousOn (f := fun x => η x a) hCk ((hη.smooth a).continuousOn.mono hCc)
  choose Bη' hBη' using hη'b
  choose Bη hBη using hηb
  set Bα := ∑ a ∈ SA', max (Bη' a) 0 with hBαdef
  set Bβ0 := ∑ a ∈ SA, max (Bη a) 0 with hBβdef
  have hBα0 : 0 ≤ Bα := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hBβ00 : 0 ≤ Bβ0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hBα' : ∀ a ∈ SA', ∀ x ∈ K1, ‖η' x a‖ ≤ Bα := fun a ha x hx =>
    (hBη' a x hx).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (f := fun a => max (Bη' a) 0) (fun _ _ => le_max_right _ _) ha))
  have hBβ' : ∀ a ∈ SA, ∀ x ∈ C, ‖η x a‖ ≤ Bβ0 := fun a ha x hx =>
    (hBη a x hx).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (f := fun a => max (Bη a) 0) (fun _ _ => le_max_right _ _) ha))
  obtain ⟨BL0, hBL0⟩ := (hK1.prod (isCompact_closedBall (0 : X.H) 1)).exists_bound_of_continuousOn
    ((dlog_contOn X).mono (Set.prod_mono hK1c (Set.subset_univ _)))
  set BL := max BL0 0 with hBLdef
  have hBL : ∀ x ∈ K1, ∀ y : X.ι ⊕ X.ι, ‖X.dlog x (vv X y).1‖ ≤ BL := fun x hx y =>
    (hBL0 (x, (vv X y).1) ⟨hx, mem_closedBall_zero_iff.2 (norm_vv_fst_le_one X y)⟩).trans (le_max_left _ _)
  set CH : Set (X.ι → X.ι → ℂ) := (fun p : X.H × X.H => (X.form p.1 p.2 : X.ι → X.ι → ℂ)) '' (K1 ×ˢ C)
    with hCHdef
  have hCHk : IsCompact CH := (hK1.prod hCk).image_of_continuousOn
    ((form_contOn X).mono (Set.prod_mono hK1c (Set.subset_univ _)))
  have hCHd : CH ⊆ Dom X.ι := by
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ArtinGaloisProofs.z6pull.form_dom X p.1 p.2 (hK1c hp1) (hCc hp2)
  obtain ⟨Bd0, hBd0⟩ := (hK1.prod ((hCk.union (isCompact_singleton (x := (0 : X.H)))).prod
      (isCompact_closedBall (0 : X.H × X.H) 1))).exists_bound_of_continuousOn
    ((dform_contOn X).mono (Set.prod_mono hK1c (Set.subset_univ _)))
  set Bd := max Bd0 0 with hBddef
  have hBd : 0 ≤ Bd := le_max_right _ _
  have hdf : ∀ x ∈ K1, ∀ x0 ∈ C ∪ {0}, ∀ w : X.H × X.H, ‖w‖ ≤ 1 → ‖X.formDerivative x x0 w‖ ≤ Bd :=
    fun x hx x0 hx0 w hw => (hBd0 (x, x0, w) ⟨hx, hx0, mem_closedBall_zero_iff.2 hw⟩).trans (le_max_left _ _)
  have hAb : ∀ x ∈ K1, ∀ x0 ∈ C, ∀ t : ℝ, 0 < t → ∀ τ (i j m : X.ι),
      ‖(fun k => X.formDerivative x (t • x0) (wT X τ k)) i j m‖ ≤ 2 * Bd * (1 + t) := by
    intro x hx x0 hx0 t ht τ i j m
    have hw : ‖wT X τ i‖ ≤ 1 := norm_vv_le_one X _
    have h1 := hdf x hx 0 (Or.inr (Set.mem_singleton _)) _ hw
    have h2 := hdf x hx x0 (Or.inl hx0) _ hw
    have e1 : ‖X.formDerivative x 0 (wT X τ i) j m‖ ≤ Bd :=
      (norm_le_pi_norm (X.formDerivative x 0 (wT X τ i) j) m).trans ((norm_le_pi_norm _ j).trans h1)
    have e2 : ‖X.formDerivative x x0 (wT X τ i) j m‖ ≤ Bd :=
      (norm_le_pi_norm (X.formDerivative x x0 (wT X τ i) j) m).trans ((norm_le_pi_norm _ j).trans h2)
    show ‖X.formDerivative x (t • x0) (wT X τ i) j m‖ ≤ _
    rw [dform_aff]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    calc ‖X.formDerivative x 0 (wT X τ i) j m + t • (X.formDerivative x x0 (wT X τ i) j m - X.formDerivative x 0 (wT X τ i) j m)‖
        ≤ Bd + t * (Bd + Bd) := by
          refine (norm_add_le _ _).trans (add_le_add e1 ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add e2 e1)) ht.le
      _ ≤ 2 * Bd * (1 + t) := by nlinarith
  have hlat := fun q : FiniteAdelicGeneralLinear₂ K N × FiniteAdelicGeneralLinear₂ K N × X.δ × X.δ => main_lat
    (X.frac P φ q.1 q.2.1 (Pi.single q.2.2.1 1) (Pi.single q.2.2.2 1))
    (hpull P φ q.1 q.2.1 (Pi.single q.2.2.1 1) (Pi.single q.2.2.2 1) hP hφ).1 hCHd hCHk (2 * Bd) (by positivity)
  choose p M0 hM0 using hlat
  set T := SA' ×ˢ SA ×ˢ (Finset.univ : Finset X.δ) ×ˢ (Finset.univ : Finset X.δ) with hTdef
  set pA := ∑ q ∈ T, p q with hpA
  set MA := ∑ q ∈ T, M0 q with hMA
  have hGM : ∀ M, MA ≤ M → ∃ G : ℝ, 0 ≤ G ∧ ∀ q ∈ T, ∀ H ∈ CH, ∀ t : ℝ, 0 < t →
      ∀ A : X.ι → X.ι → X.ι → ℂ, (∀ i j m, ‖A i j m‖ ≤ 2 * Bd * (1 + t)) →
      ∑' y : X.ι → ℂ, (if y = 0 then 0 else
        ‖gT (X.frac P φ q.1 q.2.1 (Pi.single q.2.2.1 1) (Pi.single q.2.2.2 1)) (t • H) A y‖ₑ) ≤
        ENNReal.ofReal (G * (1 + t) ^ pA * (t ^ M)⁻¹) := by
    intro M hM
    have hex : ∀ q, ∃ Cq : ℝ, 0 ≤ Cq ∧ (q ∈ T → ∀ H ∈ CH, ∀ t : ℝ, 0 < t →
        ∀ A : X.ι → X.ι → X.ι → ℂ, (∀ i j m, ‖A i j m‖ ≤ 2 * Bd * (1 + t)) →
        ∑' y : X.ι → ℂ, (if y = 0 then 0 else
          ‖gT (X.frac P φ q.1 q.2.1 (Pi.single q.2.2.1 1) (Pi.single q.2.2.2 1)) (t • H) A y‖ₑ) ≤
          ENNReal.ofReal (Cq * (1 + t) ^ p q * (t ^ M)⁻¹)) := by
      intro q
      by_cases hq : q ∈ T
      · obtain ⟨Cq, hCq0, hCq⟩ := hM0 q M
          ((Finset.single_le_sum (f := M0) (fun _ _ => Nat.zero_le _) hq).trans hM)
        exact ⟨Cq, hCq0, fun _ => hCq⟩
      · exact ⟨0, le_rfl, fun h => absurd h hq⟩
    choose Cq hCq0 hCq using hex
    refine ⟨∑ q ∈ T, Cq q, Finset.sum_nonneg fun q _ => hCq0 q, fun q hq H hH t ht A hA => ?_⟩
    refine (hCq q hq H hH t ht A hA).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Cq q ≤ ∑ q ∈ T, Cq q := Finset.single_le_sum (fun q _ => hCq0 q) hq
    have h2 : (1 + t) ^ p q ≤ (1 + t) ^ pA :=
      pow_le_pow_right₀ (by linarith) (Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) hq)
    have h3 : 0 ≤ (t ^ M)⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity)
      (Finset.sum_nonneg fun q _ => hCq0 q)) h3
  set L := N * X.Φ.card with hLdef
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast L_pos X
  set D := Module.finrank ℝ X.H with hDdef
  obtain ⟨Dm0, hDm0⟩ := hCk.exists_bound_of_continuousOn (continuous_setup_dete X).continuousOn
  set Dm := max Dm0 1 with hDmdef
  set Am := ∑ a ∈ SA, Setup.adet a + 1 with hAmdef
  have hDm : 0 < Dm := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hAm0 : 0 < Am := by
    have := Finset.sum_nonneg fun b (_ : b ∈ SA) => (adelicDet_positive b).le; linarith
  obtain ⟨NT, hNT⟩ : ∃ NT : ℝ, NT = ∑ _τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q), ∑ _i : X.δ, ∑ _j : X.δ, (1 : ℝ) :=
    ⟨_, rfl⟩
  have hNT0 : 0 ≤ NT := by rw [hNT]; positivity
  have hNTG : ∀ G0 : ℝ, (∑ _τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q), ∑ _i : X.δ, ∑ _j : X.δ, G0) =
      NT * G0 := fun G0 => by rw [hNT, Finset.sum_mul]; simp only [Finset.sum_mul, one_mul]
  set wmin := (1 + max isMaximal_smul_of_isMaximal 0) ^ (-((D : ℝ) + 1)) with hwmin
  have hwmin0 : 0 < wmin := Real.rpow_pos_of_pos (by positivity) _
  have hwt : ∀ y : X.H, wt X y = ((1 + ‖y‖) ^ (D + 1))⁻¹ := by
    intro y; unfold wt
    rw [Real.rpow_neg (by positivity), show ((Module.finrank ℝ X.H : ℝ) + 1) = ((D + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
  refine ⟨(X.q : ℝ) + MA + 1, fun s hs => ?_⟩
  have hsre : 0 < s.re := by
    have : (0 : ℝ) ≤ X.q + MA := by positivity
    linarith
  set a := (L : ℝ) * s.re with hadef
  have ha1 : (X.q : ℝ) + MA ≤ a := by nlinarith
  set E2 := MA + ⌈a⌉₊ + pA + D + 1 with hE2
  obtain ⟨G1, hG10, hG1⟩ := hGM MA le_rfl
  obtain ⟨G2, hG20, hG2⟩ := hGM E2 (by omega)
  set Kc := (Dm * Am) ^ s.re * (‖c0 X‖ * BL * Bα * Bβ0 * NT * (G1 + G2)) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨Kc * (2 ^ pA * 2 ^ (D + 1)) / wmin, fun w hw => ?_⟩
  obtain ⟨hw1, hw2⟩ := hw
  have hxK := hxK1 w.1 hw1
  have ha0 : w.1.2.out ∈ SA' := rep_mem X C' A' w.1 hw1.1
  have ha1' : w.2.2.out ∈ SA := rep_mem X C A w.2 hw2
  have hx'c : w.2.1 ∈ X.cone := hw2.1
  set t := ‖w.2.1‖ with htdef
  set x0 := dir X w.2.1 with hyp514
  have ht : 0 < t := norm_pos_iff.2 (hne _ hx'c)
  have hx0C : x0 ∈ C := hw2.2.1
  have hx0c := hCc hx0C
  have hx'eq : t • x0 = w.2.1 := smul_dir X w.2.1 (hne _ hx'c)
  have hm1 : 1 ≤ X.m w.1 := hw1.2.1
  have hm2 : X.m w.2 = t ^ L * (X.detProduct₂ x0 * Setup.adet w.2.2.out) := by
    unfold Setup.m; rw [← hx'eq, coneDet_smul_card]; ring
  have hD1 : X.detProduct₂ x0 ≤ Dm := by
    have := hDm0 _ hx0C; rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hA1 : Setup.adet w.2.2.out ≤ Am :=
    (Finset.single_le_sum (fun b _ => (adelicDet_positive b).le) ha1').trans (by linarith)
  have hm2p : 0 < X.m w.2 := by
    rw [hm2]; exact mul_pos (pow_pos ht L) (mul_pos (zero_lt_coneDeterminant X x0 hx0c) (adelicDet_positive _))
  have hr0 : 0 < X.m w.2 / X.m w.1 := div_pos hm2p (by linarith)
  have hrle : X.m w.2 / X.m w.1 ≤ t ^ L * (Dm * Am) := by
    rw [div_le_iff₀ (by linarith), hm2]
    have h1 : X.detProduct₂ x0 * Setup.adet w.2.2.out ≤ Dm * Am :=
      mul_le_mul hD1 hA1 (adelicDet_positive _).le hDm.le
    have h2 : 0 ≤ t ^ L * (Dm * Am) := by positivity
    calc t ^ L * (X.detProduct₂ x0 * Setup.adet w.2.2.out) ≤ t ^ L * (Dm * Am) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg ht.le L)
      _ ≤ t ^ L * (Dm * Am) * X.m w.1 := le_mul_of_one_le_right h2 hm1
  have hratio : ‖((X.m w.2 / X.m w.1 : ℝ) : ℂ) ^ s‖ₑ ≤ ENNReal.ofReal ((t ^ L * (Dm * Am)) ^ s.re) := by
    rw [← ofReal_norm, Complex.norm_cpow_eq_rpow_re_of_pos hr0]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr0.le hrle hsre.le)
  have hrw : (t ^ L * (Dm * Am)) ^ s.re = t ^ a * (Dm * Am) ^ s.re := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have key : ∀ (M : ℕ) (G : ℝ), 0 ≤ G → G ≤ G1 + G2 → (∀ q ∈ T, ∀ H ∈ CH, ∀ t : ℝ, 0 < t →
      ∀ A : X.ι → X.ι → X.ι → ℂ, (∀ i j m, ‖A i j m‖ ≤ 2 * Bd * (1 + t)) →
      ∑' y : X.ι → ℂ, (if y = 0 then 0 else
        ‖gT (X.frac P φ q.1 q.2.1 (Pi.single q.2.2.1 1) (Pi.single q.2.2.2 1)) (t • H) A y‖ₑ) ≤
        ENNReal.ofReal (G * (1 + t) ^ pA * (t ^ M)⁻¹)) →
      t ^ a * (t⁻¹) ^ X.q * (1 + t) ^ pA * (t ^ M)⁻¹ ≤ 2 ^ pA * 2 ^ (D + 1) * ((1 + t) ^ (D + 1))⁻¹ →
      ∑' l, ‖term X φ η' η s l w‖ₑ ≤ ENNReal.ofReal (Kc * (2 ^ pA * 2 ^ (D + 1)) / wmin * (wt X w.1.1 * wt X w.2.1)) := by
    intro M G hG0 hGle hG hfin
    have hα : ∀ vs : Fin X.q' → X.H, (∀ k, ‖vs k‖ ≤ 1) → ‖η' w.1.1 w.1.2.out vs‖ ≤ Bα := by
      intro vs hvs
      have hv : ‖vs‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 hvs
      refine ((η' w.1.1 w.1.2.out).le_opNorm_mul_pow_of_le hv).trans ?_
      rw [one_pow, mul_one]; exact hBα' _ ha0 _ hxK
    have hβ : ∀ vs : Fin X.q → X.H, (∀ k, ‖vs k‖ ≤ 1) → ‖η (t • x0) w.2.2.out vs‖ ≤ Bβ0 * (t⁻¹) ^ X.q := by
      intro vs hvs
      have hv : ‖t⁻¹ • vs‖ ≤ t⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)]
        exact mul_le_of_le_one_right (inv_pos.2 ht).le ((pi_norm_le_iff_of_nonneg zero_le_one).2 hvs)
      have e : η (t • x0) w.2.2.out vs = η x0 w.2.2.out (t⁻¹ • vs) := by
        rw [← hη.scale t ht x0 hx0c w.2.2.out (t⁻¹ • vs), smul_inv_smul₀ ht.ne']
      rw [e]
      refine ((η x0 w.2.2.out).le_opNorm_mul_pow_of_le hv).trans ?_
      exact mul_le_mul_of_nonneg_right (hBβ' _ ha1' _ hx0C) (by positivity)
    have hps := pt_sum X P hP φ w.1.2.out w.2.2.out w.1.1 x0 (hK1c hxK) hx0c t ht (η' w.1.1 w.1.2.out)
      (η (t • x0) w.2.2.out) BL Bα (Bβ0 * (t⁻¹) ^ X.q) (G * (1 + t) ^ pA * (t ^ M)⁻¹) (le_max_right _ _) hBα0
      (by positivity) (by positivity) (hBL _ hxK) hα hβ
      (fun τ i j => hG (w.1.2.out, w.2.2.out, i, j) (by rw [hTdef]; exact Finset.mem_product.2 ⟨ha0, Finset.mem_product.2 ⟨ha1', Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩) _
        ⟨(w.1.1, x0), ⟨hxK, hx0C⟩, rfl⟩ t ht _ (hAb _ hxK x0 hx0C t ht τ))
    rw [hx'eq, hNTG] at hps
    have hsplit : ∀ l, ‖term X φ η' η s l w‖ₑ = ‖((X.m w.2 / X.m w.1 : ℝ) : ℂ) ^ s‖ₑ *
        ‖φ (w.1.2.out⁻¹ * iK K N l * w.2.2.out).val * X.ker w.1.1 w.2.1 l (η' w.1.1 w.1.2.out)
          (η w.2.1 w.2.2.out)‖ₑ := by
      intro l
      unfold term
      rw [← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    rw [tsum_congr hsplit, ENNReal.tsum_mul_left]
    refine (mul_le_mul' hratio hps).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hrw, hwt w.2.1, ← htdef]
    have hwx : wmin ≤ wt X w.1.1 := by
      unfold wt
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith [(Nat.cast_nonneg D : (0:ℝ) ≤ D)])
      have := (hsr w.1 hw1).2
      linarith [le_max_left isMaximal_smul_of_isMaximal 0]
    have hP0 : 0 ≤ ((1 + t) ^ (D + 1))⁻¹ := by positivity
    calc t ^ a * (Dm * Am) ^ s.re * (‖c0 X‖ * BL * Bα * (Bβ0 * (t⁻¹) ^ X.q) * (NT * (G * (1 + t) ^ pA * (t ^ M)⁻¹)))
        = ((Dm * Am) ^ s.re * (‖c0 X‖ * BL * Bα * Bβ0 * NT * G)) *
          (t ^ a * (t⁻¹) ^ X.q * (1 + t) ^ pA * (t ^ M)⁻¹) := by ring
      _ ≤ Kc * (2 ^ pA * 2 ^ (D + 1) * ((1 + t) ^ (D + 1))⁻¹) := by
          refine mul_le_mul ?_ hfin (by positivity) hKc0
          rw [hKc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hGle (by positivity)
      _ = Kc * (2 ^ pA * 2 ^ (D + 1)) / wmin * (wmin * ((1 + t) ^ (D + 1))⁻¹) := by
          field_simp
      _ ≤ Kc * (2 ^ pA * 2 ^ (D + 1)) / wmin * (wt X w.1.1 * ((1 + t) ^ (D + 1))⁻¹) := by
          gcongr
  rcases le_total t 1 with h | h
  · exact key MA G1 hG10 (by linarith) hG1 (fin1 a X.q MA pA D t ht h ha1)
  · refine key E2 G2 hG20 (by linarith) hG2 (fin2 a X.q E2 pA D t h ?_)
    have := Nat.le_ceil a
    rw [hE2]; push_cast; linarith

end ArtinGaloisProofs.ThetaIntegralUnfolding
