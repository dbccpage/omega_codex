import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LatticeLevels
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertSplitRootExchange
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL ArtinGalois.EllipticWhittakerLocal.QS

theorem q_gt (x : LocalCorrespondence.LF) : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem cross (q : ℕ) (hq : 1 < q) (f : ℂ → ℂ) (a b a' b' : Polynomial ℂ) (C : ℝ)
    (h : ∀ s : ℂ, s.re < C → f s * b.eval ((q : ℂ) ^ (-s)) = a.eval ((q : ℂ) ^ (-s)))
    (h' : ∀ s : ℂ, s.re < C → f s * b'.eval ((q : ℂ) ^ (-s)) = a'.eval ((q : ℂ) ^ (-s))) :
    a * b' = a' * b := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hl : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  refine Set.Infinite.mono ?_ ((Set.Ioi_infinite (max 1 (Real.exp (-C * Real.log (q : ℝ))))).image
    Complex.ofReal_injective.injOn)
  rintro X ⟨t, ht, rfl⟩
  obtain ⟨ht1, ht2⟩ := max_lt_iff.1 (Set.mem_Ioi.1 ht)
  have ht0 : 0 < t := lt_trans one_pos ht1
  have hlt : -C * Real.log (q : ℝ) < Real.log t := (Real.lt_log_iff_exp_lt ht0).2 ht2
  set u : ℝ := -(Real.log t / Real.log (q : ℝ))
  have hu : u < C := by
    show -(Real.log t / Real.log (q : ℝ)) < C
    rw [neg_lt, lt_div_iff₀ hl]; exact hlt
  have hx : (q : ℂ) ^ (-(u : ℂ)) = (t : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [Real.rpow_def_of_pos (by linarith)]
    simp only [u, neg_neg]
    rw [mul_div_cancel₀ _ hl.ne', Real.exp_log ht0]
  have e1 := h (u : ℂ) (by simpa using hu)
  have e2 := h' (u : ℂ) (by simpa using hu)
  rw [hx] at e1 e2
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, ← e1, ← e2]
  ring

theorem reduced (a b a' b' : Polynomial ℂ) (hb : b ≠ 0) (h : IsCoprime a b)
    (h' : IsCoprime a' b') (e : a * b' = a' * b) :
    ∃ u : Polynomial ℂ, IsUnit u ∧ a' = a * u ∧ b' = b * u := by
  obtain ⟨v, hv⟩ : b ∣ b' := h.symm.dvd_of_dvd_mul_left ⟨a', by rw [e, mul_comm]⟩
  have d' : b' ∣ b := h'.symm.dvd_of_dvd_mul_left ⟨a, by rw [← e, mul_comm]⟩
  refine ⟨v, ?_, ?_, hv⟩
  · obtain ⟨w, hw⟩ := d'
    have h1 : b * (v * w) = b * 1 := by rw [← mul_assoc, ← hv, ← hw, mul_one]
    exact IsUnit.of_mul_eq_one w (mul_left_cancel₀ hb h1)
  · apply mul_left_cancel₀ hb
    rw [mul_comm b a', ← e, hv]; ring

theorem core (q : ℕ) (hq : 1 < q) (mean pa pb d3 : ℂ → ℂ) (C' : ℝ) (PV PF : ℕ → ℂ → ℂ) (L₀ : ℕ)
    (hm : ∀ L, L₀ ≤ L → ∃ C : ℝ, ∀ s : ℂ, s.re < C → PV L s = mean s)
    (hx : ∀ L : ℕ, ∃ (A B : Polynomial ℂ) (d : ℕ), B ≠ 0 ∧ IsCoprime A (B * Polynomial.X ^ d) ∧
      (∃ C : ℝ, ∀ s : ℂ, s.re < C →
        PV L s * B.eval ((q : ℂ) ^ (-s)) * ((q : ℂ) ^ (-s)) ^ d = A.eval ((q : ℂ) ^ (-s))) ∧
      ∀ s : ℂ, C' < s.re → pa s * PF L s * B.eval ((q : ℂ) ^ (-s)) * ((q : ℂ) ^ (-s)) ^ d =
        d3 s * A.eval ((q : ℂ) ^ (-s)) * pb s) :
    ∃ ha hb : Polynomial ℂ, hb ≠ 0 ∧
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → mean s * hb.eval ((q : ℂ) ^ (-s)) = ha.eval ((q : ℂ) ^ (-s))) ∧
      ∀ s : ℂ, C' < s.re → ∀ y d1 : ℂ, d1 ≠ 0 → Tendsto (fun L => PF L s) atTop (𝓝 (y / d1)) →
        pa s * y * hb.eval ((q : ℂ) ^ (-s)) = d1 * d3 s * ha.eval ((q : ℂ) ^ (-s)) * pb s := by
  have key : ∀ L, L₀ ≤ L → ∃ a b : Polynomial ℂ, b ≠ 0 ∧ IsCoprime a b ∧
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → mean s * b.eval ((q : ℂ) ^ (-s)) = a.eval ((q : ℂ) ^ (-s))) ∧
      ∀ s : ℂ, C' < s.re → pa s * PF L s * b.eval ((q : ℂ) ^ (-s)) =
        d3 s * a.eval ((q : ℂ) ^ (-s)) * pb s := by
    intro L hL
    obtain ⟨A, B, d, hB, hc, ⟨C₁, h1⟩, h2⟩ := hx L
    obtain ⟨C₂, h3⟩ := hm L hL
    refine ⟨A, B * Polynomial.X ^ d, mul_ne_zero hB (pow_ne_zero _ Polynomial.X_ne_zero), hc,
      ⟨min C₁ C₂, fun s hs => ?_⟩, fun s hs => ?_⟩
    · rw [← h1 s (lt_of_lt_of_le hs (min_le_left _ _)), h3 s (lt_of_lt_of_le hs (min_le_right _ _)),
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc]
    · rw [← h2 s hs, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← mul_assoc]
  obtain ⟨ha, hb, hb0, hco, ⟨C, hC⟩, -⟩ := key L₀ le_rfl
  refine ⟨ha, hb, hb0, ⟨C, hC⟩, fun s hs y d1 hd ht => ?_⟩
  have ev : ∀ᶠ L in atTop, pa s * PF L s * hb.eval ((q : ℂ) ^ (-s)) =
      d3 s * ha.eval ((q : ℂ) ^ (-s)) * pb s := by
    filter_upwards [eventually_ge_atTop L₀] with L hL
    obtain ⟨a, b, hb1, hco1, ⟨C₁, h1⟩, h2⟩ := key L hL
    obtain ⟨u, hu, rfl, rfl⟩ := reduced ha hb a b hb0 hco hco1
      (cross q hq mean ha hb a b (min C C₁) (fun z hz => hC z (lt_of_lt_of_le hz (min_le_left _ _)))
        (fun z hz => h1 z (lt_of_lt_of_le hz (min_le_right _ _))))
    have hu0 : u.eval ((q : ℂ) ^ (-s)) ≠ 0 := (hu.map (Polynomial.evalRingHom _)).ne_zero
    refine mul_right_cancel₀ hu0 ?_
    have := h2 s hs
    simp only [Polynomial.eval_mul] at this
    linear_combination this
  have h := tendsto_nhds_unique (((ht.const_mul (pa s)).mul_const (hb.eval ((q : ℂ) ^ (-s)))).congr' ev)
    tendsto_const_nhds
  calc pa s * y * hb.eval ((q : ℂ) ^ (-s)) = d1 * (pa s * (y / d1) * hb.eval ((q : ℂ) ^ (-s))) := by
        field_simp
    _ = _ := by rw [h]; ring

def lev (N L i : ℕ) : ℕ := (i + 1) * (2 * L + N)

theorem lev_zero (N L : ℕ) : lev N L 0 = 2 * L + N := by simp [lev]

theorem lev_succ (N L i : ℕ) : lev N L (i + 1) = lev N L i + (2 * L + N) := by simp only [lev]; ring

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem lam_ne (Q : QL G) {a : LocalCorrespondence.ArtinMapFamily} {εf : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} {lam : ℂ}
    (hL : LocalCorrespondence.IsLocalLanglandsData a εf rr) (hLam : Q.Lam εf lam) : lam ≠ 0 := by
  obtain ⟨D', U, V, -, -, -, -, rfl⟩ := hLam
  exact div_ne_zero (hL.2.1.ne _ _ _ _) (hL.2.1.ne _ _ _ _)

theorem scalarFactor_ne_zero (Q : QL G) (c : Fin 3 → kˣ) (j : ℤ) {lam : ℂ} (hl : lam ≠ 0) (ωP : Q.x.Kˣ →* ℂˣ) (s : ℂ) :
    Q.inertProportionalityFactor c j lam ωP s ≠ 0 := by
  simp [QL.inertProportionalityFactor, Complex.cpow_eq_zero_iff, hl, zpow_ne_zero]

theorem scalarFactor_mul (Q : QL G) (c c' : Fin 3 → kˣ) (j j' : ℤ) {lam : ℂ} (hl : lam ≠ 0) (ωP : Q.x.Kˣ →* ℂˣ) (s : ℂ) :
    Q.inertProportionalityFactor (c * c') (j + j') lam ωP s = Q.inertProportionalityFactor c j lam ωP s * Q.inertProportionalityFactor c' j' lam ωP s := by
  simp only [QL.inertProportionalityFactor, Pi.mul_apply, map_mul, Units.val_mul, norm_mul, zpow_add₀ hl, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  ring

theorem split_scalarFactor_ne_zero (Q : QS G) (c : Fin 3 → kˣ) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ) (s : ℂ) : Q.splitProportionalityFactor c ω₁ ω₂ s ≠ 0 := by
  simp [QS.splitProportionalityFactor, Complex.cpow_eq_zero_iff]

theorem ofReal_mul_mul_mul_cpow (a a' b b' : ℝ) (w : ℂ) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    ((a * a' * (b * b') : ℝ) : ℂ) ^ w = ((a * b : ℝ) : ℂ) ^ w * ((a' * b' : ℝ) : ℂ) ^ w := by
  rw [mul_mul_mul_comm, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (mul_nonneg ha hb) (mul_nonneg ha' hb')]

theorem split_scalarFactor_mul (Q : QS G) (c c' : Fin 3 → kˣ) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ) (s : ℂ) :
    Q.splitProportionalityFactor (c * c') ω₁ ω₂ s = Q.splitProportionalityFactor c ω₁ ω₂ s * Q.splitProportionalityFactor c' ω₁ ω₂ s := by
  simp only [QS.splitProportionalityFactor, Pi.mul_apply, map_mul, Units.val_mul, norm_mul]
  rw [ofReal_mul_mul_mul_cpow _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _),
    ofReal_mul_mul_mul_cpow _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)]
  ring

theorem inert (h1 : InertRootExchangeUnfolding (F := F) (k := k)) (h3 : InertFoldingCoprime (F := F) (k := k)) (h4 : InertMeanIdentityLatticeLevels (F := F) (k := k))
    (hT : TestAvgISt (F := F) (k := k)) (m r' : ℕ) (hodd : Odd (m + 1)) (hr : 2 * (r' + 1) < m + 1) :
    InertLocalIdentityUniform G m r' := by
  intro Q a εf rr lam hL hlam hnx hny
  obtain ⟨c₁, j₁, M₁, H1⟩ := h1 G m r' hodd hr Q a εf rr lam hL hlam hnx hny
  obtain ⟨c₃, j₃, C₃, H3⟩ := h3 G m r' hodd hr Q a εf rr lam hL hlam hnx hny
  refine ⟨c₁ * c₃, j₁ + j₃, max M₁ (C₃ + 1), ?_⟩
  intro ω Φ E hΦ hU σ' ωP hg hexp hcc pa pb descentField2 V hV hVc hVm hHH hE W' hW hsp
  obtain ⟨L₁, K1⟩ := H1 ω Φ hΦ σ' ωP hg hexp hcc V hV hVc hVm hHH W' hW hsp
  obtain ⟨L₄, K4⟩ := h4 G m r' hodd hr Q a εf rr hL hnx hny ω Φ E hΦ hU σ' hg hexp V hV hVc hVm hE W' hW hsp
  obtain ⟨ha, hb, hb0, hmean, hlim⟩ := core Q.x.q (q_gt Q.x) _ _ _ _ C₃ _ _ L₄
    (fun L hL₄ => K4 L (lev (L₁ + L₄) L) hL₄ (by rw [lev_zero]; omega) (fun i => by rw [lev_succ]; omega))
    (fun L => H3 ω _ (hT G Q m r' ω Φ hΦ L (lev (L₁ + L₄) L)) σ' ωP hg hexp hcc pa pb descentField2 W' hW)
  refine ⟨ha, hb, hb0, hmean, fun s hs => ?_⟩
  obtain ⟨hs1, hs3⟩ := max_le_iff.1 hs
  obtain ⟨J, hJ, ht⟩ := K1 (fun L => lev (L₁ + L₄) L)
    (fun L => ⟨by rw [lev_zero]; omega, fun i => by rw [lev_succ]; omega⟩) s hs1
  refine ⟨J, hJ, ?_⟩
  rw [scalarFactor_mul Q c₁ c₃ j₁ j₃ (lam_ne Q hL hlam) ωP s]
  exact hlim s (by linarith) J _ (scalarFactor_ne_zero Q c₁ j₁ (lam_ne Q hL hlam) ωP s) ht

theorem split (h1 : SplitRootExchangeUnfolding (F := F) (k := k)) (h3 : SplitFoldingCoprime (F := F) (k := k)) (h4 : SplitMeanIdentityLatticeLevels (F := F) (k := k))
    (hT : TestAvgSSt (F := F) (k := k)) (m r' : ℕ) (hodd : Odd (m + 1)) (hr : 2 * (r' + 1) < m + 1) :
    SplitLocalIdentityUniform G m r' := by
  intro Q a εf rr hL hn hny
  obtain ⟨c₁, M₁, H1⟩ := h1 G m r' hodd hr Q a εf rr hL hn hny
  obtain ⟨c₃, C₃, H3⟩ := h3 G m r' hodd hr Q a εf rr hL hn hny
  refine ⟨c₁ * c₃, max M₁ (C₃ + 1), ?_⟩
  intro ω Φ E hΦ hU σ₁ σ₂ ω₁ ω₂ hg₁ hg₂ he₁ he₂ hc₁ hc₂ V hV hVc hVm hHH pa pb descentField2 hE W₁ hW₁ W₂ hW₂ hsp₁ hsp₂
  obtain ⟨L₁, K1⟩ := H1 ω Φ hΦ σ₁ σ₂ ω₁ ω₂ hg₁ hg₂ he₁ he₂ hc₁ hc₂ V hV hVc hVm hHH W₁ hW₁ W₂ hW₂ hsp₁ hsp₂
  obtain ⟨L₄, K4⟩ := h4 G m r' hodd hr Q a εf rr hL hn hny ω Φ E hΦ hU σ₁ σ₂ hg₁ hg₂ he₁ he₂ V hV hVc hVm hE
    W₁ hW₁ W₂ hW₂ hsp₁ hsp₂
  obtain ⟨ha, hb, hb0, hmean, hlim⟩ := core Q.x.q (q_gt Q.x) _ _ _ _ C₃ _ _ L₄
    (fun L hL₄ => K4 L (lev (L₁ + L₄) L) hL₄ (by rw [lev_zero]; omega) (fun i => by rw [lev_succ]; omega))
    (fun L => H3 ω _ (hT G Q m r' ω Φ hΦ L (lev (L₁ + L₄) L)) σ₁ σ₂ ω₁ ω₂ hg₁ hg₂ he₁ he₂ hc₁ hc₂ pa pb descentField2
      W₁ hW₁ W₂ hW₂)
  refine ⟨ha, hb, hb0, hmean, fun s hs => ?_⟩
  obtain ⟨hs1, hs3⟩ := max_le_iff.1 hs
  obtain ⟨J, hJ, ht⟩ := K1 (fun L => lev (L₁ + L₄) L)
    (fun L => ⟨by rw [lev_zero]; omega, fun i => by rw [lev_succ]; omega⟩) s hs1
  refine ⟨J, hJ, ?_⟩
  rw [split_scalarFactor_mul Q c₁ c₃ ω₁ ω₂ s]
  exact hlim s (by linarith) J _ (split_scalarFactor_ne_zero Q c₁ ω₁ ω₂ s) ht

end ArtinGaloisProofs.InertSplitRootExchange

theorem ArtinGalois.EllipticWhittakerLocal.localIdentityOfLatticeMeans_holds : ArtinGalois.EllipticWhittakerLocal.LocalIdentityOfLatticeMeans := by
  intro F k _ _ _ _ _ h1 h3 h4 hs1 hs3 hs4 hT hTS G m r' hodd hr
  exact ⟨ArtinGaloisProofs.InertSplitRootExchange.inert h1 h3 h4 hT m r' hodd hr, ArtinGaloisProofs.InertSplitRootExchange.split hs1 hs3 hs4 hTS m r' hodd hr⟩
