import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.Classes

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinMajorant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.BigCellClasses (unipotent_mul_block_mem_parabolic)

theorem arith (C c K X h Y e : ℝ) (B s R : ℕ) (hR : B + s ≤ R) (C0 : 0 ≤ C) (c0 : 0 ≤ c) (K0 : 0 ≤ K) (X1 : 1 ≤ X) (h0 : 0 ≤ h) (Y0 : 0 ≤ Y) (e0 : 0 ≤ e) (he : X * e ≤ c * Y) :
    C * (K * X * h) ^ B * e ^ R ≤ C * K ^ B * c ^ R * (X ^ s)⁻¹ * (h ^ B * Y ^ R) := by
  have X0 : 0 < X := lt_of_lt_of_le one_pos X1
  have e1 : e ≤ c * Y / X := by rw [le_div_iff₀ X0]; linarith
  have e2 : e ^ R ≤ (c * Y) ^ R / X ^ R := by rw [← div_pow]; exact pow_le_pow_left₀ e0 e1 R
  have e3 : X ^ B / X ^ R ≤ (X ^ s)⁻¹ := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hR
    rw [div_le_iff₀ (by positivity), pow_add, pow_add]
    have : 1 ≤ X ^ t := one_le_pow₀ X1
    have x1 : 0 < X ^ s := by positivity
    have x2 : 0 ≤ X ^ B := by positivity
    field_simp
    nlinarith
  calc C * (K * X * h) ^ B * e ^ R ≤ C * (K * X * h) ^ B * ((c * Y) ^ R / X ^ R) := mul_le_mul_of_nonneg_left e2 (by positivity)
    _ = C * K ^ B * c ^ R * (X ^ B / X ^ R) * (h ^ B * Y ^ R) := by rw [mul_pow, mul_pow, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e3 (by positivity)) (by positivity)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → GodementJacquet.St_ht → St_cell → BigCellSectionWellDefined → BigCellSectionInvariance → BigCellSectionBound → CramerHeightBound → RationalHeightSumConverges → EisensteinSumMajorant := by
  intro _ _ _ ht hcell hF hI hB hcr hcn k _ _ _ i l S M b Φ Φ' r hS hΦ hΦ' iΦ iΦ'
  obtain ⟨⟨C₀, hC₀⟩, C, B, hCB⟩ := hB k i l S M b Φ Φ' r hS hΦ hΦ'
  obtain ⟨C', B', hcr'⟩ := hcr k i l S C₀
  obtain ⟨s, hs⟩ := hcn k (i + l) l
  have H := ht k (i + l)
  have h1 : ∀ g : G k (i + l), 1 ≤ hh g := fun g => (H.one g).1
  choose u a d ξ σ hdec using fun γ : RationalParabolicCosets k i l => hcell k i l γ.out
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = hh (rat (wb i l) : G k (i + l)) * ∑ τ : Equiv.Perm (Fin (i + l)), hh (rat (pm τ) : G k (i + l)) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; exact mul_nonneg (zero_le_one.trans (h1 _)) (Finset.sum_nonneg fun τ _ => zero_le_one.trans (h1 _))
  obtain ⟨fX, hfX⟩ : ∃ fX : (Blk (i + l) l → k) → ℝ, ∀ x, fX x = (hh (rat (uni x) : G k (i + l)) ^ s)⁻¹ := ⟨_, fun _ => rfl⟩
  have sf : Summable fX := by
    have : fX = fun x => (hh (rat (uni x) : G k (i + l)) ^ s)⁻¹ := funext hfX
    rw [this]; exact hs
  have f0 : ∀ x, 0 ≤ fX x := fun x => by rw [hfX]; exact inv_nonneg.2 (pow_nonneg (zero_le_one.trans (h1 _)) s)
  refine ⟨B + s, fun R hR => ⟨fun γ => |C| * K ^ B * |C'| ^ R * fX (ξ γ), B + B' * R, ?_, fun γ g z hz => ?_⟩⟩
  · refine Summable.mul_left _ ?_
    have s1 : Summable fun _ : Equiv.Perm (Fin (i + l)) => (1 : ℝ) := Summable.of_finite
    have s2 : Summable fun p : (Blk (i + l) l → k) × Equiv.Perm (Fin (i + l)) => fX p.1 * (fun _ : Equiv.Perm (Fin (i + l)) => (1 : ℝ)) p.2 :=
      Summable.mul_of_nonneg sf s1 f0 (fun _ => zero_le_one)
    have inj : Function.Injective fun γ : RationalParabolicCosets k i l => (ξ γ, σ γ) := by
      intro γ γ' h
      have e1 : ξ γ = ξ γ' := congrArg Prod.fst h
      have e2 : σ γ = σ γ' := congrArg Prod.snd h
      rw [← Quotient.out_eq γ, ← Quotient.out_eq γ']
      refine Quotient.sound ?_
      show QuotientGroup.rightRel (RationalParabolicSubgroup k i l) _ _
      rw [QuotientGroup.rightRel_apply]
      have : γ'.out * γ.out⁻¹ = (uni (u γ') * bl (a γ') (d γ')) * (uni (u γ) * bl (a γ) (d γ))⁻¹ := by
        nth_rewrite 1 [hdec γ', hdec γ]; rw [e1, e2]; group
      rw [this]; exact mul_mem (unipotent_mul_block_mem_parabolic _ _ _) (inv_mem (unipotent_mul_block_mem_parabolic _ _ _))
    have := s2.comp_injective inj
    refine this.congr fun γ => ?_
    simp
  · have e0 : sec S M b Φ Φ' z (rat γ.out * g) = sec S M b Φ Φ' z (rat (wb i l * uni (ξ γ) * pm (σ γ)) * g) := by
      have : γ.out = (uni (u γ) * bl (a γ) (d γ)) * (wb i l * uni (ξ γ) * pm (σ γ)) := by rw [hdec γ]; group
      nth_rewrite 1 [this]
      rw [map_mul, mul_assoc, (hI k i l S M b Φ Φ' z hS).2.1 iΦ iΦ' _ (unipotent_mul_block_mem_parabolic _ _ _)]
    rw [e0]
    have X1 := h1 (rat (uni (ξ γ)))
    have g0 := zero_le_one.trans (h1 g)
    by_cases hne : sec S M b Φ Φ' z (rat (wb i l * uni (ξ γ) * pm (σ γ)) * g) = 0
    · rw [hne, norm_zero]; exact mul_nonneg (mul_nonneg (by positivity) (f0 _)) (pow_nonneg g0 _)
    have hD : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = rat (wb i l * uni (ξ γ) * pm (σ γ)) * g := by
      by_contra hcn'
      exact hne (by unfold sec; rw [dif_neg hcn'])
    obtain ⟨D, oD, eD⟩ := hD
    rw [← eD, hF k i l S M b Φ Φ' z hS D oD] at hne ⊢
    have hr : rho S M b D.x ≠ 0 := by
      intro h0; apply hne; unfold BigCellDecomposition₂.vl; rw [h0]; simp
    have hx : ∀ p, D.x p ∈ box C₀ := fun p => hC₀ D.x hr p fun v hv => oD.1 v hv p
    have c1 := hcr' (ξ γ) (σ γ) g D oD hx eD
    have c2 := hCB z D oD
    have c3 : hh D.el ≤ K * hh (rat (uni (ξ γ)) : G k (i + l)) * hh g := by
      rw [eD, map_mul, map_mul]
      have q1 := (H.one (rat (wb i l) * rat (uni (ξ γ)) * rat (pm (σ γ)))).2.2.2 g
      have q2 := (H.one (rat (wb i l) * rat (uni (ξ γ)))).2.2.2 (rat (pm (σ γ)))
      have q3 := (H.one (rat (wb i l) : G k (i + l))).2.2.2 (rat (uni (ξ γ)))
      have q4 : hh (rat (pm (σ γ)) : G k (i + l)) ≤ ∑ τ : Equiv.Perm (Fin (i + l)), hh (rat (pm τ) : G k (i + l)) :=
        Finset.single_le_sum (f := fun τ => hh (rat (pm τ) : G k (i + l))) (fun τ _ => zero_le_one.trans (h1 _)) (Finset.mem_univ _)
      have w0 := zero_le_one.trans (h1 (rat (wb i l) : G k (i + l)))
      have x0 := zero_le_one.trans X1
      calc _ ≤ hh (rat (wb i l) * rat (uni (ξ γ)) * rat (pm (σ γ)) : G k (i + l)) * hh g := q1
        _ ≤ (hh (rat (wb i l) * rat (uni (ξ γ)) : G k (i + l)) * hh (rat (pm (σ γ)) : G k (i + l))) * hh g := mul_le_mul_of_nonneg_right q2 g0
        _ ≤ ((hh (rat (wb i l) : G k (i + l)) * hh (rat (uni (ξ γ)) : G k (i + l))) * ∑ τ : Equiv.Perm (Fin (i + l)), hh (rat (pm τ) : G k (i + l))) * hh g :=
          mul_le_mul_of_nonneg_right (mul_le_mul q3 q4 (zero_le_one.trans (h1 _)) (mul_nonneg w0 x0)) g0
        _ = _ := by rw [hK]; ring
    have c4 : Real.exp (-z.re * lnd D.d) = Real.exp (-lnd D.d) ^ R := by rw [hz, ← Real.exp_nat_mul]; congr 1; ring
    have c5 : hh (rat (uni (ξ γ)) : G k (i + l)) * Real.exp (-lnd D.d) ≤ |C'| * hh g ^ B' := by
      have e1 : Real.exp (lnd D.d) * Real.exp (-lnd D.d) = 1 := by rw [← Real.exp_add]; simp
      calc _ ≤ (C' * Real.exp (lnd D.d) * hh g ^ B') * Real.exp (-lnd D.d) := mul_le_mul_of_nonneg_right c1 (Real.exp_pos _).le
        _ = C' * hh g ^ B' * (Real.exp (lnd D.d) * Real.exp (-lnd D.d)) := by ring
        _ = C' * hh g ^ B' := by rw [e1, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg g0 _)
    have fin := arith |C| |C'| K (hh (rat (uni (ξ γ)) : G k (i + l))) (hh g) (hh g ^ B') (Real.exp (-lnd D.d)) B s R hR (abs_nonneg _) (abs_nonneg _) K0 X1 g0 (pow_nonneg g0 _) (Real.exp_pos _).le c5
    rw [c4] at c2
    calc _ ≤ C * hh D.el ^ B * Real.exp (-lnd D.d) ^ R := c2
      _ ≤ |C| * (K * hh (rat (uni (ξ γ)) : G k (i + l)) * hh g) ^ B * Real.exp (-lnd D.d) ^ R :=
        mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (zero_le_one.trans (h1 _)) c3 B) (pow_nonneg (zero_le_one.trans (h1 _)) _) (abs_nonneg _)) (pow_nonneg (Real.exp_pos _).le _)
      _ ≤ _ := fin
      _ = _ := by simp only [hfX]; rw [pow_add, ← pow_mul]

end GeneralLinearForms.Proofs₂.EisensteinMajorant
