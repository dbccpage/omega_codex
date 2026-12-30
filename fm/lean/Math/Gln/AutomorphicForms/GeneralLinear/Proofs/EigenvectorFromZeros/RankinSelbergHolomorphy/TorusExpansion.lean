import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.TorusTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RadiusFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃

variable {k : Type} [Field k] [NumberField k] {J n : ℕ}

theorem d0 (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) : (finitePlaceEmbedding u (dg fun j : Fin n => ϖ ^ ((0 : Fin n → ℤ) j)) : G k n) = 1 := by
  have : (dg fun j : Fin n => ϖ ^ ((0 : Fin n → ℤ) j)) = 1 := Units.ext (by show diagonal _ = 1; simp)
  rw [this, map_one]

theorem exists_mul_eq_of_rpow_add_lt (Q l E ρ : ℝ) (hQ : 0 < Q) (h : Q ^ (l + E) < ρ) : ∃ ρ₁ ρ₂ : ℝ, Q ^ l < ρ₁ ∧ Q ^ E < ρ₂ ∧ ρ₁ * ρ₂ = ρ := by
  have hP0 : 0 < Q ^ (l + E) := Real.rpow_pos_of_pos hQ _
  have hρ0 : 0 < ρ := hP0.trans h
  have ht1 : 1 < √(ρ / Q ^ (l + E)) := by
    rw [Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ hP0, one_mul]; exact h
  have htt : √(ρ / Q ^ (l + E)) * √(ρ / Q ^ (l + E)) = ρ / Q ^ (l + E) := Real.mul_self_sqrt (by positivity)
  refine ⟨Q ^ l * √(ρ / Q ^ (l + E)), Q ^ E * √(ρ / Q ^ (l + E)), lt_mul_of_one_lt_right (Real.rpow_pos_of_pos hQ _) ht1,
    lt_mul_of_one_lt_right (Real.rpow_pos_of_pos hQ _) ht1, ?_⟩
  calc _ = (Q ^ l * Q ^ E) * (√(ρ / Q ^ (l + E)) * √(ρ / Q ^ (l + E))) := by ring
    _ = ρ := by rw [htt, ← Real.rpow_add hQ]; field_simp

theorem main : EigenvectorFromZeros.AdelicBasicFactsHold → EigenvectorFromZeros.PieriFunctionExponentialBound → EigenvectorFromZeros.TranslatedWhittakerTorusValue → EigenvectorFromZeros.IntegralReductionToCongruenceLevel → EigenvectorFromZeros.TranslatedIntegrandIntegrable → EigenvectorFromZeros.TemperedWhittakerTorusTermBound → EigenvectorFromZeros.ZetaIntegralInsertPlaceTempered := by
  intro K hpb hA hI hL hW k _ _ _ _ J c S a l F Θ aw E ρ φ₀ h Sg u ϖ hWs hϖ hE hRb hT hρ hSS hu g' hg' hgu x φ hφ
  have huS : u ∉ S := fun e => hu (hSS e)
  have hq := q_pos K u
  obtain ⟨ρ₁, ρ₂, hρ₁, hρ₂, hρρ⟩ := exists_mul_eq_of_rpow_add_lt (q u) l E ρ hq hρ
  obtain ⟨s, hs, hs0, hsA⟩ := hA k J c S a l F Θ aw u ϖ hWs hϖ huS
  obtain ⟨hinvK, hform⟩ := hsA g' hg' hgu
  obtain ⟨C₁, hC₁⟩ := hpb (J + 1 + 1) (a u) s ρ₁ hs (fun z hz => lt_of_le_of_lt ((hWs.sat u huS).2.2 z hz) hρ₁)
  have hUn : IsUnramifiedCharacterOff c ({u}ᶜ : Set (Pl k)) := ⟨hWs.un.1, fun D hD w hw => hWs.un.2 D hD w (by
    have : w = u := by simpa using hw
    rw [this]; simpa using huS)⟩
  obtain ⟨M', T, c₁, N, e, β, C₂, hM', hc₁, hTK, hcount, hCl, hβ, hWid⟩ := hW k J c E ρ₂ φ₀ h u ϖ hUn hϖ hE hRb hT hρ₂ x φ hφ
  have hYP' : g' ∈ CentreMirabolicLocus S := ⟨hg'.1, fun w hw => by
    rw [hg'.2 w hw]
    intro b hb
    exact Matrix.one_apply_ne (fun e => by rw [← e] at hb; simp at hb)⟩
  have hYPc : g' * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x) ∈ CentreMirabolicLocus S := mul_localEmbed_mem_centreMirabolicSet_of_notMem K huS hYP' _
  obtain ⟨σ₁, hσ₁⟩ := hL k J c S a l F Θ aw hWs _ hYPc
  obtain ⟨σ₂, hσ₂⟩ := hL k J c S a l F Θ aw hWs _ hYP'
  obtain ⟨hcf, -, -⟩ := hφ
  have hc₁' : (c₁ : ℂ) ≠ 0 := by exact_mod_cast hc₁.ne'
  refine ⟨M', N, e, fun lam r => if 0 ≤ lam then (c₁ : ℂ)⁻¹ * s (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ) * β lam r else 0,
    (c₁ : ℝ)⁻¹ * C₁ * C₂, max σ₁ σ₂, hM', hCl, ?_, fun lam r hl => if_neg hl, ?_⟩
  · intro lam r hl
    beta_reduce
    rw [if_pos hl]
    have b1 := hC₁ _ (snoc_nonneg hl)
    rw [sum_snoc] at b1
    have b2 := hβ lam r hl
    calc _ = (c₁ : ℝ)⁻¹ * ‖s (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ)‖ * ‖β lam r‖ := by simp [norm_mul, norm_inv]
      _ ≤ (c₁ : ℝ)⁻¹ * (C₁ * ρ₁ ^ ∑ i, lam i) * (C₂ * ρ₂ ^ ∑ i, lam i) := by
        have := (norm_nonneg _).trans b1
        gcongr
      _ = _ := by rw [← hρρ, mul_zpow]; ring
  · intro s' hs' lam
    have hW' : s (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ) ≠ 0 → Antitone lam ∧ 0 ≤ lam := fun h0 =>
      snoc_anti (by_contra fun hn => h0 (hs.zero _ hn))
    obtain ⟨fc, fz, fi⟩ := hσ₁ φ u ϖ lam s' hcf.cont hcf.bdd (fun γ g _ => hcf.inv γ g) (lt_of_le_of_lt (le_max_left _ _) hs') _ rfl
    obtain ⟨hmD, e1⟩ := hI k J Sg u M' T c₁ _ hu hM' hTK hcount fc.measurable fz fi.integrableOn
    have hF : ∀ r, IsInvariantUnipotentTrivialColumns 0 (fun h => RestrictedWhittakerTranslate c F g' h * co (-c) 0 (e r) h * exp ((s' - 1 / 2) * lnd h)) ∧
        Integrable (fun h => RestrictedWhittakerTranslate c F g' h * co (-c) 0 (e r) h * exp ((s' - 1 / 2) * lnd h)) (qm k (J + 1) 0) := fun r => by
      obtain ⟨hcr, -, -⟩ := hCl r
      exact (hσ₂ (e r) u ϖ 0 s' hcr.cont hcr.bdd (fun γ g _ => hcr.inv γ g) (lt_of_le_of_lt (le_max_right _ _) hs') _
        (by funext h; simp only [d0, one_mul])).2
    let f0 : G k (J + 1) → ℂ := fun h => RestrictedWhittakerTranslate c F (g' * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x)) (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * h) *
      co (-c) 0 φ (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * h) * exp ((s' - 1 / 2) * lnd (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * h))
    let Fr : Fin N → G k (J + 1) → ℂ := fun r h => RestrictedWhittakerTranslate c F g' h * co (-c) 0 (e r) h * exp ((s' - 1 / 2) * lnd h)
    let γ : Fin N → ℂ := fun r => s (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ) * ((√(q u) : ℂ) ^ twoRhoPairing (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ))⁻¹ *
      ((√(q u) : ℂ) ^ twoRhoPairing lam)⁻¹ * (((q u ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (q u : ℂ) ^ (-s')) ^ (∑ i, lam i) * β lam r
    have hpt : ∀ h ∈ {h : G k (J + 1) | (∀ w ∉ insert u Sg, NK w h) ∧ ∃ y, Uni y ∧ K1 u M' (y * gv u h)},
        ∑ κ ∈ T, f0 (h * finitePlaceEmbedding u κ⁻¹) = ∑ r, γ r * Fr r h := by
      rintro h ⟨-, y, hy, hK1⟩
      have hν : IsUnipotentTrivialColumns₂ 0 (finitePlaceEmbedding u y : G k (J + 1)) := ((K.mat (Ad k) (J + 1)).z0 _).2.1.1 (unipotent_localEmbed u y hy)
      have p' : ∑ κ ∈ T, f0 (finitePlaceEmbedding u y * h * finitePlaceEmbedding u κ⁻¹) = ∑ r, γ r * Fr r (finitePlaceEmbedding u y * h) :=
        pw K c F u ϖ hϖ g' x φ s M' T N e β lam s' hinvK (hform x lam) hTK (fun h0 => hWid lam (hW' h0).1 (hW' h0).2)
          (finitePlaceEmbedding u y * h) (by rw [map_mul, ((K.cmp k (J + 1)).jF u y).2.1]; exact hK1)
      have L : ∀ κ : GL (Fin (J + 1)) (u.adicCompletion k), f0 (finitePlaceEmbedding u y * h * finitePlaceEmbedding u κ⁻¹) = f0 (h * finitePlaceEmbedding u κ⁻¹) := fun κ => by
        rw [mul_assoc]; exact fz _ _ hν
      have Rr : ∀ r, Fr r (finitePlaceEmbedding u y * h) = Fr r h := fun r => (hF r).1 _ _ hν
      simp only [L, Rr] at p'
      exact p'
    have e2 : ∫ h in {h : G k (J + 1) | (∀ w ∉ insert u Sg, NK w h) ∧ ∃ y, Uni y ∧ K1 u M' (y * gv u h)}, ∑ κ ∈ T, f0 (h * finitePlaceEmbedding u κ⁻¹) ∂qm k (J + 1) 0 =
        ∑ r, γ r * ∫ h in {h : G k (J + 1) | (∀ w ∉ insert u Sg, NK w h) ∧ ∃ y, Uni y ∧ K1 u M' (y * gv u h)}, Fr r h ∂qm k (J + 1) 0 := by
      rw [setIntegral_congr_fun hmD hpt, integral_finsetSum _ (fun r _ => ((hF r).2.integrableOn).const_mul _)]
      simp only [integral_const_mul]
      rfl
    have e3 : ∫ h in {h : G k (J + 1) | ∀ w ∉ Sg, NK w h}, f0 h ∂qm k (J + 1) 0 =
        (c₁ : ℂ)⁻¹ * ∑ r, γ r * ∫ h in {h : G k (J + 1) | (∀ w ∉ insert u Sg, NK w h) ∧ ∃ y, Uni y ∧ K1 u M' (y * gv u h)}, Fr r h ∂qm k (J + 1) 0 := by
      rw [← e2, ← e1, inv_mul_cancel_left₀ hc₁']
    show (q u : ℂ) ^ twoRhoPairing lam * ∫ h in {h : G k (J + 1) | ∀ w ∉ Sg, NK w h}, f0 h ∂qm k (J + 1) 0 = _
    rw [e3, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcoef : (q u : ℂ) ^ twoRhoPairing lam * ((c₁ : ℂ)⁻¹ * γ r) =
        (if 0 ≤ lam then (c₁ : ℂ)⁻¹ * s (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ) * β lam r else 0) * qs u s' ^ (∑ i, lam i) := by
      have Q := zpow_sqrt_torus_identity (q u) hq (twoRhoPairing lam) (∑ i, lam i) ((q u : ℂ) ^ (-s'))
      by_cases hl : 0 ≤ lam
      · rw [if_pos hl]
        simp only [γ, twoRho_snoc_zero, qs]
        linear_combination ((c₁ : ℂ)⁻¹ * s (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ) * β lam r) * Q
      · have h0 : s (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ) = 0 := by_contra fun h0 => hl (hW' h0).2
        rw [if_neg hl]
        simp only [γ, h0]; ring
    rw [← hcoef]; ring

end GeneralLinearForms.Proofs₂.RadiusFactorisation
