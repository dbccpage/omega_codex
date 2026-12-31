import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.LeftHalfPlaneNonvanishing
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Filter
open scoped Classical
noncomputable section

open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.ResidueCardinalityPowers₂ in
theorem ArtinGalois.EllipticWhittakerLocal.zetaIntegralsOfSingleShell_holds : ArtinGalois.EllipticWhittakerLocal.ZetaIntegralsOfSingleShell := by
  unfold ArtinGalois.EllipticWhittakerLocal.ZetaIntegralsOfSingleShell
  intro hE hDb hSh hShell hA hFac hSan hSC hE1 x D n e σ hn hodd hell hψ
  obtain ⟨a₀, εf, rr, hL⟩ := (LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2.2.1
  obtain ⟨he, ϖ, ψ₀, β, v, hϖ, hψ₀, hβ, hv, hiso⟩ := id hell
  obtain ⟨L, hLH, T, hT, hrange, heq⟩ := hE x n e ϖ ψ₀ β σ v (by omega) he hϖ hψ₀ hβ hv hiso
  obtain ⟨t, Λ₁, v₁, ht, hΛ, -, hsupp, hinv, hWsupp, hWhittaker_value_on_shell⟩ :=
    hDb x D n e ϖ ψ₀ β L σ T hn he hϖ hψ₀ hβ hLH hψ hT hrange heq
  obtain ⟨vs, c, hc, hvs, hrel⟩ :=
    hSh x D n e ϖ L σ T t Λ₁ v₁ hn he hϖ hψ ht hΛ hT hrange heq hsupp hinv
  set V : x.G n → ℂ := fun g => Λ₁ (σ.π g vs) with hV
  have hVW : V ∈ σ.Wh D.ψ := ⟨Λ₁, vs, hΛ, rfl⟩
  set r : ℝ := ‖(ϖ : x.K) ^ e‖
  obtain ⟨hr0, hr1⟩ : 0 < r ∧ r < 1 := norm_pow_unif ϖ hϖ (by omega)
  have hO : ∀ a : x.G 1, ArtinGalois.EllipticWhittakerLocal.WhittakerUnipotentIntegral D n 1 (n - 1) (fun g => LocalCorrespondence.ev V (g.val * ArtinGalois.EllipticWhittakerLocal.upperLeftBlockEmbed n a.val)) =
      if ‖a.val 0 0 - 1‖ ≤ r then c⁻¹ else 0 := by
    intro a
    have h := (hrel a).symm.trans (hWhittaker_value_on_shell a)
    by_cases hr : ‖a.val 0 0 - 1‖ ≤ r
    · rw [if_pos hr] at h ⊢
      rw [absDetCpow_one a _ (norm_near (lt_of_le_of_lt hr hr1)), mul_one] at h
      exact eq_inv_of_mul_eq_one_right h
    · rw [if_neg hr] at h ⊢
      exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero hc (absDetCpow_ne a _))
  set B₀ : ℂ := (vol D r : ℂ) * c⁻¹ with hB₀
  have hB0 : B₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (vol_pos D hr0)) (inv_ne_zero hc)
  have hB : ∀ s : ℂ, LocalCorrespondence.iwasawaIntegral₂ D (fun a : x.G 1 => ArtinGalois.EllipticWhittakerLocal.WhittakerUnipotentIntegral D n 1 (n - 1)
      (fun g => LocalCorrespondence.ev V (g.val * ArtinGalois.EllipticWhittakerLocal.upperLeftBlockEmbed n a.val)) * ArtinGalois.EllipticWhittakerLocal.absDetCpow a (s + ((n : ℂ) - 1 - 1) / 2)) = B₀ := by
    intro s
    rw [hB₀, ← integral_indicator_ball_one D hr1 c⁻¹]
    congr 1; funext a
    rw [hO a]
    split_ifs with hr
    · rw [absDetCpow_one a _ (norm_near (lt_of_le_of_lt hr hr1)), mul_one]
    · rw [zero_mul]
  set R : ℂ := (((x.q : ℝ) ^ (-((e * n : ℕ) : ℤ)) : ℝ) : ℂ) ^ (((n : ℂ) - 1 - 1) / 2)
  set Z₀ : ℂ := LocalCorrespondence.iwasawaIntegral₂ D (fun a : x.G 1 => LocalCorrespondence.ev V (ArtinGalois.EllipticWhittakerLocal.blockShiftPermMatrix n 1 * ArtinGalois.EllipticWhittakerLocal.upperLeftBlockEmbed n a.val) * R) with hZ₀
  have hZ : ∀ s : ℂ, LocalCorrespondence.iwasawaIntegral₂ D (fun a : x.G 1 => LocalCorrespondence.ev V (ArtinGalois.EllipticWhittakerLocal.blockShiftPermMatrix n 1 * ArtinGalois.EllipticWhittakerLocal.upperLeftBlockEmbed n a.val) *
      ArtinGalois.EllipticWhittakerLocal.absDetCpow a (s + ((n : ℂ) - 1 - 1) / 2)) = Z₀ * ((x.q : ℂ) ^ (-s)) ^ ((e * n : ℕ) : ℤ) := by
    intro s
    rw [hZ₀, ← quotientIntegral_mul_const]
    congr 1; funext a
    by_cases h0 : LocalCorrespondence.ev V (ArtinGalois.EllipticWhittakerLocal.blockShiftPermMatrix n 1 * ArtinGalois.EllipticWhittakerLocal.upperLeftBlockEmbed n a.val) = 0
    · simp [h0]
    · obtain ⟨g, hg, hgV⟩ := ev_ne h0
      obtain ⟨u, hu, hTu⟩ := hWsupp vs g hgV
      obtain ⟨k, hk, hkeq⟩ := hvs _ hTu
      have hn' := hShell x n e t a hn ht (hg ▸ inUnipotentCenterConjCompact_of_mul_eq hu hk hkeq)
      rw [mul_assoc]
      congr 1
      unfold ArtinGalois.EllipticWhittakerLocal.absDetCpow
      rw [Matrix.det_fin_one, hn']
      exact shell_pow x (e * n) s _
  refine ⟨V, hVW, B₀, Z₀, 0, hB0, ?_, fun s => by rw [hB s, zpow_zero, mul_one],
    fun s => by rw [hZ s, zero_add]⟩
  intro hZ0
  have hsc := hE1 x n e σ (by omega) hell
  have hgen := hSC x n σ (by omega) hsc
  have hex := hFac a₀ εf rr hL hSan x D n 1 σ (ArtinGaloisProofs.ResidueCardinalityPowers₂.triv x) one_pos (by omega) hgen ArtinGaloisProofs.ResidueCardinalityPowers₂.triv_gen
  obtain ⟨P, Pd, ε, hLE, hNF, descentField2⟩ : ∃ P Pd ε, LocalCorrespondence.HasLocalLAndEpsilonFactors D σ (ArtinGaloisProofs.ResidueCardinalityPowers₂.triv x) P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε ∧
      ∀ s, ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D σ (ArtinGaloisProofs.ResidueCardinalityPowers₂.triv x) s = ε s * P s / Pd (1 - s) :=
    ⟨_, _, _, hex.choose_spec.choose_spec.choose_spec.1, hex.choose_spec.choose_spec.choose_spec.2,
      fun s => dif_pos hex⟩
  have hW1 : (fun _ : x.G 1 => (1 : ℂ)) ∈ (ArtinGaloisProofs.ResidueCardinalityPowers₂.triv x).Wh D.ψ⁻¹ := by
    refine ⟨LinearMap.id, (1 : ℂ), fun u _ _ b => ?_, rfl⟩
    have : (∑ i : Fin 1, ∑ j : Fin 1, if i.val + 1 = j.val then u.val i j else 0) = 0 := by simp
    rw [this, AddChar.map_zero_eq_one]
    exact (one_mul _).symm
  obtain ⟨eB, hQ, C, hFE⟩ := hA x D n 1 one_pos (by omega) hodd σ (ArtinGaloisProofs.ResidueCardinalityPowers₂.triv x) hgen
    ArtinGaloisProofs.ResidueCardinalityPowers₂.triv_gen P Pd ε hLE hNF V hVW _ hW1
  obtain ⟨heB, c', hc'⟩ := hQ
  obtain ⟨⟨p, hp1, hp⟩, ⟨p', hp1', hp'⟩, cε, j, hcε, hε⟩ := hNF
  have hb : ∀ s : ℂ, eB s = B₀ * P (1 / 2 + s) := by
    intro s
    refine ArtinGaloisProofs.ResidueCardinalityPowers₂.IsLaurentPolynomialGLOne.eq heB (ArtinGaloisProofs.ResidueCardinalityPowers₂.IsLaurentPolynomialGLOne.isLaurentPolynomialGLOne_mul_polynomial (P := fun u => P (1 / 2 + u)) (ArtinGaloisProofs.ResidueCardinalityPowers₂.IsLaurentPolynomialGLOne.const B₀)
      ⟨p.comp (Polynomial.C ((x.q : ℂ) ^ (-(1 / 2) : ℂ)) * Polynomial.X), fun u => ?_⟩) c' (fun u hu => ?_) s
    · show P (1 / 2 + u) = _
      rw [hp, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        ← Complex.cpow_add _ _ (ArtinGaloisProofs.ResidueCardinalityPowers₂.q_ne x)]
      congr 2; ring
    · have h := hc' u hu
      simp only [Nat.cast_one, mul_one, hB] at h
      exact h
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp1
  have hp0' : p' ≠ 0 := fun h => by simp [h] at hp1'
  obtain ⟨s, hs, hPs, hPds⟩ := exists_far x hp0 hp0' hp hp' C
  have h := hFE s hs
  simp only [Nat.cast_one, mul_one, hZ, hZ0, zero_mul, hb] at h
  have hε0 : ε (1 / 2 + s) ≠ 0 := by
    rw [hε]
    exact mul_ne_zero hcε (zpow_ne_zero _ (ArtinGaloisProofs.ResidueCardinalityPowers₂.cpow_ne x _))
  rw [descentField2] at h
  exact div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hε0 hPs) hPds) (mul_ne_zero hB0 hPs)) hPs h.symm
