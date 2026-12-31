import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.ZetaIntegrals.GaussianQuotient

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralEntireContinuation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem bn1 {𝕜 : Type} [RCLike 𝕜] {n : ℕ} : HasEntriesBoundedBy 1 (1 : GL (Fin n) 𝕜) := by
  intro a b
  constructor
  · simp only [Units.val_one, Matrix.one_apply]; split_ifs <;> simp
  · simp only [Units.inv_eq_val_inv, inv_one, Units.val_one, Matrix.one_apply]; split_ifs <;> simp

theorem pos_case (hwf : ArchimedeanWhittaker.St_wf) (hkl : ArchimedeanWhittakerIntegrals.St_kl) (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) (hkcf : TwistedKernelConvolution) (htls : TensorListIdentities) (hgse : ExistsGaussianMellinKernel) (hplg : PhragmenLindelofGaussianGrowth) (hwk : WeakRankinSelbergIdentity) (hwkM : WeakIdentityEntireFunction) (hzhc : ZetaIntegralsHolomorphicFarOut)
    (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : IsSelfDualMeasure μ) (n r' : ℕ) (hr : r' + 1 < n) (ν : Measure (GL (Fin (r' + 1)) 𝕜)) (hν : NuK ν)
    (β X : List CharacterEntry) (W : GL (Fin n) 𝕜 → ℂ) (hβ : β.length = n) (hX : X.length = r' + 1) (hW : IsWhittakerTypeWithGauges 1 W) (hG : GG μ (MonoidHom.id _) β W) (f : GL (Fin (r' + 1)) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r' + 1) X) :
    ∃ (E : ℂ → ℂ) (σ : ℝ), IsEntireBoundedInStrips E ∧ ∀ s : ℂ, σ < s.re →
    INi μ ν (archZetaIntegrand hr.le W (Wf μ (-1) X f) s) ∧ ze μ ν hr.le W (Wf μ (-1) X f) s * GaussianGammaProductLeft 𝕜 (entrySums β X) s = E s ∧
    (∀ x, Integrable (fun Y => W (sg n ^ (r' + 1) * hY x Y)) (muM μ (r' + 1) (n - (r' + 1) - 1))) ∧ INi μ ν (archDualZetaIntegrand μ W (Wf μ (-1) X f) (-s)) ∧
    zd μ ν W (Wf μ (-1) X f) (-s) * characterSignPow 𝕜 n X * GaussianGammaProductRight 𝕜 (entrySums β X) (-s) = E (-s) := by
  have hW' : IsWhittakerTypeWithGauges (-1) (Wf μ (-1) X f) := (hwf 𝕜 μ (r' + 1) (-1) hμ (by simp) X).1 f hf
  obtain ⟨k, c, hk, hc, hMel⟩ := hgse 𝕜 μ hμ.1
  set kk : Fin (r' + 1) → 𝕜ˣ → ℂ := fun _ => k with hkk
  have hK₀ : IsRapidDecayAtZeroAndInfinity (cvF μ (List.ofFn kk)) := (hkcf 𝕜 μ hμ.1 r' β (fun _ => 0) kk (fun _ => hk)).1
  have hWK := hwk 𝕜 μ hμ n (r' + 1) hr ν hν β X W hβ hX hW hG (Nat.succ_pos _) f hf kk (fun _ => hk)
  obtain ⟨c₁, hc₁, Kl⟩ := hkl 𝕜 μ hμ.1
  have A := Kl 0 _ hK₀ (tl β X)
  have hten : ((tl β X : List CharacterEntry) : Multiset CharacterEntry) = entrySums β X := (htls 𝕜 n (r' + 1) β X 0 0 hX).2.2.1
  have hmap : ((tl β X : List CharacterEntry) : Multiset CharacterEntry).map (· + ((0 : ℤ), (0 : ℂ))) = entrySums β X := by
    have hid : (fun x : CharacterEntry => x + ((0 : ℤ), (0 : ℂ))) = id := by funext x; ext <;> simp
    rw [hid, Multiset.map_id, hten]
  obtain ⟨E₀, σ₀, hBS, h⟩ := hwkM 𝕜 μ hμ.1 n (r' + 1) hr ν hν W _ _ _ (characterSignPow 𝕜 n X) hW hW' A.1 A.2.1 hWK
  obtain ⟨σz, -, -, hbz, -⟩ := hzhc 𝕜 μ hμ.1 n (r' + 1) hr ν hν W _ hW hW'
  have hne : entrySums (β : Multiset CharacterEntry) (X : Multiset CharacterEntry) ≠ 0 := by
    intro h0
    have hcd := congrArg Multiset.card h0
    rw [entrySums, Multiset.card_map, Multiset.card_product] at hcd
    simp only [Multiset.coe_card, hβ, hX, Multiset.card_zero] at hcd
    have hn0 : 0 < n := by omega
    exact absurd hcd (Nat.mul_ne_zero hn0.ne' (Nat.succ_ne_zero _))
  obtain ⟨-, -, hEB⟩ := heb 𝕜 (entrySums β X)
  set q : ℂ := c₁ ^ (tl β X).length with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ hc₁
  have hγ : ∀ s : ℂ, q * (c * exp (s ^ 2 / 4)) ^ (r' + 1) ≠ 0 := fun s => mul_ne_zero hq0 (pow_ne_zero _ (mul_ne_zero hc (exp_ne_zero _)))
  have eqR : ∀ s : ℂ, σ₀ < s.re → ze μ ν hr.le W (Wf μ (-1) X f) s * GaussianGammaProductLeft 𝕜 (entrySums β X) s = E₀ s / (q * (c * exp (s ^ 2 / 4)) ^ (r' + 1)) := by
    intro s hs
    rw [← (h s hs).2.1, (A.2.2.1 s).1, hmap, hMel r' s, eq_div_iff (hγ s)]; ring
  have eqL : ∀ s : ℂ, σ₀ < s.re → zd μ ν W (Wf μ (-1) X f) (-s) * characterSignPow 𝕜 n X * GaussianGammaProductRight 𝕜 (entrySums β X) (-s) = E₀ (-s) / (q * (c * exp ((-s) ^ 2 / 4)) ^ (r' + 1)) := by
    intro s hs
    rw [← (h s hs).2.2.2.2, (A.2.2.1 (-s)).2, hmap, hMel r' (-s), eq_div_iff (hγ (-s))]; ring
  refine ⟨fun s => E₀ s / (q * (c * exp (s ^ 2 / 4)) ^ (r' + 1)), max σ₀ σz, boundedInStrips_div_gaussian hplg E₀ hBS q c (r' + 1) hq0 hc (max σ₀ σz) ?_, fun s hs => ?_⟩
  · intro a b ha
    have ha0 : σ₀ < a := lt_of_le_of_lt (le_max_left _ _) ha
    obtain ⟨Cz, hCz⟩ := hbz a b 1 (lt_of_le_of_lt (le_max_right _ _) ha)
    obtain ⟨C1, hC1⟩ := hEB hne a b
    obtain ⟨C2, hC2⟩ := hEB hne (-b) (-a)
    have hz := fun s h1 h2 => hCz 1 1 s bn1 bn1 h1 h2
    simp only [mul_one] at hz
    have ex1 : ∀ (C : ℝ) (x : ℝ), C * Real.exp (-x ^ 2 / 2) ≤ |C| := by
      intro C x
      have : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      calc C * Real.exp (-x ^ 2 / 2) ≤ |C| * Real.exp (-x ^ 2 / 2) := by gcongr; exact le_abs_self C
        _ ≤ |C| * 1 := by gcongr
        _ = |C| := mul_one _
    refine ⟨|Cz| * |C1| + |Cz| * ‖characterSignPow 𝕜 n X‖ * |C2|, fun s => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
    · rw [← eqR s (lt_of_lt_of_le ha0 h1), norm_mul]
      have e1 := le_trans (hz s h1 h2).1 (le_abs_self Cz)
      have e2 := le_trans (hC1 s h1 h2).1 (ex1 C1 s.im)
      have : 0 ≤ |Cz| * ‖characterSignPow 𝕜 n X‖ * |C2| := by positivity
      calc _ ≤ |Cz| * |C1| := by gcongr
        _ ≤ _ := by linarith
    · have hs' : σ₀ < (-s).re := by rw [neg_re]; linarith
      have := eqL (-s) hs'
      rw [neg_neg] at this
      rw [← this, norm_mul, norm_mul]
      have e1 := le_trans (hz (-s) (by rw [neg_re]; exact h1) (by rw [neg_re]; exact h2)).2 (le_abs_self Cz)
      rw [neg_neg] at e1
      have e2 := le_trans (hC2 s (by linarith) (by linarith)).2 (ex1 C2 s.im)
      have : 0 ≤ |Cz| * |C1| := by positivity
      calc _ ≤ |Cz| * ‖characterSignPow 𝕜 n X‖ * |C2| := by gcongr
        _ ≤ _ := by linarith
  · have hs0 : σ₀ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    exact ⟨(h s hs0).1, eqR s hs0, (h s hs0).2.2.1, (h s hs0).2.2.2.1, eqL s hs0⟩

section zero
variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [SigmaFinite μ]

instance instSubsingletonGeneralLinearGroupFinOfNatNat : Subsingleton (GL (Fin 0) 𝕜) := ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩

theorem pi0 : (Measure.pi fun _ : Fin 0 => μ) = Measure.dirac default := Measure.pi_of_empty _ _

theorem mu0 (k : ℕ) : muM μ 0 k = Measure.dirac default := by unfold muM; exact Measure.pi_of_empty _ _

theorem iwasawaIntegrand_fin_zero (F : GL (Fin 0) 𝕜 → ℂ) (o : GL (Fin 0) 𝕜) (t : Fin 0 → 𝕜) : inI F o t = F 1 := by
  have h : ∀ i, t i ≠ 0 := fun i => i.elim0
  simp only [inI, dif_pos h, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [Subsingleton.elim (dg _ * o) 1]

theorem iwasawa_integral_rank_zero (ν : Measure (GL (Fin 0) 𝕜)) [IsProbabilityMeasure ν] (F : GL (Fin 0) 𝕜 → ℂ) : INi μ ν F ∧ UnipotentQuotientIntegral₄ μ ν F = F 1 := by
  constructor
  · unfold INi
    simp only [iwasawaIntegrand_fin_zero]
    rw [pi0]
    exact integrable_const _
  · unfold UnipotentQuotientIntegral₄
    simp only [iwasawaIntegrand_fin_zero]
    rw [pi0]
    simp

theorem hY0 {n : ℕ} (x : GL (Fin 0) 𝕜) (Y : Fin 0 → Fin (n - 0 - 1) → 𝕜) : hY (n := n) x Y = 1 := by
  have hM : (of fun a b : Fin n => if ha : a.val < 0 then (if hb : b.val < 0 then x.val ⟨a, ha⟩ ⟨b, hb⟩ else if hc : 0 < b.val then Y ⟨a, ha⟩ ⟨b.val - 0 - 1, by omega⟩ else 0)
      else if a = b then (1 : 𝕜) else 0) = 1 := by
    ext a b; simp [Matrix.one_apply]
  unfold hY gm
  split_ifs with h
  · apply Units.ext
    rw [IsUnit.unit_spec, hM, Units.val_one]
  · rfl

theorem mp1 (s : ℂ) : mp (1 : 𝕜) s = 1 := by simp [mp, md]
end zero

theorem main : ArchimedeanWhittaker.St_wf → ArchimedeanWhittakerIntegrals.St_kl → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → TwistedKernelConvolution → TensorListIdentities → ExistsGaussianMellinKernel → PhragmenLindelofGaussianGrowth → WeakRankinSelbergIdentity → WeakIdentityEntireFunction → ZetaIntegralsHolomorphicFarOut → St_P5 := by
  intro hwf hkl heb hkcf htls hgse hplg hwk hwkM hzhc 𝕜 _ _ _ μ hμ n r hr ν hν β X W hβ hX hW hG f hf
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have := hμ.1
    have := hν.1
    have hX0 : X = [] := List.length_eq_zero_iff.mp hX
    subst hX0
    have hd : ∀ x : GL (Fin 0) 𝕜, x.val.det = 1 := fun x => Matrix.det_isEmpty
    have hEL : ∀ s, GaussianGammaProductLeft 𝕜 (entrySums (β : Multiset CharacterEntry) (([] : List CharacterEntry) : Multiset CharacterEntry)) s = 1 := fun s => by simp [entrySums, GaussianGammaProductLeft]
    have hER : ∀ s, GaussianGammaProductRight 𝕜 (entrySums (β : Multiset CharacterEntry) (([] : List CharacterEntry) : Multiset CharacterEntry)) s = 1 := fun s => by simp [entrySums, GaussianGammaProductRight]
    refine ⟨fun _ => W 1 * Wf μ (-1) [] f 1, 0, ⟨differentiable_const _, fun a b => ⟨‖W 1 * Wf μ (-1) [] f 1‖, fun _ _ _ => le_rfl⟩⟩, fun s _ => ?_⟩
    refine ⟨(iwasawa_integral_rank_zero μ ν _).1, ?_, fun x => ?_, (iwasawa_integral_rank_zero μ ν _).1, ?_⟩
    · rw [hEL, mul_one]; unfold ze; rw [(iwasawa_integral_rank_zero μ ν _).2]
      simp [archZetaIntegrand, mp1]
    · rw [mu0]; simp only [hY0]; exact integrable_const _
    · rw [hER, mul_one]; unfold zd; rw [(iwasawa_integral_rank_zero μ ν _).2]
      simp [archDualZetaIntegrand, mp1, mu0, hY0, characterSignPow]
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    exact pos_case hwf hkl heb hkcf htls hgse hplg hwk hwkM hzhc 𝕜 μ hμ n r' hr ν hν β X W hβ hX hW hG f hf

end GeneralLinearForms.Proofs₂.ZetaIntegralEntireContinuation
