import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiIntegral.SplitPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → IsobaricUniqueness.St_law → AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → AdelicAnalysis.St_char → AdelicAnalysis.QuadraticExtensionDatumExists →
    ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.TowerCharacterTwist → MirabolicExpansion.AsaiCoefficientTower → ExtensionEmbeddingPropertiesHold → ExistsPreparedData → RankinSelbergAuxiliaryStatement → TestVectorFamilyEqualRank → St_con1 → St_end →
    AsaiIntegrandLocalFactors → AsaiPeriodUnramifiedCharacter → St_tri → AdelicAnalysis.AllIdeleLogNormProperties → St_I2 := by
  intro hq _ hlaw hadl hbas hcmp hpsi hdif hchar hdat hmat hco1 _ htowM htowA hext hprep hfit hfam hcon hend hLoc hper htri _
    k k' _ _ _ _ _ hfin
  have := hadl k
  have := hadl k'
  obtain ⟨X, hc, Hav⟩ := hdat k k' hfin
  obtain ⟨D, hD⟩ := hdif k
  obtain ⟨D', hD'⟩ := hdif k'
  have hc0 : X.c ≠ 0 := by
    intro h0
    apply psi_ne hq (hbas k) hD
    intro x
    rw [← X.hψ x, h0, zero_mul, map_zero, zero_mul, psi_zero hpsi]
  obtain ⟨S₀, hS₀⟩ := exists_finset_split_or_inert_norm_eq hlaw (hbas k') hfin X.c hc0 D'
  refine ⟨S₀, fun f χ₀ S₁ hS₁ A l hA hχ₀ hl => ?_⟩
  have hn : 0 < f.n := f.pos
  have hbase : ∀ S : Finset (Pl k), S₁ ⊆ S → Base X.c D' (placesOver₉ k' (S : Set (Pl k))) (1 : Fin f.n → (Ad k')ˣ) :=
    fun S hS => base_one fun w hw => (hS₀ _ (fun h => hw (hS (hS₁ h)))).2 w rfl
  obtain ⟨η, M₁, φ, hP, hW, hAp⟩ := hprep k k' X f S₁ A X.c D' 1 hc0 hD' hA (hbase S₁ subset_rfl)
  have hE := hext k k' X.toExt f.n f.n le_rfl
  obtain ⟨u₁, hu₁⟩ := (hchar k).2 _ (hE.char η hP.ch)
  obtain ⟨u₀, hu₀⟩ := (hchar k).2 χ₀ hχ₀
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = u₁ / f.n + u₀ := ⟨_, rfl⟩
  refine ⟨u, 0 + f.n, by rw [zero_add]; exact_mod_cast hn, fun r R hr hR => ?_⟩
  obtain ⟨εe, hεe, -, hEnd⟩ := hend k f.n 0 R hn le_rfl hR
  obtain ⟨εt, hεt, hTri⟩ := htri k f.n
  obtain ⟨ε₀, M₂, hε₀, hM₂, hclose⟩ := close (hbas k) (hcmp k 1) (hcmp k f.n) hχ₀.cont S₁ (fun v hv => ⟨_, hl v hv⟩)
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ εe ∧ ε ≤ εt ∧ ε ≤ ε₀ :=
    ⟨min εe (min εt ε₀), lt_min hεe (lt_min hεt hε₀), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hP' := prepared_mul_modulus_extension hE hP hM₂
  obtain ⟨v, ε', M₀, K, e, hv1, hv2, hv3, hε', hFam⟩ := hfam k k' f.n X η S₁ A (M₁ * M₂) φ 1 D D' ε hn hε hD hD' hP' (fun _ _ => rfl)
  have h1 : (X.ιu ∘ (1 : Fin f.n → (Ad k)ˣ)) = 1 := funext fun _ => map_one _
  simp only [h1] at hFam
  obtain ⟨Cf, hFit⟩ := hfit k k' X D (M₁ * M₂) r S₁ hr hP'.md
  obtain ⟨C₁, hCon⟩ := hcon k f.n (AdelicBoundedContinuous k' f.n) v hn hv1 hv2 hv3
  obtain ⟨C, hEnd'⟩ := hEnd 1 ε' 1 M₀ K (co X.c 0 φ (dg 1)) (1 + u * I) 1 hε' hW one_pos (by simp)
  refine ⟨max C 0 + max C₁ 0 + max C₁ 0 * (e * |Cf|) + max C 0 * (e * |Cf|), fun S hS χ e' E hχ hχr hloc => ?_⟩
  obtain ⟨M, hM, hlnM⟩ := hFit S hS
  obtain ⟨T, hT, hTin, hTint, hΦ⟩ := hFam S hS r M hM (hbase S hS)
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : (Fin f.n → Ad k) → AdelicBoundedContinuous k' f.n, ∀ x, Φ x = if cut (M ^ e) x then T (v (pinf ∘ x)) else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨cΦ, cuΦ, hfam, hwhi⟩ := hΦ Φ hΦd
  obtain ⟨χ', hχd⟩ : ∃ χ', χ' = χ₀ * χ := ⟨_, rfl⟩
  have hχ' : IsChar χ' := hχd ▸ isChar_mul hχ₀ hχ
  have hch : ∀ v ∉ S, IsUnramifiedWithValueAt χ' v (l v * e' v) := fun v hv => hχd ▸ ChAt_mul_of_ChAt (hl v fun h => hv (hS h)) (hloc v hv).1
  have tow := htowM k f.n _ χ' (htowA k k' f.n X Φ cΦ cuΦ hc Hav) hχ'
  have hZ : ∀ y : ℝ, η (X.ιu (zr k y)) * χ' (zr k y ^ f.n) = exp (-(f.n * u * y) * I) := fun y => by
    rw [map_pow, hχd, MonoidHom.mul_apply, hu]
    exact cen_eq hn (hu₁ y) (hu₀ y) ((hTri r χ hr hχr).1 y)
  have hLf : ∀ ψ : AdelicBoundedContinuous k' f.n, ⇑(LL X.toExt hE.cont (chB f.n χ' hχ') T ψ) =
      fun g => T ψ (X.j le_rfl g) * χ' (GeneralLinearGroup.det g) := fun ψ => funext (twistedRestrictionOperator_apply _ _ _ _ _ _)
  obtain ⟨P, hCont, hPer⟩ := hCon (M ^ e) (LL X.toExt hE.cont (chB f.n χ' hχ') T) u _ (modulus_univ (modulus_pow₅ hM.md e))
    (fun x => ⟨by rw [hLf]; exact rationalInvariant_comp_mul_char_det (hmat k' f.n) hE hχ' (hTin x).1.1, fun y g => by
      rw [twistedRestrictionOperator_apply, twistedRestrictionOperator_apply, cen_L (hmat _ f.n) (hmat _ f.n) X.toExt (hTin x).2.1, hZ]⟩) tow
    (hasAllGauges_of_norm_eq (fun p g => by rw [norm_mul, hχ'.abs, mul_one]) hfam.gall)
    (fun g => by
      show co X.c (f.n - 1) (Φ (lastRow₄ g)) (X.j le_rfl g) * χ' (GeneralLinearGroup.det g) = _
      rw [(hco1 k' f.n X.c).top (f.n - 1) _ (by omega), hΦd]
      split_ifs
      · rw [twistedRestrictionOperator_apply]
      · simp)
  have hK0 : 0 ≤ C₁ * ‖LL X.toExt hE.cont (chB f.n χ' hχ') T‖ * Real.exp (-C₁ * ln (M ^ e)) := by
    obtain ⟨J, -, -, hPK, -⟩ := hCont
    exact (norm_nonneg _).trans hPK
  have hz01 : ∀ y : G k f.n, IsUnipotentTrivialColumns₂ 0 y → IsUnipotentTrivialColumns₂ 1 y := fun y hy => ((hmat (Ad k) f.n).z0 y).2.2.1.1 (((hmat (Ad k) f.n).z0 y).2.1.2 hy)
  have hinv : IsInvariantUnipotentTrivialColumns 0 fun g : G k f.n => co X.c 0 (Φ (lastRow₄ g)) (X.j le_rfl g) * χ' (GeneralLinearGroup.det g) :=
    fun y g hy => tow.invariantZ 0 hn y g (hz01 y hy)
  have hgood := hEnd' S ε M (M ^ e) (fun p g => co X.c p (Φ (lastRow₄ g)) (X.j le_rfl g)) (fun g => χ' (GeneralLinearGroup.det g)) 1 E P _
    hε1 (modulus_pow₅ hM.md e) hfam (fun g => by rw [hχ'.abs]) (by simp)
    (fun σ hσ => by
      rw [diagonalGL_one₄, one_mul, hχd, MonoidHom.mul_apply, (hTri r χ hr hχr).2 S M σ hM.lt (near_mono hε2 hσ), mul_one, norm_one]
      exact hclose S M σ (norm_localPart_le_of_integral_mul_inv_mul hM.le hP.md.2.1) (near_mono hε3 hσ))
    (lev_char (hbas k) (hcmp k 1) (hcmp k f.n) hχ'.cont _ (fun v hv => ⟨_, hch v (by simpa using hv)⟩))
    (tow.meas 0 hn) hinv
    (fun y g hy => by
      have := congrArg norm (hinv y g hy)
      simpa only [norm_mul, hχ'.abs, mul_one] using this)
    (hLoc k k' f.n X η χ' S A D' (fun v => l v * e' v) _ E hn hD' hwhi (hbase S hS)
      (fun v hv => ⟨hch v hv, (hS₀ v fun h => hv (hS (hS₁ h))).1, (hloc v hv).2⟩)
      (fun w hw => ⟨hAp w fun h => hw (hS h), ((hlaw k k' hfin).1 _).1 (hS₀ _ fun h => hw (hS (hS₁ h))).1 w rfl⟩)
      (by
        have h2 := hfam.low 1 (near_one _ hε'.le _)
        simp only [diagonalGL_one₄, one_mul] at h2
        intro h0
        rw [h0, norm_zero] at h2
        have : 0 < ‖co X.c 0 φ (dg 1)‖ := norm_pos_iff.2 hW
        rw [diagonalGL_one₄] at this
        linarith))
    hCont
  refine good_mono hgood ?_ fun hP0 v₀ hv w w' hww hw hw' => ?_
  · rw [ideleLogNorm_pow_modulus hM.md e] at hK0 ⊢
    exact exceptionalPlaces_exp_bound C C₁ Cf e (ln M) (lg S) _ _ hlnM (one_le_lg₂ hq S) (norm_nonneg _) (norm_LL_chB_le_one _ _ _ _ _ hT) rfl hK0
  · have hsi := (hS₀ v₀ fun h => hv (hS (hS₁ h))).1
    have hram := ((hlaw k k' hfin).1 v₀).1 hsi
    refine hper k k' f.n X.toExt (T (∫ x, v x)) χ' u v₀ w w' (A w) (A w') (l v₀ * e' v₀) hn hTint.1.1 hχ' (hch v₀ hv)
      (split_of_two hsi hw hw' hww) hww hw hw' (hram w hw) (hram w' hw') (hTint.2.2 w (by rw [placesOver₉]; simpa [hw] using hv))
      (hTint.2.2 w' (by rw [placesOver₉]; simpa [hw'] using hv)) (fun y g => by rw [hTint.2.1, ← hZ]; ring) ?_
    have := hPer hP0
    rwa [hLf] at this

end GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation
