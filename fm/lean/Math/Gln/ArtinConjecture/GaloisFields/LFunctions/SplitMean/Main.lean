import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LatticeLevels
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitMeanFactorization
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem leftPsi_of_mem_whittaker {x : LocalCorrespondence.LF} (ψ : AddChar x.K Circle) {n : ℕ} {Ω : Type} (σ : Ω → LocalCorrespondence.Irr x n)
    (W : Ω → x.G n → ℂ) (h : ∀ o, W o ∈ (σ o).Wh ψ) : LeftPsi ψ W := by
  intro o u g hu hu1
  obtain ⟨Λ, a, hΛ, hW⟩ := h o
  rw [hW]
  simp only [map_mul, Module.End.mul_apply]
  exact hΛ u hu hu1 _

def inverseCharacterDatum {x : LocalCorrespondence.LF} (D Dm : LocalCorrespondence.Ms x) : LocalCorrespondence.Ms x :=
  { Dm with ϖ := D.ϖ, unif := D.unif, dk := D.dk, haarK := D.haarK }

theorem exists_meas {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℂ) (hi : Integrable f μ)
    (hb : ∃ C, ∀ o, ‖f o‖ ≤ C) : ∃ f' : Ω → ℂ, Measurable f' ∧ (∃ B : ℝ, ∀ o, ‖f' o‖ ≤ B) ∧ f =ᵐ[μ] f' := by
  obtain ⟨C, hC⟩ := hb
  have hm : Measurable (hi.1.mk f) := hi.1.stronglyMeasurable_mk.measurable
  refine ⟨fun o => if ‖hi.1.mk f o‖ ≤ C then hi.1.mk f o else 0, ?_, ⟨max C 0, fun o => ?_⟩, ?_⟩
  · exact Measurable.ite (measurableSet_le hm.norm measurable_const) hm measurable_const
  · dsimp only
    split_ifs with h
    · exact h.trans (le_max_left _ _)
    · simp
  · filter_upwards [hi.1.ae_eq_mk] with o ho
    rw [← ho, if_pos (hC o)]

theorem factor (hFac : FacSt) (hSan : LocalCorrespondence.LocalDataNonempty) (descentField2 : X4gam2St) (hcont : X4contSt) (hgen : X4genSt)
    {a : LocalCorrespondence.ArtinMapFamily} {εf : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a εf rr)
    {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (m r' : ℕ) (hodd : Odd (m + 1)) (hr : 2 * (r' + 1) < m + 1) (hN : IsCompactMeasureNormalized D)
    (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K)) (hV : V ∈ 𝓝 1) (hVc : IsCompact V)
    (hVm : ∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) (σ' : LocalCorrespondence.Irr x (r' + 1)) (hσ : σ'.Generic) (hExp : HasExponentsBelowHalf σ')
    (W' : x.G (r' + 1) → ℂ) (hW' : W' ∈ σ'.Wh D.ψ⁻¹) (hsp : SpecialD D V W')
    (V₀ : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)) (hV₀ : V₀ ∈ 𝓝 1) :
    ∃ L₀ : ℕ, ∀ τ : LocalCorrespondence.Irr x (m + 1), (rr x (m + 1) τ).IsTemperedParameter → ∀ W ∈ τ.Wh D.ψ, W 1 = 1 →
      (∀ g h : x.G (m + 1), h.val ∈ V₀ → W (g * h) = W g) →
      (∀ (g p : x.G (m + 1)), (∃ p' : x.G (r' + 1), p'.val ∈ V ∧
        (∀ i, p'.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) ∧ p.val = upperLeftBlockEmbed (m + 1) p'.val) →
          W (g * p) = W g) →
      ∀ (L : ℕ) (lv : ℕ → ℕ), L₀ ≤ L → 2 * L + L₀ ≤ lv 0 → (∀ i, lv i + L + L₀ ≤ lv (i + 1)) →
      ∀ C₀ : ℝ, C₀ ≤ 0 → (∀ s : ℂ, s.re < C₀ → DifferentiableAt ℂ
        (DualZetaIntegral D (m + 1) (r' + 1) (iteratedColumnAverage D (m + 1) (r' + 1) lv (twistedColumnAverage D (m + 1) r' L W)) W') s) →
      ∀ s : ℂ, s.re < C₀ →
        DualZetaIntegral D (m + 1) (r' + 1) (iteratedColumnAverage D (m + 1) (r' + 1) lv (twistedColumnAverage D (m + 1) r' L W)) W' s =
          rankinSelbergGamma D τ σ' (1 / 2 + s) := by
  obtain ⟨L₀, hL₀⟩ := descentField2 x D (m + 1) r' hodd hr hN V hV hVc hVm σ' hσ W' hW' hsp V₀ hV₀
  refine ⟨L₀, fun τ hT W hW h1 hlev hinv L lv hLL h0 hs C₀ hC₀ hd => ?_⟩
  have hne : W ≠ 0 := fun h => by simp [h] at h1
  have hg : τ.Generic := hgen hSan x D (m + 1) τ W hW hne
  obtain ⟨C₁, hC₁⟩ := hL₀ τ hg (hFac a εf rr hL hSan x D (m + 1) (r' + 1) τ σ' (by omega) (by omega) hg hσ)
    W hW h1 hlev hinv L lv hLL h0 hs
  exact hcont a εf rr hL x D (m + 1) (r' + 1) τ σ' (by omega) (by omega) hT hExp _ C₀ C₁ hC₀ hd hC₁

theorem main (hFac : FacSt) (hSan : LocalCorrespondence.LocalDataNonempty) (hwg : WGauge1St) (havg : X4avgSt) (hexch : SplitZetaMeanExchange)
    (descentField2 : X4gam2St) (hcont : X4contSt) (hgen : X4genSt) (hdm : GammaIndependentOfMeasureDatum)
    (hmean : SplitMeanCommutesAverage (F := F) (k := k)) (hwphi : SplitWhittakerOfAverage (F := F) (k := k)) :
    SplitMeanIdentityLatticeLevels (F := F) (k := k) := by
  intro G m r' hodd hr Q a εf rr hL hNK _ ω Φ E hT hU σ₁ σ₂ hσ₁ hσ₂ hE₁ hE₂ V hV hVc hVm hinv W₁ hW₁ W₂ hW₂
    hS₁ hS₂
  haveI := E.prob
  have hψc : Continuous ⇑(Q.D.ψ⁻¹) := Q.hDm.1 ▸ Q.Dm.cont
  have hψn : Q.D.ψ⁻¹ ≠ 1 := Q.hDm.1 ▸ Q.Dm.ne
  have hwh₂ : ∀ o, E.W₂ o ∈ (E.τ₂ o).Wh Q.Dm.ψ := fun o => by rw [Q.hDm.1]; exact (E.wh o).2
  have hG : GaugeW Q.D E.W₁ ∧ GaugeW Q.D E.W₂ := by
    rcases hU with h | h
    · exact h
    · obtain ⟨o₀⟩ : Nonempty E.Ω := nonempty_of_isProbabilityMeasure E.μ
      constructor
      · obtain ⟨⟨c, C, A, hA, hc⟩, -⟩ := hwg Q.x Q.D (m + 1) (E.τ₁ o₀) Q.D.ψ Q.D.cont Q.D.ne _ (E.wh o₀).1
        exact ⟨c, C, A, hA, fun o μ kk => by rw [Subsingleton.elim o o₀]; exact hc () μ kk⟩
      · obtain ⟨⟨c, C, A, hA, hc⟩, -⟩ := hwg Q.x Q.D (m + 1) (E.τ₂ o₀) _ hψc hψn _ (E.wh o₀).2
        exact ⟨c, C, A, hA, fun o μ kk => by rw [Subsingleton.elim o o₀]; exact hc () μ kk⟩
  obtain ⟨Vl, hVl, hlev⟩ := E.level
  set D' : LocalCorrespondence.Ms Q.x := inverseCharacterDatum Q.D Q.Dm with hD'
  have hNK' : IsCompactMeasureNormalized D' := by
    intro j
    show Q.D.dk j Set.univ = ENNReal.ofReal ((Q.Dm.dx {a | ‖a‖ ≤ 1}).toReal ^ (j * (j + 1) / 2) * _)
    rw [Q.hDm.2]
    exact hNK j
  have hW₂' : W₂ ∈ σ₂.Wh D'.ψ⁻¹ := by
    show W₂ ∈ σ₂.Wh Q.Dm.ψ⁻¹
    rw [Q.hDm.1, inv_inv]; exact hW₂
  obtain ⟨L₁, hL₁⟩ := factor hFac hSan descentField2 hcont hgen hL Q.D m r' hodd hr hNK V hV hVc hVm σ₁ hσ₁ hE₁ W₁ hW₁
    hS₁ Vl hVl
  obtain ⟨L₂, hL₂⟩ := factor hFac hSan descentField2 hcont hgen hL D' m r' hodd hr hNK' V hV hVc hVm σ₂ hσ₂ hE₂ W₂ hW₂'
    hS₂ Vl hVl
  refine ⟨max L₁ L₂, fun L lv hLL h0 hs => ?_⟩
  have hm₁ : ∀ g, Measurable fun o => E.W₁ o g := fun g => by simpa [E.one] using E.meas g 1
  have hm₂ : ∀ g, Measurable fun o => E.W₂ o g := fun g => by simpa [E.one] using E.meas 1 g
  obtain ⟨g₁, -, v₁, n₁⟩ := havg Q.x Q.D (m + 1) r' hr E.Ω E.W₁ hG.1
    (leftPsi_of_mem_whittaker _ E.τ₁ _ fun o => (E.wh o).1) ⟨Vl, hVl, fun o g h hh => (hlev o g h hh).1⟩ hm₁ L lv
  obtain ⟨g₂, -, v₂, n₂⟩ := havg Q.x D' (m + 1) r' hr E.Ω E.W₂ hG.2
    (leftPsi_of_mem_whittaker D'.ψ E.τ₂ _ hwh₂) ⟨Vl, hVl, fun o g h hh => (hlev o g h hh).2.1⟩ hm₂ L lv
  have hfi : Integrable E.f E.μ := by simpa [E.one] using E.integ 1 1
  obtain ⟨f', hf'm, hf'b, hff'⟩ := exists_meas E.μ E.f hfi E.fb
  obtain ⟨hg₁', hl₁'⟩ := hwg Q.x Q.D (r' + 1) σ₁ _ hψc hψn W₁ hW₁
  obtain ⟨hg₂', hl₂'⟩ := hwg Q.x Q.D (r' + 1) σ₂ _ Q.D.cont Q.D.ne W₂ hW₂
  obtain ⟨C₀, hC₀⟩ := hexch Q.x Q.D (m + 1) r' hr E.Ω E.μ E.prob
    (fun o => iteratedColumnAverage Q.D (m + 1) (r' + 1) lv (twistedColumnAverage Q.D (m + 1) r' L (E.W₁ o)))
    (fun o => iteratedColumnAverage Q.Dm (m + 1) (r' + 1) lv (twistedColumnAverage Q.Dm (m + 1) r' L (E.W₂ o)))
    f' hf'm hf'b g₁ g₂ v₁ v₂ (fun x y => (n₁ x).mul (n₂ y)) W₁ W₂ hg₁' hl₁' hg₂' hl₂'
  refine ⟨min C₀ 0, fun s hsC => ?_⟩
  obtain ⟨-, heq⟩ := hC₀ s (hsC.trans_le (min_le_left _ _))
  have hfun : Q.SplitWhittakerOfTestFunction (Q.natPhi (m + 1) (r' + 1) lv (Q.latAvg (m + 1) r' L Φ)) = fun x₁ x₂ =>
      ∫ o, f' o * iteratedColumnAverage Q.D (m + 1) (r' + 1) lv (twistedColumnAverage Q.D (m + 1) r' L (E.W₁ o)) x₁ *
        iteratedColumnAverage Q.Dm (m + 1) (r' + 1) lv (twistedColumnAverage Q.Dm (m + 1) r' L (E.W₂ o)) x₂ ∂E.μ := by
    funext x₁ x₂
    rw [hwphi G m r' hr Q ω Φ hT L lv x₁ x₂, hmean G m r' hr Q Φ E hG.1 hG.2 L lv x₁ x₂]
    refine integral_congr_ae ?_
    filter_upwards [hff'] with o ho
    rw [ho]
  have hpt : ∀ o,
      DualZetaIntegral Q.D (m + 1) (r' + 1) (iteratedColumnAverage Q.D (m + 1) (r' + 1) lv (twistedColumnAverage Q.D (m + 1) r' L (E.W₁ o))) W₁ s =
        rankinSelbergGamma Q.D (E.τ₁ o) σ₁ (1 / 2 + s) ∧
      DualZetaIntegral Q.D (m + 1) (r' + 1) (iteratedColumnAverage Q.Dm (m + 1) (r' + 1) lv (twistedColumnAverage Q.Dm (m + 1) r' L (E.W₂ o))) W₂ s =
        rankinSelbergGamma Q.Dm (E.τ₂ o) σ₂ (1 / 2 + s) := by
    intro o
    refine ⟨hL₁ (E.τ₁ o) (E.temp a εf rr hL o).1 (E.W₁ o) (E.wh o).1 (E.one o).1
      (fun g h hh => (hlev o g h hh).1) ?_ L lv (by omega) (by omega) (fun i => by have := hs i; omega)
      (min C₀ 0) (min_le_right _ _) (fun z hz => ((hC₀ z (hz.trans_le (min_le_left _ _))).1 o).1) s hsC, ?_⟩
    · rintro g p ⟨p', hp, hpl, hpv⟩
      exact (hinv o g g p' p' hp hp hpl hpl p p hpv hpv).1
    rw [← hdm Q.x Q.Dm D' rfl rfl (m + 1) (r' + 1) (E.τ₂ o) σ₂ (1 / 2 + s)]
    refine hL₂ (E.τ₂ o) (E.temp a εf rr hL o).2 (E.W₂ o) (hwh₂ o) (E.one o).2
      (fun g h hh => (hlev o g h hh).2.1) ?_ L lv (by omega) (by omega) (fun i => by have := hs i; omega)
      (min C₀ 0) (min_le_right _ _) (fun z hz => ((hC₀ z (hz.trans_le (min_le_left _ _))).1 o).2) s hsC
    rintro g p ⟨p', hp, hpl, hpv⟩
    exact (hinv o g g p' p' hp hp hpl hpl p p hpv hpv).2.1
  show SplitDualZetaIntegral Q.D (m + 1) (r' + 1) (Q.SplitWhittakerOfTestFunction (Q.natPhi (m + 1) (r' + 1) lv (Q.latAvg (m + 1) r' L Φ))) W₁ W₂ s = _
  rw [hfun, heq]
  refine integral_congr_ae ?_
  filter_upwards [hff'] with o ho
  rw [← ho, (hpt o).1, (hpt o).2]

end ArtinGaloisProofs.SplitMeanFactorization

theorem ArtinGalois.EllipticWhittakerLocal.splitLatticeMeanOfParts_holds : ArtinGalois.EllipticWhittakerLocal.SplitLatticeMeanOfParts := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitLatticeMeanOfParts
  intro F k _ _ _ _ _ hFac hSan hwg _ havg hexch descentField2 hcont hgen hdm hmean hwphi
  exact ArtinGaloisProofs.SplitMeanFactorization.main hFac hSan hwg havg hexch descentField2 hcont hgen hdm hmean hwphi

end
