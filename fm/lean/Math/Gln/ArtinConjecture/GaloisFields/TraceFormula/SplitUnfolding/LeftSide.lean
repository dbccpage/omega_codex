import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfolding.LeftIntegrability
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnfoldingIwasawa
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS
attribute [local instance 2000] LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
open scoped ENNReal NNReal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem C_eq (Q : QS G) (m r' : ℕ) (hmr : 2 * (r' + 1) < m + 1) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ) (s : ℂ) :
    Q.splitProportionalityFactor (cc G m r') ω₁ ω₂ s = ((‖((t2 Q : Q.x.Kˣ) : Q.x.K)‖ ^ (r' + 1) * ‖((t2 Q : Q.x.Kˣ) : Q.x.K)‖ ^ (r' + 1) : ℝ) : ℂ) ^
        ρc (m + 1) (r' + 1) * ((‖((t2 Q : Q.x.Kˣ) : Q.x.K)‖ ^ (r' + 1) * ‖((t2 Q : Q.x.Kˣ) : Q.x.K)‖ ^ (r' + 1) : ℝ) : ℂ) ^ s *
      ((ω₁ (-t2 Q) : ℂ) * (ω₂ (t2 Q) : ℂ)) := by
  set L : ℝ := ‖((t2 Q : Q.x.Kˣ) : Q.x.K)‖ with hL
  have hd : algebraMap k Q.x.K ((d2 G : kˣ) : k) = 2 * Q.dv := by
    simp [d2, QS.dv, map_mul, map_ofNat]
  have hσ : G.c.σ ((d2 G : kˣ) : k) = -((d2 G : kˣ) : k) := by
    simp only [d2, Units.val_mk0, map_mul, map_ofNat, G.δσ]; ring
  have hav : ∀ j : ℕ, ‖algebraMap k Q.x.K (((d2 G ^ j : kˣ)) : k)‖ * ‖algebraMap k Q.x.K (G.c.σ ((d2 G ^ j : kˣ) : k))‖ =
      L ^ j * L ^ j := fun j => by
    rw [Units.val_pow_eq_pow_val, map_pow, map_pow, map_pow, hσ, map_neg, hd, norm_pow, norm_pow, norm_neg, hL, t2_val]
  have hu₁ : Units.map (algebraMap k Q.x.K).toMonoidHom (-d2 G) = -t2 Q := Units.ext (by
    simp only [Units.coe_map, Units.val_neg, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_neg, hd, t2_val])
  have hu₂ : Units.map ((algebraMap k Q.x.K).comp G.c.σ.toRingHom).toMonoidHom (-d2 G) = t2 Q := Units.ext (by
    simp only [Units.coe_map, Units.val_neg, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, RingHom.coe_comp,
      Function.comp_apply]
    rw [show G.c.σ.toRingHom (-((d2 G : kˣ) : k)) = G.c.σ (-((d2 G : kˣ) : k)) from rfl, map_neg, hσ, neg_neg, hd, t2_val])
  unfold QS.splitProportionalityFactor cc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hav, hav, hu₁, hu₂]
  have hX : 0 ≤ L ^ (r' + 1) * L ^ (r' + 1) := by positivity
  have hj : ρc (m + 1) (r' + 1) = (((((m - r' - 1 : ℕ) : ℝ) / 2 : ℝ)) : ℂ) := by
    unfold ρc
    have h1 : ((m - r' - 1 : ℕ) : ℝ) = (m : ℝ) - r' - 1 := by
      rw [Nat.cast_sub (show 1 ≤ m - r' by omega), Nat.cast_sub (show r' ≤ m by omega)]; simp
    rw [h1]
    push_cast
    ring
  have e1 : ((L ^ ((r' + 1) * (m - r' - 1)) * L ^ ((r' + 1) * (m - r' - 1)) : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((L ^ (r' + 1) * L ^ (r' + 1) : ℝ) : ℂ) ^ ρc (m + 1) (r' + 1) := by
    rw [hj, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow hX]
    congr 1
    rw [pow_mul, ← mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hX]
    ring_nf
  rw [e1]
  ring


theorem pt_F (hpt : SplitPointwiseUnfolding (F := F) (k := k)) (Q : QS G) (m r' : ℕ) (hmr : 2 * (r' + 1) < m + 1)
    (hK : IsCompactMeasureNormalized Q.D) (hKy : IsCompactMeasureNormalized Q.Dy) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)} {ω₁ ω₂ : Q.x.Kˣ →* ℂˣ} (hc₁ : σ₁.IsCentralCharacter ω₁) (hc₂ : σ₂.IsCentralCharacter ω₂)
    {W₁ W₂ : Q.x.G (r' + 1) → ℂ} (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ⁻¹) (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ) (s : ℂ)
    {T₁ T₂ : IwasawaIndex Q.x (r' + 1) ≃ᵐ IwasawaIndex Q.x (r' + 1)}
    (hA₁ : ∀ i, IwasawaMatrix Q.D (T₁ i) = ((-t2 Q : Q.x.Kˣ) : Q.x.K) • IwasawaMatrix Q.D i ∧ dl (T₁ i) = dl i)
    (hA₂ : ∀ i, IwasawaMatrix Q.D (T₂ i) = ((t2 Q : Q.x.Kˣ) : Q.x.K) • IwasawaMatrix Q.D i ∧ dl (T₂ i) = dl i)
    (i : IwasawaIndex Q.x (r' + 1) × IwasawaIndex Q.x (r' + 1))
    (hfin : ev W₁ (IwasawaMatrix Q.D i.1) * ev W₂ (IwasawaMatrix Q.D i.2) ≠ 0 →
      (∫⁻ z, ∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1) (trZ Q (m + 1) r' Φ z) (IwasawaMatrix Q.D i.1) (IwasawaMatrix Q.D i.2) p‖₊ : ℝ≥0∞)
        ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1) ∂dz Q (r' + 1)) < ⊤) :
    Kf Q (m + 1) (r' + 1) W₁ W₂ s (T₁ i.1, T₂ i.2) *
        ∫ b, SliceIntegratedIntegrand Q (m + 1) (r' + 1) Φ (T₁ i.1, T₂ i.2) b ∂((β Q (r' + 1)).prod (β Q (r' + 1))) =
      Q.splitProportionalityFactor (cc G m r') ω₁ ω₂ s * ∫ z, UnfoldedIwasawaIntegrand Q (m + 1) r' Φ W₁ W₂ s (z, i) ∂dz Q (r' + 1) := by
  obtain ⟨i₁, i₂⟩ := i
  dsimp only at hfin ⊢
  set L : ℝ := ‖((t2 Q : Q.x.Kˣ) : Q.x.K)‖ with hL
  set E : ℝ := ee (IwasawaMatrix Q.D i₁) (IwasawaMatrix Q.D i₂) with hE
  have hE0 : 0 < E := mul_pos (norm_pos_iff.2 (det_Am_ne _ _)) (norm_pos_iff.2 (det_Am_ne _ _))
  have ha : 0 ≤ L ^ (r' + 1) * L ^ (r' + 1) := by positivity
  have eK : Kf Q (m + 1) (r' + 1) W₁ W₂ s (T₁ i₁, T₂ i₂) = dl i₁ * dl i₂ *
      ((((L ^ (r' + 1) * L ^ (r' + 1) * E : ℝ) : ℂ) ^ ρc (m + 1) (r' + 1)) * (((L ^ (r' + 1) * L ^ (r' + 1) * E : ℝ) : ℂ) ^ s)) *
      (((ω₁ (-t2 Q) : ℂ) * ev W₁ (IwasawaMatrix Q.D i₁)) * ((ω₂ (t2 Q) : ℂ) * ev W₂ (IwasawaMatrix Q.D i₂))) := by
    unfold Kf
    rw [(hA₁ i₁).1, (hA₂ i₂).1, (hA₁ i₁).2, (hA₂ i₂).2, ee_smul_smul_eq_norm_pow_mul, ev_smul hc₁ hW₁ _ _ (det_Am_ne _ _),
      ev_smul hc₂ hW₂ _ _ (det_Am_ne _ _), Units.val_neg, norm_neg, ← hL, ← hE]
  have eR : ∀ z, UnfoldedIwasawaIntegrand Q (m + 1) r' Φ W₁ W₂ s (z, (i₁, i₂)) = (dl i₁ * dl i₂ * ev W₁ (IwasawaMatrix Q.D i₁) * ev W₂ (IwasawaMatrix Q.D i₂) *
      ((E : ℝ) : ℂ) ^ (s - ρc (m + 1) (r' + 1))) * (TranslatedOrbitalIntegral Q (m + 1) r' Φ z (IwasawaMatrix Q.D i₁) (IwasawaMatrix Q.D i₂) * ψz Q r' z) := by
    intro z; unfold UnfoldedIwasawaIntegrand; rw [← hE]; ring
  simp only [eR]
  rw [integral_const_mul, eK, C_eq Q m r' hmr ω₁ ω₂ s, ← hL]
  by_cases hW : ev W₁ (IwasawaMatrix Q.D i₁) * ev W₂ (IwasawaMatrix Q.D i₂) = 0
  · rcases mul_eq_zero.1 hW with h | h <;> simp [h]
  · have hb : ∫ b, SliceIntegratedIntegrand Q (m + 1) (r' + 1) Φ (T₁ i₁, T₂ i₂) b ∂((β Q (r' + 1)).prod (β Q (r' + 1))) =
        ((E : ℝ) : ℂ) ^ (-((m + 1 : ℂ) - (r' + 1) - 1)) *
          ∫ z, TranslatedOrbitalIntegral Q (m + 1) r' Φ z (IwasawaMatrix Q.D i₁) (IwasawaMatrix Q.D i₂) * ψz Q r' z ∂dz Q (r' + 1) := by
      unfold SliceIntegratedIntegrand
      dsimp only
      rw [(hA₁ i₁).1, (hA₂ i₂).1]
      exact pt_eq hpt Q m r' hmr hK hKy hΦ _ _ (det_Am_ne _ _) (det_Am_ne _ _) (hfin hW)
    rw [hb, show ((L ^ (r' + 1) * L ^ (r' + 1) * E : ℝ) : ℂ) = ((L ^ (r' + 1) * L ^ (r' + 1) : ℝ) : ℂ) * ((E : ℝ) : ℂ) from
      Complex.ofReal_mul _ _, Complex.mul_cpow_ofReal_nonneg ha hE0.le, Complex.mul_cpow_ofReal_nonneg ha hE0.le]
    have hE0' : ((E : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hE0.ne'
    have e2 : ((E : ℝ) : ℂ) ^ ρc (m + 1) (r' + 1) * ((E : ℝ) : ℂ) ^ s * ((E : ℝ) : ℂ) ^ (-((m + 1 : ℂ) - (r' + 1) - 1)) =
        ((E : ℝ) : ℂ) ^ (s - ρc (m + 1) (r' + 1)) := by
      rw [← Complex.cpow_add _ _ hE0', ← Complex.cpow_add _ _ hE0']
      congr 1
      unfold ρc
      push_cast
      ring
    calc _ = (((L ^ (r' + 1) * L ^ (r' + 1) : ℝ) : ℂ) ^ ρc (m + 1) (r' + 1) * ((L ^ (r' + 1) * L ^ (r' + 1) : ℝ) : ℂ) ^ s *
          ((ω₁ (-t2 Q) : ℂ) * (ω₂ (t2 Q) : ℂ))) * (dl i₁ * dl i₂ * ev W₁ (IwasawaMatrix Q.D i₁) * ev W₂ (IwasawaMatrix Q.D i₂) *
          (((E : ℝ) : ℂ) ^ ρc (m + 1) (r' + 1) * ((E : ℝ) : ℂ) ^ s * ((E : ℝ) : ℂ) ^ (-((m + 1 : ℂ) - (r' + 1) - 1)))) *
          ∫ z, TranslatedOrbitalIntegral Q (m + 1) r' Φ z (IwasawaMatrix Q.D i₁) (IwasawaMatrix Q.D i₂) * ψz Q r' z ∂dz Q (r' + 1) := by ring
      _ = _ := by rw [e2]; ring


theorem lhs_eq (hpt : SplitPointwiseUnfolding (F := F) (k := k)) (Q : QS G) (m r' : ℕ) (hmr : 2 * (r' + 1) < m + 1) (hK : IsCompactMeasureNormalized Q.D)
    (hKy : IsCompactMeasureNormalized Q.Dy) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)} {ω₁ ω₂ : Q.x.Kˣ →* ℂˣ} (hc₁ : σ₁.IsCentralCharacter ω₁) (hc₂ : σ₂.IsCentralCharacter ω₂)
    {W₁ W₂ : Q.x.G (r' + 1) → ℂ} (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ⁻¹)
    (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ) (s : ℂ) (hB : UnfoldingAbsoluteIntegral Q m r' Φ W₁ W₂ s < ⊤)
    (hI : Integrable (UnfoldedIwasawaIntegrand Q (m + 1) r' Φ W₁ W₂ s) (μR Q (r' + 1))) :
    Integrable (SplitUnfoldingIntegrand₂ Q (m + 1) (r' + 1) Φ W₁ W₂ s fun _ => True) (μΩ Q (r' + 1)) ∧
    ∫ w, SplitUnfoldingIntegrand₂ Q (m + 1) (r' + 1) Φ W₁ W₂ s (fun _ => True) w ∂μΩ Q (r' + 1) =
      Q.splitProportionalityFactor (cc G m r') ω₁ ω₂ s * ∫ w, UnfoldedIwasawaIntegrand Q (m + 1) r' Φ W₁ W₂ s w ∂μR Q (r' + 1) := by
  open ArtinGaloisProofs.SplitLatticeFubini in
  let _ : MeasurableSpace (RamanujanSelberg.KO Q.x.v (r' + 1)) :=
    LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO Q.x (r' + 1)
  have hr : r' + 1 ≤ m + 1 := by omega
  have := sFinite_om Q (m + 1) (r' + 1)
  have := sFinite_zm Q r'
  have := pt_borel Q (m + 1) (r' + 1)
  have := isFiniteMeasure_maximalCompactMeasure Q hK (r' + 1)
  have hsf : SFinite (Q.D.dk (r' + 1)) := inferInstance
  have : SFinite (νI Q.D (r' + 1)) := sFiniteIwasawaMeasure _ _
  have := sFinite_unitriangularMeasure Q (r' + 1)
  have hW₁c := continuous_of_mem_whittaker σ₁ Q.D.ψ⁻¹ W₁ hW₁
  have hW₂c := continuous_of_mem_whittaker σ₂ Q.D.ψ W₂ hW₂
  set c : ℂ := s - ρc (m + 1) (r' + 1) with hc
  have hcre : c.re = s.re - ((m + 1 : ℝ) - (r' + 1) - 1) / 2 := by
    rw [hc, ρc]; simp
  set B : VectorPair₂ Q (r' + 1) → Q.x.G (r' + 1) → Q.x.G (r' + 1) → OrbitalParameterSpace Q (m + 1) (r' + 1) → ℂ :=
    fun z a₁ a₂ p => translatedOrbitalIntegrand Q (m + 1) r' Φ a₁.val a₂.val z p with hBd
  have hBc : Continuous fun q : TT Q (m + 1) r' => B q.1 q.2.1 q.2.2.1 q.2.2.2 :=
    continuous_orbitalIntegrand Q (m + 1) r' hr Φ hΦ.1
  have hN : ∫⁻ z, ∑' μ₁, ∑' μ₂, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand Q.D (om Q (m + 1) (r' + 1)) B W₁ W₂ c z μ₁ k₁ μ₂ k₂
      ∂Q.D.dk (r' + 1) ∂Q.D.dk (r' + 1) ∂(zm Q r') < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq ?_) hB
    refine lintegral_congr fun z => tsum_congr fun μ₁ => tsum_congr fun μ₂ => lintegral_congr fun k₁ =>
      lintegral_congr fun k₂ => ?_
    simp only [IteratedBoundIntegrand, hcre]
    erw [ev_pt' Q.D W₁ μ₁ k₁, ev_pt' Q.D W₂ μ₂ k₂]
    rfl
  obtain ⟨T₁, hT₁, hA₁⟩ := scale Q.D (r' + 1) (-t2 Q)
  obtain ⟨T₂, hT₂, hA₂⟩ := scale Q.D (r' + 1) (t2 Q)
  have hTT : MeasurePreserving (T₁.prodCongr T₂) ((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1)))
      ((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1))) := hT₁.prod hT₂
  have hEE : ∀ (μ₁ : Fin (r' + 1) → ℤ) (k₁ : RamanujanSelberg.KO Q.x.v (r' + 1)) (μ₂ : Fin (r' + 1) → ℤ) (k₂ : RamanujanSelberg.KO Q.x.v (r' + 1)),
      ∫⁻ z, IteratedBoundIntegrand Q.D (om Q (m + 1) (r' + 1)) B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂zm Q r' =
      ‖dl ((μ₁, k₁) : IwasawaIndex Q.x (r' + 1))‖ₑ * ‖dl ((μ₂, k₂) : IwasawaIndex Q.x (r' + 1))‖ₑ *
        ‖ev W₁ (IwasawaMatrix Q.D ((μ₁, k₁) : IwasawaIndex Q.x (r' + 1)))‖ₑ * ‖ev W₂ (IwasawaMatrix Q.D ((μ₂, k₂) : IwasawaIndex Q.x (r' + 1)))‖ₑ *
        ENNReal.ofReal (ee (IwasawaMatrix Q.D ((μ₁, k₁) : IwasawaIndex Q.x (r' + 1))) (IwasawaMatrix Q.D ((μ₂, k₂) : IwasawaIndex Q.x (r' + 1))) ^
          (s.re - ((m + 1 : ℝ) - (r' + 1) - 1) / 2)) *
        (∫⁻ z, ∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1) (trZ Q (m + 1) r' Φ z) (IwasawaMatrix Q.D ((μ₁, k₁) : IwasawaIndex Q.x (r' + 1)))
          (IwasawaMatrix Q.D ((μ₂, k₂) : IwasawaIndex Q.x (r' + 1))) p‖₊ : ℝ≥0∞) ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1) ∂dz Q (r' + 1)) := by
    intro μ₁ k₁ μ₂ k₂
    set C0 : ℝ≥0∞ := (‖wt Q.x μ₁ * wt Q.x μ₂‖₊ : ℝ≥0∞) * (‖W₁ (ptG Q.D μ₁ k₁)‖₊ : ℝ≥0∞) *
      (‖W₂ (ptG Q.D μ₂ k₂)‖₊ : ℝ≥0∞) * ENNReal.ofReal ((‖(pt Q.D μ₁ k₁).det‖ * ‖(pt Q.D μ₂ k₂).det‖) ^ c.re) with hC0
    have e : ∀ z, IteratedBoundIntegrand Q.D (om Q (m + 1) (r' + 1)) B W₁ W₂ c z μ₁ k₁ μ₂ k₂ =
        C0 * ∫⁻ p, (‖B z (ptG Q.D μ₁ k₁) (ptG Q.D μ₂ k₂) p‖₊ : ℝ≥0∞) ∂om Q (m + 1) (r' + 1) := fun z => by
      unfold IteratedBoundIntegrand; rw [hC0]; ring
    have hC0t : C0 ≠ ⊤ := by
      rw [hC0]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
        ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
    rw [lintegral_congr e, lintegral_const_mul' _ _ hC0t, hC0, ev_iwasawaMatrix_mk, ev_iwasawaMatrix_mk, hcre, nnnorm_mul, ENNReal.coe_mul]
    rfl
  have hgL := gL_int hpt Q m r' hmr hK hKy hΦ hc₁ hc₂ hW₁ hW₂ s hB
  have hR := Req_mp Q (r' + 1) hK
  have eL : SplitUnfoldingIntegrand₂ Q (m + 1) (r' + 1) Φ W₁ W₂ s (fun _ => True) = gL Q (m + 1) (r' + 1) Φ W₁ W₂ s ∘ Req Q (r' + 1) :=
    funext fun w => by rw [Function.comp_apply, Req_apply]; exact L_eq Q (m + 1) (r' + 1) Φ hW₁ hW₂ s w
  refine ⟨eL ▸ (hR.integrable_comp_emb (Req Q (r' + 1)).measurableEmbedding).2 hgL, ?_⟩
  rw [eL]
  show ∫ w, gL Q (m + 1) (r' + 1) Φ W₁ W₂ s (Req Q (r' + 1) w) ∂μΩ Q (r' + 1) = _
  rw [hR.integral_comp' (gL Q (m + 1) (r' + 1) Φ W₁ W₂ s), integral_prod _ hgL]
  have eF : ∀ i, ∫ b, gL Q (m + 1) (r' + 1) Φ W₁ W₂ s (i, b) ∂((β Q (r' + 1)).prod (β Q (r' + 1))) =
      Kf Q (m + 1) (r' + 1) W₁ W₂ s i * ∫ b, SliceIntegratedIntegrand Q (m + 1) (r' + 1) Φ i b ∂((β Q (r' + 1)).prod (β Q (r' + 1))) :=
    fun i => by
      show ∫ b, Kf Q (m + 1) (r' + 1) W₁ W₂ s i * SliceIntegratedIntegrand Q (m + 1) (r' + 1) Φ i b ∂((β Q (r' + 1)).prod (β Q (r' + 1))) = _
      exact integral_const_mul _ _
  simp only [eF]
  have hF : Integrable (fun i => Kf Q (m + 1) (r' + 1) W₁ W₂ s i *
      ∫ b, SliceIntegratedIntegrand Q (m + 1) (r' + 1) Φ i b ∂((β Q (r' + 1)).prod (β Q (r' + 1))))
      ((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1))) :=
    hgL.integral_prod_left.congr (Filter.Eventually.of_forall eF)
  rw [← hTT.integral_comp' (fun i => Kf Q (m + 1) (r' + 1) W₁ W₂ s i *
      ∫ b, SliceIntegratedIntegrand Q (m + 1) (r' + 1) Φ i b ∂((β Q (r' + 1)).prod (β Q (r' + 1))))]
  have hG₁ : Integrable (fun i : IwasawaIndex Q.x (r' + 1) × IwasawaIndex Q.x (r' + 1) => Kf Q (m + 1) (r' + 1) W₁ W₂ s (T₁ i.1, T₂ i.2) *
      ∫ b, SliceIntegratedIntegrand Q (m + 1) (r' + 1) Φ (T₁ i.1, T₂ i.2) b ∂((β Q (r' + 1)).prod (β Q (r' + 1))))
      ((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1))) :=
    (hTT.integrable_comp_emb (T₁.prodCongr T₂).measurableEmbedding).2 hF
  have hI' : Integrable (UnfoldedIwasawaIntegrand Q (m + 1) r' Φ W₁ W₂ s)
      ((dz Q (r' + 1)).prod ((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1)))) := hI
  have hG₂ : Integrable (fun i => Q.splitProportionalityFactor (cc G m r') ω₁ ω₂ s * ∫ z, UnfoldedIwasawaIntegrand Q (m + 1) r' Φ W₁ W₂ s (z, i) ∂dz Q (r' + 1))
      ((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1))) := hI'.integral_prod_right.const_mul _
  have hae : ∀ μ₁, ∀ᵐ k₁ ∂Q.D.dk (r' + 1), ∀ μ₂, ∀ᵐ k₂ ∂Q.D.dk (r' + 1),
      Kf Q (m + 1) (r' + 1) W₁ W₂ s (T₁ ((μ₁, k₁) : IwasawaIndex Q.x (r' + 1)), T₂ ((μ₂, k₂) : IwasawaIndex Q.x (r' + 1))) *
        ∫ b, SliceIntegratedIntegrand Q (m + 1) (r' + 1) Φ (T₁ ((μ₁, k₁) : IwasawaIndex Q.x (r' + 1)), T₂ ((μ₂, k₂) : IwasawaIndex Q.x (r' + 1))) b
          ∂((β Q (r' + 1)).prod (β Q (r' + 1))) =
        Q.splitProportionalityFactor (cc G m r') ω₁ ω₂ s * ∫ z, UnfoldedIwasawaIntegrand Q (m + 1) r' Φ W₁ W₂ s
          (z, (((μ₁, k₁) : IwasawaIndex Q.x (r' + 1)), ((μ₂, k₂) : IwasawaIndex Q.x (r' + 1)))) ∂dz Q (r' + 1) := by
    intro μ₁
    filter_upwards [ae_fin Q.D (zm Q r') (om Q (m + 1) (r' + 1)) B W₁ W₂ c hBc hW₁c hW₂c hN μ₁] with k₁ h1 μ₂
    filter_upwards [h1 μ₂] with k₂ h2
    refine pt_F hpt Q m r' hmr hK hKy hΦ hc₁ hc₂ hW₁ hW₂ s hA₁ hA₂
      (((μ₁, k₁) : IwasawaIndex Q.x (r' + 1)), ((μ₂, k₂) : IwasawaIndex Q.x (r' + 1))) fun hW => ?_
    have hne := mul_ne_zero_iff.1 hW
    refine enorm_mul_cancel ?_ (le_of_eq (hEE μ₁ k₁ μ₂ k₂).symm) h2
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
    · exact enorm_ne_zero.2 (iwasawaModulus_ne_zero _)
    · exact enorm_ne_zero.2 (iwasawaModulus_ne_zero _)
    · exact enorm_ne_zero.2 hne.1
    · exact enorm_ne_zero.2 hne.2
    · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (mul_pos (norm_pos_iff.2 (det_Am_ne _ _))
        (norm_pos_iff.2 (det_Am_ne _ _))) _)).ne'
  show ∫ i : IwasawaIndex Q.x (r' + 1) × IwasawaIndex Q.x (r' + 1), Kf Q (m + 1) (r' + 1) W₁ W₂ s (T₁ i.1, T₂ i.2) *
      ∫ b, SliceIntegratedIntegrand Q (m + 1) (r' + 1) Φ (T₁ i.1, T₂ i.2) b ∂((β Q (r' + 1)).prod (β Q (r' + 1)))
      ∂((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1))) = _
  rw [nest_congr Q.D _ _ hG₁ hG₂ hae, integral_const_mul]
  congr 1
  exact (integral_prod_symm _ hI').symm

end ArtinGaloisProofs.SplitUnfoldingIwasawa
