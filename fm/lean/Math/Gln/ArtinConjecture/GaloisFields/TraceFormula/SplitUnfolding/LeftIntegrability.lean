import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfolding.Measurability
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PairingKirillovForms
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

section gen
variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r : ℕ}

theorem int_νI [SFinite (D.dk r)] (h : IwasawaIndex x r → ℂ) (hh : Integrable h (νI D r)) :
    ∫ i, h i ∂νI D r = ∑' μ, ∫ k, h (μ, k) ∂D.dk r := by
  have h' : Integrable (fun i : (Fin r → ℤ) × RamanujanSelberg.KO x.v r => h i) (Measure.count.prod (D.dk r)) := hh
  show ∫ i : (Fin r → ℤ) × RamanujanSelberg.KO x.v r, h i ∂(Measure.count.prod (D.dk r)) = _
  rw [integral_prod _ h', integral_countable h'.integral_prod_left]
  refine tsum_congr fun μ => ?_
  rw [show (Measure.count.real {μ} : ℝ) = 1 by simp [Measure.real], one_smul]

theorem ae_νI [SFinite (D.dk r)] {p : IwasawaIndex x r → Prop} (h : ∀ᵐ i ∂νI D r, p i) : ∀ μ, ∀ᵐ k ∂D.dk r, p (μ, k) := by
  have h' : ∀ᵐ i ∂(Measure.count.prod (D.dk r) : Measure ((Fin r → ℤ) × RamanujanSelberg.KO x.v r)), p i := h
  have h2 := Measure.ae_ae_of_ae_prod h'
  intro μ
  by_contra hc
  have h3 := ae_iff.1 h2
  have : μ ∈ {a : Fin r → ℤ | ¬∀ᵐ k ∂D.dk r, p (a, k)} := hc
  have h4 : (Measure.count : Measure (Fin r → ℤ)) {a | ¬∀ᵐ k ∂D.dk r, p (a, k)} ≠ 0 := by
    rw [Ne, Measure.count_eq_zero_iff]
    exact Set.nonempty_iff_ne_empty.1 ⟨μ, this⟩
  exact h4 h3

theorem nest [SFinite (D.dk r)] (G : IwasawaIndex x r × IwasawaIndex x r → ℂ) (hG : Integrable G ((νI D r).prod (νI D r))) :
    ∫ i, G i ∂((νI D r).prod (νI D r)) = ∑' μ₁, ∫ k₁, ∑' μ₂, ∫ k₂, G ((μ₁, k₁), (μ₂, k₂)) ∂D.dk r ∂D.dk r := by
  have : SFinite (νI D r) := sFiniteIwasawaMeasure D r
  rw [integral_prod _ hG, int_νI D _ hG.integral_prod_left]
  refine tsum_congr fun μ₁ => integral_congr_ae ?_
  filter_upwards [ae_νI D hG.prod_right_ae μ₁] with k₁ hk₁
  exact int_νI D _ hk₁

theorem nest_congr [SFinite (D.dk r)] (G₁ G₂ : IwasawaIndex x r × IwasawaIndex x r → ℂ) (h₁ : Integrable G₁ ((νI D r).prod (νI D r)))
    (h₂ : Integrable G₂ ((νI D r).prod (νI D r)))
    (h : ∀ μ₁, ∀ᵐ k₁ ∂D.dk r, ∀ μ₂, ∀ᵐ k₂ ∂D.dk r, G₁ ((μ₁, k₁), (μ₂, k₂)) = G₂ ((μ₁, k₁), (μ₂, k₂))) :
    ∫ i, G₁ i ∂((νI D r).prod (νI D r)) = ∫ i, G₂ i ∂((νI D r).prod (νI D r)) := by
  rw [nest D G₁ h₁, nest D G₂ h₂]
  refine tsum_congr fun μ₁ => integral_congr_ae ?_
  filter_upwards [h μ₁] with k₁ hk₁
  exact tsum_congr fun μ₂ => integral_congr_ae (hk₁ μ₂)

theorem ev_smul {n : ℕ} {σ : LocalCorrespondence.Irr x n} {ω : x.Kˣ →* ℂˣ} (hc : σ.IsCentralCharacter ω) {ψ : AddChar x.K Circle} {W : x.G n → ℂ}
    (hW : W ∈ σ.Wh ψ) (l : x.Kˣ) (M : Matrix (Fin n) (Fin n) x.K) (h : M.det ≠ 0) :
    ev W ((l : x.K) • M) = (ω l : ℂ) * ev W M := by
  obtain ⟨Λ, a, -, rfl⟩ := hW
  have h' : ((l : x.K) • M).det ≠ 0 := by
    rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ l.ne_zero) h
  unfold ev
  rw [dif_pos h', dif_pos h]
  have e : GeneralLinearGroup.mkOfDetNeZero ((l : x.K) • M) h' = GeneralLinearGroup.mkOfDetNeZero M h * RamanujanSelberg.blockScalarDiagonal n l := by
    refine Units.ext ?_
    ext i j
    simp [RamanujanSelberg.blockScalarDiagonal, Matrix.mul_diagonal, mul_comm]
  rw [e]
  show Λ (σ.π (GeneralLinearGroup.mkOfDetNeZero M h * RamanujanSelberg.blockScalarDiagonal n l) a) = _ * Λ (σ.π (GeneralLinearGroup.mkOfDetNeZero M h) a)
  rw [map_mul, Module.End.mul_apply, hc l a, map_smul, map_smul, smul_eq_mul]

end gen


variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

def t2 (Q : QS G) : Q.x.Kˣ := Units.mk0 (2 * Q.dv) (ArtinGaloisProofs.SupercuspidalFixedPlace.two_mul_dv_ne_zero Q)

theorem t2_val (Q : QS G) : ((t2 Q : Q.x.Kˣ) : Q.x.K) = 2 * Q.dv := rfl

theorem pt_abs (hpt : SplitPointwiseUnfolding (F := F) (k := k)) (Q : QS G) (m r' : ℕ) (hmr : 2 * (r' + 1) < m + 1)
    (hK : IsCompactMeasureNormalized Q.D) (hKy : IsCompactMeasureNormalized Q.Dy) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) (a₁ a₂ : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) (h₁ : a₁.det ≠ 0) (h₂ : a₂.det ≠ 0) :
    (∫⁻ b, ∫⁻ y, (‖Q.SplitUnfoldingIntegrand (m + 1) (r' + 1) Φ (((-t2 Q : Q.x.Kˣ) : Q.x.K) • a₁) (((t2 Q : Q.x.Kˣ) : Q.x.K) • a₂) b y‖₊ : ℝ≥0∞)
        ∂Q.SplitSliceProductMeasure (m + 1) (r' + 1) ∂((β Q (r' + 1)).prod (β Q (r' + 1)))) =
      ENNReal.ofReal ((ee a₁ a₂) ^ (-((m + 1 : ℝ) - (r' + 1) - 1))) *
      (∫⁻ z, ∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1) (trZ Q (m + 1) r' Φ z) a₁ a₂ p‖₊ : ℝ≥0∞)
        ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1) ∂dz Q (r' + 1)) := by
  have h := (hpt G m r' hmr Q hK hKy ω Φ hΦ a₁ a₂ h₁ h₂).1
  rw [Units.val_neg, t2_val]
  exact h

theorem pt_eq (hpt : SplitPointwiseUnfolding (F := F) (k := k)) (Q : QS G) (m r' : ℕ) (hmr : 2 * (r' + 1) < m + 1)
    (hK : IsCompactMeasureNormalized Q.D) (hKy : IsCompactMeasureNormalized Q.Dy) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) (a₁ a₂ : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) (h₁ : a₁.det ≠ 0) (h₂ : a₂.det ≠ 0)
    (hf : (∫⁻ z, ∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1) (trZ Q (m + 1) r' Φ z) a₁ a₂ p‖₊ : ℝ≥0∞)
        ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1) ∂dz Q (r' + 1)) < ⊤) :
    ∫ b, ∫ y, Q.SplitUnfoldingIntegrand (m + 1) (r' + 1) Φ (((-t2 Q : Q.x.Kˣ) : Q.x.K) • a₁) (((t2 Q : Q.x.Kˣ) : Q.x.K) • a₂) b y
        ∂Q.SplitSliceProductMeasure (m + 1) (r' + 1) ∂((β Q (r' + 1)).prod (β Q (r' + 1))) =
      ((ee a₁ a₂ : ℝ) : ℂ) ^ (-((m + 1 : ℂ) - (r' + 1) - 1)) *
      ∫ z, TranslatedOrbitalIntegral Q (m + 1) r' Φ z a₁ a₂ * ψz Q r' z ∂dz Q (r' + 1) := by
  have h := (hpt G m r' hmr Q hK hKy ω Φ hΦ a₁ a₂ h₁ h₂).2 hf
  rw [Units.val_neg, t2_val]
  exact h


theorem ee_smul_smul_eq_norm_pow_mul {K : Type} [NormedField K] {r : ℕ} (a₁ a₂ : Matrix (Fin r) (Fin r) K) (l₁ l₂ : K) :
    ee (l₁ • a₁) (l₂ • a₂) = ‖l₁‖ ^ r * ‖l₂‖ ^ r * ee a₁ a₂ := by
  unfold ee
  rw [det_smul, det_smul, norm_mul, norm_mul, norm_pow, norm_pow, Fintype.card_fin]
  ring

theorem real_id {a E ρ σ : ℝ} (ha : 0 < a) (hE : 0 < E) :
    (a * E) ^ ρ * (a * E) ^ σ * E ^ (-(2 * ρ)) = a ^ (ρ + σ) * E ^ (σ - ρ) := by
  rw [Real.mul_rpow ha.le hE.le, Real.mul_rpow ha.le hE.le, Real.rpow_add ha]
  have : E ^ (σ - ρ) = E ^ ρ * E ^ σ * E ^ (-(2 * ρ)) := by
    rw [← Real.rpow_add hE, ← Real.rpow_add hE]; ring_nf
  rw [this]; ring

theorem ofReal_id {a E ρ σ : ℝ} (ha : 0 < a) (hE : 0 < E) :
    ENNReal.ofReal ((a * E) ^ ρ) * ENNReal.ofReal ((a * E) ^ σ) * ENNReal.ofReal (E ^ (-(2 * ρ))) =
      ENNReal.ofReal (a ^ (ρ + σ)) * ENNReal.ofReal (E ^ (σ - ρ)) := by
  have h1 : 0 ≤ (a * E) ^ ρ := Real.rpow_nonneg (mul_pos ha hE).le _
  have h2 : 0 ≤ (a * E) ^ σ := Real.rpow_nonneg (mul_pos ha hE).le _
  have h3 : 0 ≤ a ^ (ρ + σ) := Real.rpow_nonneg ha.le _
  rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2), ← ENNReal.ofReal_mul h3, real_id ha hE]

theorem enorm_cpow_pos {X : ℝ} (hX : 0 < X) (w : ℂ) : ‖((X : ℂ) ^ w)‖ₑ = ENNReal.ofReal (X ^ w.re) := by
  rw [← ofReal_norm, Complex.norm_cpow_eq_rpow_re_of_pos hX]


theorem ρc_re (m r' : ℕ) : (ρc (m + 1) (r' + 1)).re = ((m + 1 : ℝ) - (r' + 1) - 1) / 2 := by
  simp [ρc]

theorem step3 (hpt : SplitPointwiseUnfolding (F := F) (k := k)) (Q : QS G) (m r' : ℕ) (hmr : 2 * (r' + 1) < m + 1)
    (hK : IsCompactMeasureNormalized Q.D) (hKy : IsCompactMeasureNormalized Q.Dy) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)} {ω₁ ω₂ : Q.x.Kˣ →* ℂˣ} (hc₁ : σ₁.IsCentralCharacter ω₁) (hc₂ : σ₂.IsCentralCharacter ω₂)
    {W₁ W₂ : Q.x.G (r' + 1) → ℂ} (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ⁻¹) (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ) (s : ℂ)
    {T₁ T₂ : IwasawaIndex Q.x (r' + 1) ≃ᵐ IwasawaIndex Q.x (r' + 1)}
    (hA₁ : ∀ i, IwasawaMatrix Q.D (T₁ i) = ((-t2 Q : Q.x.Kˣ) : Q.x.K) • IwasawaMatrix Q.D i ∧ dl (T₁ i) = dl i)
    (hA₂ : ∀ i, IwasawaMatrix Q.D (T₂ i) = ((t2 Q : Q.x.Kˣ) : Q.x.K) • IwasawaMatrix Q.D i ∧ dl (T₂ i) = dl i)
    (i : IwasawaIndex Q.x (r' + 1) × IwasawaIndex Q.x (r' + 1)) :
    ‖Kf Q (m + 1) (r' + 1) W₁ W₂ s (T₁ i.1, T₂ i.2)‖ₑ *
      (∫⁻ b, ∫⁻ y, (‖Q.SplitUnfoldingIntegrand (m + 1) (r' + 1) Φ (IwasawaMatrix Q.D (T₁ i.1)) (IwasawaMatrix Q.D (T₂ i.2)) b y‖₊ : ℝ≥0∞)
        ∂Q.SplitSliceProductMeasure (m + 1) (r' + 1) ∂((β Q (r' + 1)).prod (β Q (r' + 1)))) =
    (‖(ω₁ (-t2 Q) : ℂ)‖ₑ * ‖(ω₂ (t2 Q) : ℂ)‖ₑ * ENNReal.ofReal ((‖((t2 Q : Q.x.Kˣ) : Q.x.K)‖ ^ (r' + 1) *
        ‖((t2 Q : Q.x.Kˣ) : Q.x.K)‖ ^ (r' + 1)) ^ (((m + 1 : ℝ) - (r' + 1) - 1) / 2 + s.re))) *
      (‖dl i.1‖ₑ * ‖dl i.2‖ₑ * ‖ev W₁ (IwasawaMatrix Q.D i.1)‖ₑ * ‖ev W₂ (IwasawaMatrix Q.D i.2)‖ₑ *
        ENNReal.ofReal (ee (IwasawaMatrix Q.D i.1) (IwasawaMatrix Q.D i.2) ^ (s.re - ((m + 1 : ℝ) - (r' + 1) - 1) / 2)) *
        (∫⁻ z, ∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1) (trZ Q (m + 1) r' Φ z) (IwasawaMatrix Q.D i.1) (IwasawaMatrix Q.D i.2) p‖₊ : ℝ≥0∞)
          ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1) ∂dz Q (r' + 1))) := by
  obtain ⟨i₁, i₂⟩ := i
  set ρr : ℝ := ((m + 1 : ℝ) - (r' + 1) - 1) / 2 with hρr
  set L : ℝ := ‖((t2 Q : Q.x.Kˣ) : Q.x.K)‖ with hL
  set E : ℝ := ee (IwasawaMatrix Q.D i₁) (IwasawaMatrix Q.D i₂) with hE
  set J := ∫⁻ z, ∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1) (trZ Q (m + 1) r' Φ z) (IwasawaMatrix Q.D i₁) (IwasawaMatrix Q.D i₂) p‖₊ : ℝ≥0∞)
          ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1) ∂dz Q (r' + 1) with hJ
  have hL0 : 0 < L := norm_pos_iff.2 (Units.ne_zero _)
  have hE0 : 0 < E := mul_pos (norm_pos_iff.2 (det_Am_ne _ _)) (norm_pos_iff.2 (det_Am_ne _ _))
  have ha : 0 < L ^ (r' + 1) * L ^ (r' + 1) := by positivity
  dsimp only
  rw [(hA₁ i₁).1, (hA₂ i₂).1, pt_abs hpt Q m r' hmr hK hKy hΦ _ _ (det_Am_ne _ _) (det_Am_ne _ _)]
  unfold Kf
  rw [(hA₁ i₁).1, (hA₂ i₂).1, (hA₁ i₁).2, (hA₂ i₂).2, ee_smul_smul_eq_norm_pow_mul, ev_smul hc₁ hW₁ _ _ (det_Am_ne _ _),
    ev_smul hc₂ hW₂ _ _ (det_Am_ne _ _), Units.val_neg, norm_neg, ← hL, ← hE, ← hJ]
  have hX : 0 < L ^ (r' + 1) * L ^ (r' + 1) * E := mul_pos ha hE0
  simp only [enorm_mul]
  rw [enorm_cpow_pos hX, enorm_cpow_pos hX, ρc_re, ← hρr,
    show -((m + 1 : ℝ) - (r' + 1) - 1) = -(2 * ρr) by rw [hρr]; ring]
  have key := ofReal_id (a := L ^ (r' + 1) * L ^ (r' + 1)) (E := E) (ρ := ρr) (σ := s.re) ha hE0
  calc _ = (ENNReal.ofReal ((L ^ (r' + 1) * L ^ (r' + 1) * E) ^ ρr) *
        ENNReal.ofReal ((L ^ (r' + 1) * L ^ (r' + 1) * E) ^ s.re) * ENNReal.ofReal (E ^ (-(2 * ρr)))) *
        (‖(ω₁ (-t2 Q) : ℂ)‖ₑ * ‖(ω₂ (t2 Q) : ℂ)‖ₑ * (‖dl i₁‖ₑ * ‖dl i₂‖ₑ * ‖ev W₁ (IwasawaMatrix Q.D i₁)‖ₑ *
          ‖ev W₂ (IwasawaMatrix Q.D i₂)‖ₑ * J)) := by ring
    _ = _ := by rw [key]; ring


theorem gL_int (hpt : SplitPointwiseUnfolding (F := F) (k := k)) (Q : QS G) (m r' : ℕ) (hmr : 2 * (r' + 1) < m + 1)
    (hK : IsCompactMeasureNormalized Q.D) (hKy : IsCompactMeasureNormalized Q.Dy) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)} {ω₁ ω₂ : Q.x.Kˣ →* ℂˣ} (hc₁ : σ₁.IsCentralCharacter ω₁) (hc₂ : σ₂.IsCentralCharacter ω₂)
    {W₁ W₂ : Q.x.G (r' + 1) → ℂ} (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ⁻¹) (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ) (s : ℂ)
    (hB : UnfoldingAbsoluteIntegral Q m r' Φ W₁ W₂ s < ⊤) :
    Integrable (gL Q (m + 1) (r' + 1) Φ W₁ W₂ s)
      (((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1))).prod ((β Q (r' + 1)).prod (β Q (r' + 1)))) := by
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
  refine ⟨(gL_meas Q (m + 1) (r' + 1) hr Φ hΦ.1 hW₁c hW₂c s).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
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
  set Cst : ℝ≥0∞ := ‖(ω₁ (-t2 Q) : ℂ)‖ₑ * ‖(ω₂ (t2 Q) : ℂ)‖ₑ * ENNReal.ofReal ((‖((t2 Q : Q.x.Kˣ) : Q.x.K)‖ ^ (r' + 1) *
        ‖((t2 Q : Q.x.Kˣ) : Q.x.K)‖ ^ (r' + 1)) ^ (((m + 1 : ℝ) - (r' + 1) - 1) / 2 + s.re)) with hCd
  have hCst : Cst ≠ ⊤ := by
    rw [hCd]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top) ENNReal.ofReal_ne_top
  set Ψ : IwasawaIndex Q.x (r' + 1) × IwasawaIndex Q.x (r' + 1) → ℝ≥0∞ := fun i => ‖Kf Q (m + 1) (r' + 1) W₁ W₂ s i‖ₑ *
    ∫⁻ b, ∫⁻ y, (‖Q.SplitUnfoldingIntegrand (m + 1) (r' + 1) Φ (IwasawaMatrix Q.D i.1) (IwasawaMatrix Q.D i.2) b y‖₊ : ℝ≥0∞)
      ∂Q.SplitSliceProductMeasure (m + 1) (r' + 1) ∂((β Q (r' + 1)).prod (β Q (r' + 1))) with hΨ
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
  calc ∫⁻ w, ‖gL Q (m + 1) (r' + 1) Φ W₁ W₂ s w‖ₑ ∂(((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1))).prod
        ((β Q (r' + 1)).prod (β Q (r' + 1))))
      ≤ ∫⁻ i, Ψ i ∂((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1))) := by
        refine (lintegral_prod_le _).trans (lintegral_mono fun i => ?_)
        simp only [gL, enorm_mul]
        rw [lintegral_const_mul' _ _ enorm_ne_top]
        rw [hΨ]
        exact mul_le_mul' le_rfl (lintegral_mono fun b => enorm_integral_le_lintegral_enorm _)
    _ = ∫⁻ i, Ψ (T₁.prodCongr T₂ i) ∂((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1))) :=
        (hTT.lintegral_comp_emb (T₁.prodCongr T₂).measurableEmbedding Ψ).symm
    _ = ∫⁻ i, Cst * ∫⁻ z, IteratedBoundIntegrand Q.D (om Q (m + 1) (r' + 1)) B W₁ W₂ c z i.1.1 i.1.2 i.2.1 i.2.2 ∂zm Q r'
          ∂((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1))) := lintegral_congr fun i => by
        rw [hEE]
        exact step3 hpt Q m r' hmr hK hKy hΦ hc₁ hc₂ hW₁ hW₂ s hA₁ hA₂ i
    _ = Cst * ∫⁻ i, ∫⁻ z, IteratedBoundIntegrand Q.D (om Q (m + 1) (r' + 1)) B W₁ W₂ c z i.1.1 i.1.2 i.2.1 i.2.2 ∂zm Q r'
          ∂((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1))) := lintegral_const_mul' _ _ hCst
    _ ≤ Cst * ∑' μ₁, ∫⁻ k₁, ∑' μ₂, ∫⁻ k₂, ∫⁻ z, IteratedBoundIntegrand Q.D (om Q (m + 1) (r' + 1)) B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂zm Q r'
          ∂Q.D.dk (r' + 1) ∂Q.D.dk (r' + 1) := by
        gcongr
        refine (lintegral_prod_le _).trans ?_
        refine (lintegral_mono fun i₁ => lint_νI Q.D _).trans ?_
        exact lint_νI Q.D _
    _ = Cst * ∫⁻ z, ∑' μ₁, ∑' μ₂, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand Q.D (om Q (m + 1) (r' + 1)) B W₁ W₂ c z μ₁ k₁ μ₂ k₂
          ∂Q.D.dk (r' + 1) ∂Q.D.dk (r' + 1) ∂(zm Q r') := by
        congr 1
        have hs1 : ∀ μ₁ : Fin (r' + 1) → ℤ, ∫⁻ k₁, ∑' μ₂, ∫⁻ k₂, ∫⁻ z, IteratedBoundIntegrand Q.D (om Q (m + 1) (r' + 1)) B W₁ W₂ c z μ₁ k₁ μ₂ k₂
            ∂zm Q r' ∂Q.D.dk (r' + 1) ∂Q.D.dk (r' + 1) = ∑' μ₂, ∫⁻ z, ∫⁻ k₁, ∫⁻ k₂,
              IteratedBoundIntegrand Q.D (om Q (m + 1) (r' + 1)) B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂Q.D.dk (r' + 1) ∂Q.D.dk (r' + 1) ∂zm Q r' := by
          intro μ₁
          rw [lintegral_tsum fun μ₂ => ((measurable_lintegral_iteratedBoundIntegrand Q.D (zm Q r') (om Q (m + 1) (r' + 1)) B W₁ W₂ c hBc hW₁c hW₂c μ₁ μ₂).lintegral_prod_right').aemeasurable]
          exact tsum_congr fun μ₂ => (lintegral_iteratedBoundIntegrand_swap Q.D (zm Q r') (om Q (m + 1) (r' + 1)) B W₁ W₂ c hBc hW₁c hW₂c μ₁ μ₂).symm
        have mZ : ∀ μ₁ μ₂ : Fin (r' + 1) → ℤ, Measurable fun z => ∫⁻ k₁, ∫⁻ k₂,
            IteratedBoundIntegrand Q.D (om Q (m + 1) (r' + 1)) B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂Q.D.dk (r' + 1) ∂Q.D.dk (r' + 1) :=
          fun μ₁ μ₂ => ((measurable_iteratedBoundIntegrand_comp Q.D (om Q (m + 1) (r' + 1)) B W₁ W₂ c hBc hW₁c hW₂c μ₁ μ₂
            (T := (VectorPair₂ Q (r' + 1) × RamanujanSelberg.KO Q.x.v (r' + 1)) × RamanujanSelberg.KO Q.x.v (r' + 1))
            (zf := fun q => q.1.1) (f₁ := fun q => q.1.2) (f₂ := Prod.snd)
            measurable_fst.fst measurable_fst.snd measurable_snd).lintegral_prod_right').lintegral_prod_right'
        simp only [hs1]
        rw [lintegral_tsum fun μ₁ => (Measurable.ennreal_tsum fun μ₂ => mZ μ₁ μ₂).aemeasurable]
        exact tsum_congr fun μ₁ => (lintegral_tsum fun μ₂ => (mZ μ₁ μ₂).aemeasurable).symm
    _ < ⊤ := ENNReal.mul_lt_top hCst.lt_top hN

end ArtinGaloisProofs.SplitUnfoldingIwasawa
