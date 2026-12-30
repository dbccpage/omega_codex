import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfolding.RightSide
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitLastOrbit.UnipotentUnfolding
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnfoldingIwasawa
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS
attribute [local instance 2000] LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO
set_option synthInstance.maxHeartbeats 200000

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

def gA {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r : ℕ} (i : IwasawaIndex x r) : x.G r :=
  GeneralLinearGroup.mkOfDetNeZero (IwasawaMatrix D i) (det_Am_ne D i)

theorem sFinite_unitriangularMeasure (Q : QS G) (r : ℕ) : SFinite (β Q r) := by
  have := Q.D.haar
  unfold β
  infer_instance

theorem unipotentQuotientIntegral_integral_eq_integral_prod (Q : QS G) (r : ℕ) (hK : IsCompactMeasureNormalized Q.D) (Ψ : Q.x.G r → BB Q r → ℂ)
    (h : Integrable (fun w : IwasawaIndex Q.x r × BB Q r => dl w.1 * Ψ (gA Q.D w.1) w.2) ((νI Q.D r).prod (β Q r))) :
    iwasawaIntegral₂ Q.D (fun a => ∫ b, Ψ a b ∂β Q r) = ∫ w, dl w.1 * Ψ (gA Q.D w.1) w.2 ∂((νI Q.D r).prod (β Q r)) := by
  have := isFiniteMeasure_maximalCompactMeasure Q hK r
  have := sFinite_unitriangularMeasure Q r
  have : SFinite (νI Q.D r) := sFiniteIwasawaMeasure Q.D r
  have : SFinite ((νI Q.D r).prod (β Q r)) := inferInstance
  rw [integral_prod _ h]
  have e : ∀ i, ∫ b, dl i * Ψ (gA Q.D i) b ∂β Q r = dl i * ev (fun a => ∫ b, Ψ a b ∂β Q r) (IwasawaMatrix Q.D i) := fun i => by
    rw [integral_const_mul, ev_Am]
    rfl
  rw [unipotentQuotientIntegral_eq_integral_iwasawa Q.D _ (h.integral_prod_left.congr (Filter.Eventually.of_forall fun i => e i))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun i => (e i).symm)

theorem slice_eq (Q : QS G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (t : ℤ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ)
    (hK : IsCompactMeasureNormalized Q.D) (hI : Integrable (SplitUnfoldingIntegrand₂ Q n r Φ W₁ W₂ s (· = (Q.x.q : ℝ) ^ t)) (μΩ Q r)) :
    Q.slice n r Φ t W₁ W₂ s = ∫ w, SplitUnfoldingIntegrand₂ Q n r Φ W₁ W₂ s (· = (Q.x.q : ℝ) ^ t) w ∂μΩ Q r := by
  have := isFiniteMeasure_maximalCompactMeasure Q hK r
  have := sFinite_unitriangularMeasure Q r
  have : SFinite (νI Q.D r) := sFiniteIwasawaMeasure Q.D r
  have : SFinite ((νI Q.D r).prod (β Q r)) := inferInstance
  set E : Q.x.G r → BB Q r → Q.x.G r → BB Q r → ℂ := fun a₁ b₁ a₂ b₂ =>
    ev (fun c₁ : Q.x.G r => ev (fun c₂ : Q.x.G r =>
      if ‖c₁.val.det‖ * ‖c₂.val.det‖ = (Q.x.q : ℝ) ^ t then
        Q.SplitSliceIntegral n r Φ c₁ c₂ * W₁ c₁ * W₂ c₂ * ((‖c₁.val.det‖ * ‖c₂.val.det‖ : ℝ) : ℂ) ^ s else 0)
      (Q.uT b₂ * a₂.val)) (Q.uT b₁ * a₁.val) with hE
  have hI' : Integrable (fun w : Ω Q r => dl w.1.1 * (dl w.2.1 * E (gA Q.D w.1.1) w.1.2 (gA Q.D w.2.1) w.2.2))
      (((νI Q.D r).prod (β Q r)).prod ((νI Q.D r).prod (β Q r))) := hI
  have hin : ∀ᵐ w₁ ∂((νI Q.D r).prod (β Q r)), iwasawaIntegral₂ Q.D (fun a₂ => ∫ b₂, E (gA Q.D w₁.1) w₁.2 a₂ b₂ ∂β Q r) =
      ∫ w₂, dl w₂.1 * E (gA Q.D w₁.1) w₁.2 (gA Q.D w₂.1) w₂.2 ∂((νI Q.D r).prod (β Q r)) := by
    filter_upwards [hI'.prod_right_ae] with w₁ h
    exact unipotentQuotientIntegral_integral_eq_integral_prod Q r hK _ ((integrable_const_mul_iff (isUnit_iff_ne_zero.2 (iwasawaModulus_ne_zero w₁.1)) _).1 h)
  have hout : Integrable (fun w₁ : IwasawaIndex Q.x r × BB Q r => dl w₁.1 *
      iwasawaIntegral₂ Q.D (fun a₂ => ∫ b₂, E (gA Q.D w₁.1) w₁.2 a₂ b₂ ∂β Q r)) ((νI Q.D r).prod (β Q r)) := by
    refine hI'.integral_prod_left.congr ?_
    filter_upwards [hin] with w₁ h
    rw [h, ← integral_const_mul]
  refine (unipotentQuotientIntegral_integral_eq_integral_prod Q r hK (fun a₁ b₁ => iwasawaIntegral₂ Q.D fun a₂ => ∫ b₂, E a₁ b₁ a₂ b₂ ∂β Q r) hout).trans ?_
  refine Eq.trans ?_ (integral_prod _ hI').symm
  refine integral_congr_ae ?_
  filter_upwards [hin] with w₁ h
  rw [h, ← integral_const_mul]


theorem norm_ϖ {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) : ‖(D.ϖ : x.K)‖ = (x.q : ℝ)⁻¹ := by
  have h := SymplecticTransfer.norm_of_val (F := x.F) (v := x.v) (x := (D.ϖ : x.K)) (k := -1) D.unif
  rw [h, _root_.zpow_neg_one]
  rfl

theorem norm_det_maximalCompact {x : LocalCorrespondence.LF} {r : ℕ} (k : RamanujanSelberg.KO x.v r) : ‖k.1.val.det‖ = 1 := by
  obtain ⟨g, hg⟩ := k.2
  have e : k.1.val.det = ((g.val.det : x.v.adicCompletionIntegers x.F) : x.K) := by
    rw [← hg]
    exact ((x.v.adicCompletionIntegers x.F).subtype.map_det g.val).symm
  have hu : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  obtain ⟨u, hu'⟩ := hu
  have h1 : Valued.v ((u : x.v.adicCompletionIntegers x.F) : x.K) ≤ 1 :=
    (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (u : x.v.adicCompletionIntegers x.F).2
  have h2 : Valued.v (((u⁻¹ : (x.v.adicCompletionIntegers x.F)ˣ) : x.v.adicCompletionIntegers x.F) : x.K) ≤ 1 :=
    (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (u⁻¹ : (x.v.adicCompletionIntegers x.F)ˣ).1.2
  have hm : ((u : x.v.adicCompletionIntegers x.F) : x.K) * (((u⁻¹ : (x.v.adicCompletionIntegers x.F)ˣ) :
      x.v.adicCompletionIntegers x.F) : x.K) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
  have hv : Valued.v ((u : x.v.adicCompletionIntegers x.F) : x.K) = WithZero.exp (0 : ℤ) := by
    have h3 := congrArg Valued.v hm
    rw [map_mul, map_one] at h3
    rw [WithZero.exp_zero]
    refine le_antisymm h1 ?_
    by_contra hc
    push Not at hc
    have : Valued.v ((u : x.v.adicCompletionIntegers x.F) : x.K) *
        Valued.v (((u⁻¹ : (x.v.adicCompletionIntegers x.F)ˣ) : x.v.adicCompletionIntegers x.F) : x.K) < 1 :=
      mul_lt_one_of_lt_of_le hc h2
    rw [h3] at this
    exact lt_irrefl _ this
  rw [e, ← hu', SymplecticTransfer.norm_of_val (F := x.F) (v := x.v) hv, _root_.zpow_zero]

theorem norm_det_Am {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r : ℕ} (i : IwasawaIndex x r) :
    ‖(IwasawaMatrix D i).det‖ = (x.q : ℝ) ^ (-∑ j, i.1 j) := by
  unfold IwasawaMatrix
  rw [det_mul, det_diagonal, norm_mul, norm_det_maximalCompact, mul_one, norm_prod]
  simp only [Units.val_zpow_eq_zpow_val, norm_zpow, norm_ϖ, _root_.inv_zpow']
  rw [prod_zpow' _ (by exact_mod_cast (lt_trans one_pos (one_lt_residueCard₂ x)).ne'), Finset.sum_neg_distrib]


theorem det_unitriangular_mul_iwasawaMatrix (Q : QS G) {r : ℕ} (b : BB Q r) (i : IwasawaIndex Q.x r) : (Q.uT b * IwasawaMatrix Q.D i).det = (IwasawaMatrix Q.D i).det := by
  rw [det_mul, ArtinGaloisProofs.SplitUnfoldingJoin.det_unitriangular Q b, one_mul]

theorem Lt_ind (Q : QS G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ)
    (P : ℝ → Prop) (w : Ω Q r) :
    SplitUnfoldingIntegrand₂ Q n r Φ W₁ W₂ s P w = Set.indicator {w : Ω Q r | P (ee (IwasawaMatrix Q.D w.1.1) (IwasawaMatrix Q.D w.2.1))}
      (SplitUnfoldingIntegrand₂ Q n r Φ W₁ W₂ s fun _ => True) w := by
  have h₁ : (Q.uT w.1.2 * IwasawaMatrix Q.D w.1.1).det ≠ 0 := by rw [det_unitriangular_mul_iwasawaMatrix]; exact det_Am_ne _ _
  have h₂ : (Q.uT w.2.2 * IwasawaMatrix Q.D w.2.1).det ≠ 0 := by rw [det_unitriangular_mul_iwasawaMatrix]; exact det_Am_ne _ _
  have e : ‖(Q.uT w.1.2 * IwasawaMatrix Q.D w.1.1).det‖ * ‖(Q.uT w.2.2 * IwasawaMatrix Q.D w.2.1).det‖ = ee (IwasawaMatrix Q.D w.1.1) (IwasawaMatrix Q.D w.2.1) := by
    rw [det_unitriangular_mul_iwasawaMatrix, det_unitriangular_mul_iwasawaMatrix]
    rfl
  by_cases hP : P (ee (IwasawaMatrix Q.D w.1.1) (IwasawaMatrix Q.D w.2.1))
  · rw [Set.indicator_of_mem (show w ∈ {w : Ω Q r | P (ee (IwasawaMatrix Q.D w.1.1) (IwasawaMatrix Q.D w.2.1))} from hP)]
    unfold SplitUnfoldingIntegrand₂ ev
    simp only [dif_pos h₁, dif_pos h₂, GeneralLinearGroup.val_mkOfDetNeZero, e, if_pos hP, if_true]
  · rw [Set.indicator_of_notMem (show w ∉ {w : Ω Q r | P (ee (IwasawaMatrix Q.D w.1.1) (IwasawaMatrix Q.D w.2.1))} from hP)]
    unfold SplitUnfoldingIntegrand₂ ev
    simp only [dif_pos h₁, dif_pos h₂, GeneralLinearGroup.val_mkOfDetNeZero, e, if_neg hP, mul_zero]

theorem slice_sum (Q : QS G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ)
    (hI : Integrable (SplitUnfoldingIntegrand₂ Q n r Φ W₁ W₂ s fun _ => True) (μΩ Q r)) :
    (∀ t : ℤ, Integrable (SplitUnfoldingIntegrand₂ Q n r Φ W₁ W₂ s (· = (Q.x.q : ℝ) ^ t)) (μΩ Q r)) ∧
    HasSum (fun t : ℤ => ∫ w, SplitUnfoldingIntegrand₂ Q n r Φ W₁ W₂ s (· = (Q.x.q : ℝ) ^ t) w ∂μΩ Q r)
      (∫ w, SplitUnfoldingIntegrand₂ Q n r Φ W₁ W₂ s (fun _ => True) w ∂μΩ Q r) := by
  set S : ℤ → Set (Ω Q r) := fun t => {w | ee (IwasawaMatrix Q.D w.1.1) (IwasawaMatrix Q.D w.2.1) = (Q.x.q : ℝ) ^ t} with hSdef
  have hq1 : (1 : ℝ) < Q.x.q := by exact_mod_cast one_lt_residueCard₂ Q.x
  have hq0 : (0 : ℝ) < Q.x.q := lt_trans one_pos hq1
  have hee : ∀ w : Ω Q r, ee (IwasawaMatrix Q.D w.1.1) (IwasawaMatrix Q.D w.2.1) =
      (Q.x.q : ℝ) ^ (-(∑ j, w.1.1.1 j + ∑ j, w.2.1.1 j)) := fun w => by
    unfold ee
    rw [norm_det_Am, norm_det_Am, ← zpow_add₀ hq0.ne', neg_add]
  have hπ : Measurable fun w : Ω Q r => ((w.1.1.1, w.2.1.1) : (Fin r → ℤ) × (Fin r → ℤ)) :=
    ((measurable_fst (α := Fin r → ℤ) (β := RamanujanSelberg.KO Q.x.v r)).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_fst (α := Fin r → ℤ) (β := RamanujanSelberg.KO Q.x.v r)).comp (measurable_fst.comp measurable_snd))
  have hm : ∀ t, MeasurableSet (S t) := fun t => by
    have e : S t = (fun w : Ω Q r => ((w.1.1.1, w.2.1.1) : (Fin r → ℤ) × (Fin r → ℤ))) ⁻¹'
        {p | (Q.x.q : ℝ) ^ (-(∑ j, p.1 j + ∑ j, p.2 j)) = (Q.x.q : ℝ) ^ t} := by
      ext w
      simp only [hSdef, Set.mem_preimage, hee]
      rfl
    rw [e]
    exact hπ (Set.to_countable _).measurableSet
  have hd : Pairwise (Function.onFun Disjoint S) := fun t t' htt' =>
    Set.disjoint_left.2 fun w h1 h2 => htt' (zpow_right_injective₀ hq0 hq1.ne' (h1.symm.trans h2))
  have hU : (⋃ t, S t) = Set.univ := Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 ⟨_, hee w⟩
  have hind : ∀ t : ℤ, SplitUnfoldingIntegrand₂ Q n r Φ W₁ W₂ s (· = (Q.x.q : ℝ) ^ t) = Set.indicator (S t) (SplitUnfoldingIntegrand₂ Q n r Φ W₁ W₂ s fun _ => True) :=
    fun t => funext fun w => Lt_ind Q n r Φ W₁ W₂ s _ w
  refine ⟨fun t => by rw [hind t]; exact hI.indicator (hm t), ?_⟩
  have h := hasSum_integral_iUnion hm hd hI.integrableOn
  rw [hU, Measure.restrict_univ] at h
  have e : (fun t : ℤ => ∫ w, SplitUnfoldingIntegrand₂ Q n r Φ W₁ W₂ s (· = (Q.x.q : ℝ) ^ t) w ∂μΩ Q r) =
      fun t => ∫ w in S t, SplitUnfoldingIntegrand₂ Q n r Φ W₁ W₂ s (fun _ => True) w ∂μΩ Q r :=
    funext fun t => by rw [hind t, integral_indicator (hm t)]
  rw [e]
  exact h

end ArtinGaloisProofs.SplitUnfoldingIwasawa
