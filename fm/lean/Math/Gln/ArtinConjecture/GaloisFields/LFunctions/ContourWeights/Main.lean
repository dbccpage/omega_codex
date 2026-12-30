import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LFunctions.ContourWeights.SizeConditions
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace ArtinGaloisProofs.ContourWeightMass
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {M : Set B.Form}

def tag : Kind B → Bool × B.Form
  | .inl π => (false, π)
  | .inr (π, _, _) => (true, π)

lemma kinds_card {Q : ℝ} (g : Gd W c i Q) (fin : {π | W.Pool c i π}.Finite) :
    {κ | IsAdmissibleKind W c i M κ}.Finite ∧ {κ | IsAdmissibleKind W c i M κ}.ncard ≤ 2 * {π | W.Pool c i π}.ncard := by
  have maps : ∀ κ ∈ {κ | IsAdmissibleKind W c i M κ}, tag κ ∈ (Set.univ : Set Bool) ×ˢ {π | W.Pool c i π} := by
    rintro (π | ⟨p, p', w⟩) h
    · exact ⟨trivial, h⟩
    · exact ⟨trivial, h.1.2.1⟩
  have inj : Set.InjOn (tag (B := B)) {κ | IsAdmissibleKind W c i M κ} := by
    rintro (π | ⟨p, p', w⟩) h (π₁ | ⟨q, q', v⟩) h' e <;> simp only [tag, Prod.mk.injEq] at e
    · rw [e.2]
    · simp at e
    · simp at e
    · obtain ⟨-, rfl⟩ := e
      obtain ⟨rfl, rfl⟩ := g.uniq _ _ _ _ _ h.1.2.1 h.1.2.2.1 h'.1.2.2.1 (g.coupleIsZeroInRegion _ _ _ h.1) (g.coupleIsZeroInRegion _ _ _ h'.1)
      rfl
  have pf := (Set.finite_univ (α := Bool)).prod fin
  refine ⟨Set.Finite.of_injOn maps inj pf, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn tag maps inj pf).trans (le_of_eq ?_)
  rw [Set.ncard_prod, Set.ncard_univ]
  simp

theorem contour_weight_polynomial_bounds (hs : Symm) (hnu : ArtinGalois.MeanValueSeriesProperties.ComplexMeasureProperties) (ax : W.Ax c) :
    W.EventuallyWithUniformConstant fun i K => ∀ M, Choice W c i M →
      (∀ κ, IsAdmissibleKind W c i M κ → W.T i ^ (-(4 * c.C₁ * c.C + c.C₁ * c.C + c.C₁ + 1)) ≤ K * rho W κ) ∧
      ArtinGalois.A6.im W c i M (fun _ => 1) ≤ ENNReal.ofReal (K * W.T i ^ (4 * c.C₁ * c.C + c.C₁ * c.C + c.C₁ + 1)) := by
  obtain ⟨Kg, Tg, -, hg⟩ := exists_sizeConditions_and_bound_rpow hs hnu ax 1 one_pos
  obtain ⟨K0, K00, hb⟩ := ax.a4.brumleyBound₂
  obtain ⟨T5, h4⟩ := ax.a4.pairing_lower_bound (c.C₁ + 1) 1 one_pos
  obtain ⟨Kc, hc⟩ := ax.a4.count
  set a := 4 * c.C₁ * c.C + 1 with ha
  set C' := 4 * c.C₁ * c.C + c.C₁ * c.C + c.C₁ + 1 with hC'
  refine ⟨K0⁻¹ + 12 * max Kc 0 * K0⁻¹, max Tg T5, by positivity, fun i hi M hM => ?_⟩
  obtain ⟨s, g⟩ := hg i ((le_max_left _ _).trans hi)
  have C1 := ax.A1.2.1
  have C2 := ax.A1.2.2.1
  have T0 := s.T0
  have key : ∀ κ, IsAdmissibleKind W c i M κ → K0 * W.T i ^ (-a) ≤ rho W κ := by
    have low : W.T i ^ (-a) ≤ W.T i ^ (-(4 * c.C₁ * c.C)) :=
      Real.rpow_le_rpow_of_exponent_le s.T1 (by linarith)
    rintro (π | ⟨p, p', w⟩) hκ
    · have := s.brumley_lower_bound_on_line ax K00 hb hκ hκ (t := 0) (by simp; linarith [g.H1])
      simp only [Complex.ofReal_zero, zero_mul] at this
      exact (mul_le_mul_of_nonneg_left low K00.le).trans this
    · obtain ⟨hp, hp', -, -, -, hz, -, hn, -⟩ := couple_facts g hM hκ
      have him : |w.im| ≤ 7 * W.H c i := hκ.1.2.2.2.2.2
      have h1 := s.brumley_lower_bound_on_line ax K00 hb hp hp' (t := w.im) (by linarith [g.H1])
      have h2 := (h4 (W.T i) ((le_max_right _ _).trans hi) p p'
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨⟨hp.1, by linarith [hp.2, g.big, g.H1]⟩, hp'.1, by linarith [hp'.2, g.big, g.H1]⟩)
        ((w.im : ℂ) * I) (by simp; exact pow_nonneg s.L0.le 3) (by simp; linarith [g.big]) _
        (Or.inl ⟨w, hz.1, hz.2.1, hz.2.2, rfl⟩)).2
      have e : ‖(w.im : ℂ) * I - w‖ ≤ -w.re := by
        rw [show (w.im : ℂ) * I - w = ((-w.re : ℝ) : ℂ) by apply Complex.ext <;> simp]
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h3 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans e) (Real.rpow_nonneg s.T0.le _)))
      show K0 * W.T i ^ (-a) ≤ -w.re
      rw [show -a = -(4 * c.C₁ * c.C) + (-1) by rw [ha]; ring, Real.rpow_add s.T0, Real.rpow_neg_one]
      rw [Real.rpow_one] at h3
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ s.T0]
      linarith
  constructor
  · intro κ hκ
    have hk := key κ hκ
    have hr : 0 ≤ rho W κ := le_trans (by positivity) hk
    refine (Real.rpow_le_rpow_of_exponent_le s.T1 (show -C' ≤ -a by rw [hC', ha]; nlinarith)).trans ?_
    calc W.T i ^ (-a) = K0⁻¹ * (K0 * W.T i ^ (-a)) := by field_simp
      _ ≤ K0⁻¹ * rho W κ := mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hr
  · obtain ⟨fin, card⟩ := kinds_card (M := M) g (hnu B c W ax i).1
    letI : Fintype {κ // IsAdmissibleKind W c i M κ} := fin.fintype
    have hN : (Fintype.card {κ // IsAdmissibleKind W c i M κ} : ℝ) ≤ 2 * (max Kc 0 * W.H c i ^ c.C) := by
      have e : Fintype.card {κ // IsAdmissibleKind W c i M κ} = {κ | IsAdmissibleKind W c i M κ}.ncard := by
        rw [← Nat.card_eq_fintype_card]; rfl
      rw [e]
      refine (Nat.cast_le.2 card).trans ?_
      push_cast
      refine mul_le_mul_of_nonneg_left ((hc (W.H c i) g.H1).2.trans ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith [g.H1]) _)
    have H0 : 0 ≤ W.H c i := by linarith [g.H1]
    have each : ∀ κ : {κ // IsAdmissibleKind W c i M κ},
        ∫⁻ _ in rng W c i κ.1, ENNReal.ofReal (1 / rho W κ.1) ≤
          ENNReal.ofReal (K0⁻¹ * W.T i ^ a * (6 * W.H c i)) := by
      intro κ
      rw [setLIntegral_const, ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
      · rw [show K0⁻¹ * W.T i ^ a = 1 / (K0 * W.T i ^ (-a)) by rw [Real.rpow_neg s.T0.le]; field_simp]
        exact one_div_le_one_div_of_le (by positivity) (key _ κ.2)
      · have sub : rng W c i κ.1 ⊆ Set.Icc (-3 * W.H c i) (3 * W.H c i) := by
          obtain ⟨(π | ⟨p, p', w⟩), h⟩ := κ
          · exact subset_rfl
          · exact fun t ht => ⟨by linarith [(abs_le.1 ht.1).1], (abs_le.1 ht.1).2⟩
        refine (measure_mono sub).trans (le_of_eq ?_)
        rw [Real.volume_Icc]; ring_nf
    rw [ArtinGalois.A6.im, tsum_fintype]
    refine (Finset.sum_le_sum fun κ _ => each κ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hN (by positivity)).trans ?_)
    have e : W.H c i ^ c.C * (W.T i ^ a * W.H c i) = W.T i ^ C' := by
      rw [TowerWithFamilies.H, ← Real.rpow_mul s.T0.le, ← Real.rpow_add s.T0, ← Real.rpow_add s.T0, ha, hC']
      ring_nf
    calc _ = 12 * max Kc 0 * K0⁻¹ * (W.H c i ^ c.C * (W.T i ^ a * W.H c i)) := by ring
      _ ≤ _ := by
        rw [e]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem fine_bounds (hs : Symm) (hnu : ArtinGalois.MeanValueSeriesProperties.ComplexMeasureProperties) (ax : W.Ax c) :
    W.EventuallyUpToEpsilonPower fun i K => ∀ M, Choice W c i M → ∀ ξ, OnC W c i M ξ → ‖wt W c i ξ‖ ≤ K / rho W ξ.1 ∧
      ∀ ξ₁, OnC W c i M ξ₁ → ‖ContinuedListDirichletProduct W (hmL ξ) (hmL ξ₁) 0‖ ≤ K ∧ ‖ContinuedListDirichletProduct W (kindPointMembers ξ) (kindPointMembers ξ₁) 0‖ ≤ K ∧
        ‖(ContinuedListDirichletProduct W (kindPointMembers ξ) (hmL ξ₁) 0)⁻¹‖ ≤ K := by
  intro ε hε
  obtain ⟨K, T₀, K0, h⟩ := exists_sizeConditions_and_bound_rpow hs hnu ax (ε / 8) (by positivity)
  refine ⟨K ^ 8, T₀, by positivity, fun i hi M hM ξ hξ => ?_⟩
  obtain ⟨s, g⟩ := h i hi
  have e : (K * W.T i ^ (ε / 8)) ^ 8 = K ^ 8 * W.T i ^ ε := by
    rw [mul_pow, ← Real.rpow_natCast (W.T i ^ (ε / 8)), ← Real.rpow_mul s.T0.le]
    norm_num
  simp only [← e]
  have h48 := g.pw (show 4 ≤ 8 by norm_num)
  exact ⟨wt_le g hM hξ, fun ξ₁ h₁ => ⟨(num_le g hM hξ h₁).1.trans h48, (num_le g hM hξ h₁).2.trans h48,
    (den_le g hM hξ h₁).trans h48⟩⟩

end ArtinGaloisProofs.ContourWeightMass

namespace ArtinGalois.MeanValueTheory
open ArtinGaloisProofs.ContourWeightMass

theorem contourWeights_holds : ContourWeightEstimateReduction := by
  intro tools _ c
  obtain ⟨⟨-, -, -, -, -, hnu, -⟩, -, -, -, hs, -, -⟩ := tools
  exact ⟨4 * c.C₁ * c.C + c.C₁ * c.C + c.C₁ + 1, fun B W ax => ⟨contour_weight_polynomial_bounds hs hnu ax, fine_bounds hs hnu ax⟩⟩

end ArtinGalois.MeanValueTheory
