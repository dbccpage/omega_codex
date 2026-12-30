import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.ReductionMultiplicative
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem finsum_class_cast_eq_cast_sum {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
    (M : GaussModel b F) (p : ℕ) (D : ∀ i, HDiv κ (M.Fb i)) (w : M.SpecialFibrePlace) :
    ∑ᶠ w' ∈ {w' | M.SameChartValues w w'}, ((D w'.1 w'.2 : ℤ) : ZMod p) =
      ((∑ i, (D i).sum fun W m => if M.SameChartValues w ⟨i, W⟩ then m else 0 : ℤ) : ZMod p) := by
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset (s := Finset.univ.sigma fun i => (D i).support)]
  · rw [Finset.sum_sigma]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  · intro x hx
    simp only [Function.mem_support, Set.indicator_apply] at hx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ, true_and, Finset.mem_coe,
      Finsupp.mem_support_iff]
    intro h0
    apply hx
    split_ifs <;> simp [h0]

theorem scaledResidueOrderFlow_of (hM1 : M1) (hM2 : M2) (hCn : ModelConstantsStatement) : ScaledResidueOrderFlow := by
  intro l _ Ω κ F _ _ _ _ b M p hp
  have : IsAlgClosed κ := b.ok.1.2.1
  have hDP : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  refine ⟨fun f hf => ?_, fun f f' s s' hs hs' => ?_, fun f f' hf hf' => hasDivisibleDivisor_div hf hf'⟩
  · obtain ⟨E, hE⟩ := hf
    have hc : ∀ i, ∃ c : Ω, (M.V i).valuation (algebraMap Ω F c * f) = 1 := fun i =>
      (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.1 i f hE.1
    choose c hc using hc
    have hred : ∀ i, M.red i (algebraMap Ω F (c i) * f) ≠ 0 := fun i => red_ne_zero_of_valuation_eq_one₂ M i _ (hc i)
    have hD : ∀ i, ∃ D : HDiv κ (M.Fb i), IsDivOf κ (M.Fb i) (M.red i (algebraMap Ω F (c i) * f)) D := fun i =>
      (PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1).2.2.1 _ (hred i)
    choose D hD using hD
    have hcls : ∀ w, ∑ᶠ w' ∈ {w' | M.SameChartValues w w'}, ((D w'.1 w'.2 : ℤ) : ZMod p) = 0 := by
      intro w
      rw [finsum_class_cast_eq_cast_sum M p D w, ← hCn l Ω κ F b M f (p • E) c D w hE (fun i => ⟨hred i, hD i⟩)]
      have : ((p • E).sum fun Q m => if M.PlaceReducesTo₂ Q w then m else 0) = (p : ℤ) * (E.sum fun Q m => if M.PlaceReducesTo₂ Q w then m else 0) := by
        rw [Finsupp.sum_smul_index' (fun _ => by simp)]
        simp only [Finsupp.sum, Finset.mul_sum, mul_ite, mul_zero, nsmul_eq_mul]
      rw [this]
      push_cast
      simp
    refine ⟨fun w => D w.1 w.2, fun i => ⟨c i, D i, ⟨hred i, hD i⟩, fun W => rfl⟩, ?_, ?_, ?_⟩
    · intro w hw
      have hset : {w' | M.SameChartValues w w'} = {w} := by
        ext w'
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h => hw.1 w' h, fun h => h ▸ (hM2 l Ω κ F b M).1.refl w⟩
      have := hcls w
      rw [hset, finsum_mem_singleton] at this
      exact this
    · exact hcls
    · intro i
      have hdeg := hDP κ (M.Fb i) (M.rd i).1 (D i) ⟨_, hred i, hD i⟩
      have h1 : ∀ W : HPlace κ (M.Fb i), W.deg = 1 := (PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1).2.2.2.2.2.1
      unfold HDiv.deg Finsupp.sum at hdeg
      simp only [h1, Nat.cast_one, mul_one] at hdeg
      show ∑ᶠ W, ((D i W : ℤ) : ZMod p) = 0
      rw [finsum_eq_sum_of_support_subset (s := (D i).support)]
      · rw [← Int.cast_sum, hdeg, Int.cast_zero]
      · intro W hW
        simp only [Function.mem_support, Finset.mem_coe, Finsupp.mem_support_iff] at hW ⊢
        intro h0; apply hW; simp [h0]
  · intro i
    obtain ⟨c, E, hE, hsE⟩ := hs i
    obtain ⟨c', E', hE', hsE'⟩ := hs' i
    have hv := valuation_eq_one_of_red_ne_zero₂ M i _ hE.1
    have hv' := valuation_eq_one_of_red_ne_zero₂ M i _ hE'.1
    have hm : ∀ {a : F}, (M.V i).valuation a = 1 → a ∈ M.V i := fun h => (ValuationSubring.valuation_le_one_iff _ _).1 h.le
    set a := algebraMap Ω F c * f
    set a' := algebraMap Ω F c' * f'
    have hq : algebraMap Ω F (c / c') * (f / f') = a / a' := by
      rw [map_div₀, div_mul_div_comm]
    have hqv : (M.V i).valuation (a / a') = 1 := by rw [map_div₀, hv, hv', div_one]
    have hr : M.red i (a / a') = M.red i a / M.red i a' := by
      rw [eq_div_iff hE'.1, ← gaussModel_red_mul₂ M i _ _ (hm hqv) (hm hv'), div_mul_cancel₀ _ (by
        intro h0; rw [h0, map_zero] at hv'; exact zero_ne_one hv')]
    refine ⟨c / c', E - E', ?_, fun W => ?_⟩
    · rw [hq, hr]; exact divisor_div₂ hE hE'
    · simp [hsE W, hsE' W]
end PadicSections.G.LocalCurveModels
