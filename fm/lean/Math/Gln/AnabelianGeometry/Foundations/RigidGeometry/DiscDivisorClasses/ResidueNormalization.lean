import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.ConstantReduction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.UnitFactor
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace ReductionMultiplicativity
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
theorem reduction_mul₂ (i : Fin M.n) (x y : F) (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x * y) = M.red i x * M.red i y := by
  unfold GaussModel.red
  rw [dif_pos ((M.V i).mul_mem _ _ hx hy), dif_pos hx, dif_pos hy, ← map_mul]
  rfl
theorem reduction_algebraMap (i : Fin M.n) (d : b.O) (h : algebraMap Ω F d ∈ M.V i) :
    M.red i (algebraMap Ω F d) = algebraMap κ (M.Fb i) (b.r d) := by
  unfold GaussModel.red
  rw [dif_pos h]
  exact (M.rd i).2.2.2 d h
end ReductionMultiplicativity
theorem discFunctionResidueOne_isAwayFromConstantTerms : M1 → M2 → ModelConstantsStatement → M4 → DiscFunctionResidueOne := by
  intro hM1 hM2 hCn hM4 l _ Ω κ F _ _ _ _ b M k τ hA hG
  refine ⟨k, fun k' _ r X Q hQ D fn hD m f hDv => ?_⟩
  by_cases hn : IsEmpty (Fin M.n)
  · exact ⟨1, one_ne_zero, fun i => isEmptyElim i⟩
  rw [not_isEmpty_iff] at hn
  have hsc : ∀ c : Ω, c ≠ 0 → ∀ g : F, IsPrincipalDivisorOf g (DiscPointDivisor Q m) → IsPrincipalDivisorOf (algebraMap Ω F c * g) (DiscPointDivisor Q m) := by
    intro c hc g hg
    refine ⟨mul_ne_zero (by simpa using hc) hg.1, fun V t ht => ?_⟩
    rw [map_mul, DiscFunctionNormalization.cval V c hc, one_mul]
    exact hg.2 V t ht
  have hgs : ∀ i (d : Ω), algebraMap Ω F d ∈ M.V i ↔ d ∈ b.O := fun i d => ((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1 d
  have hc1 : ∀ i, ∃ c : Ω, (M.V i).valuation (algebraMap Ω F c * f) = 1 := fun i =>
    (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.1 i f hDv.1
  choose c1 hc1 using hc1
  have hc10 : ∀ i, c1 i ≠ 0 := fun i h => by
    have := hc1 i
    rw [h, map_zero, zero_mul, map_zero] at this
    exact zero_ne_one this
  obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => ‖b.j (c1 i)‖) Finset.univ_nonempty
  have hall1 : ∀ i, algebraMap Ω F (c1 i0) * f ∈ M.V i := by
    intro i
    have hp : 0 < ‖b.j (c1 i)‖ := norm_pos_iff.2 ((map_ne_zero _).2 (hc10 i))
    have hq : c1 i0 * (c1 i)⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 (by
      rw [map_mul, map_inv₀, norm_mul, norm_inv, mul_inv_le_iff₀ hp, one_mul]
      exact hmin i (Finset.mem_univ i))
    have e : algebraMap Ω F (c1 i0) * f = algebraMap Ω F (c1 i0 * (c1 i)⁻¹) * (algebraMap Ω F (c1 i) * f) := by
      rw [← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ (hc10 i), mul_one]
    rw [e]
    exact (M.V i).mul_mem _ _ ((hgs i _).2 hq) (((M.V i).valuation_le_one_iff _).1 (hc1 i).le)
  have hD1 := hsc _ (hc10 i0) f hDv
  have hr0 : M.red i0 (algebraMap Ω F (c1 i0) * f) ≠ 0 := ConstantReductionOnComponent.reduction_ne_zero_of_valuation_eq_one i0 _ (hall1 i0) (hc1 i0)
  obtain ⟨c0, hc0⟩ := ConstantReductionOnComponent.reduction_eq_const hM1 hM2 hCn X Q hQ m _ hD1 hall1 i0 hr0
  have hc00 : c0 ≠ 0 := fun h => hr0 (by rw [hc0, h, map_zero])
  obtain ⟨c', hc'⟩ := b.ok.2.1 c0
  have : IsLocalHom b.r := b.ok.1.2.2
  have hcu : IsUnit c' := isUnit_of_map_unit b.r c' (by rw [hc']; exact hc00.isUnit)
  let d : b.O := ((hcu.unit⁻¹ : b.Oˣ) : b.O)
  have hdc : d * c' = 1 := by simp [d]
  have hdc' : (d : Ω) * (c' : Ω) = 1 := by
    have := congrArg Subtype.val hdc
    simpa using this
  have hd0 : (d : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one hdc'
  let c2 : Ω := (d : Ω) * c1 i0
  have hc2 : c2 ≠ 0 := mul_ne_zero hd0 (hc10 i0)
  have e2 : algebraMap Ω F c2 * f = algebraMap Ω F (d : Ω) * (algebraMap Ω F (c1 i0) * f) := by
    simp only [c2, map_mul, mul_assoc]
  have hall2 : ∀ i, algebraMap Ω F c2 * f ∈ M.V i := fun i => by
    rw [e2]; exact (M.V i).mul_mem _ _ ((hgs i _).2 d.2) (hall1 i)
  have hD2 := hsc c2 hc2 f hDv
  have hred0 : M.red i0 (algebraMap Ω F c2 * f) = 1 := by
    rw [e2, ReductionMultiplicativity.reduction_mul₂ i0 _ _ ((hgs i0 _).2 d.2) (hall1 i0), ReductionMultiplicativity.reduction_algebraMap i0 d ((hgs i0 _).2 d.2), hc0, ← map_mul,
      ← hc', ← map_mul, hdc, map_one, map_one]
  let S : Set (Fin M.n) := {i | M.red i (algebraMap Ω F c2 * f) = 1}
  have hcl : ∀ w w' : M.SpecialFibrePlace, M.SameChartValues w w' → w.1 ∈ S → w'.1 ∈ S := by
    intro w w' hs hw
    by_cases hj : ∃ j, X.w j = w
    · obtain ⟨j, rfl⟩ := hj
      rw [(X.pl.2.2.2 j).1.1 w' hs]
      exact hw
    · push Not at hj
      obtain ⟨cv, hcv, -⟩ := ((hM2 l Ω κ F b M).2.2 w).2.2 _
        (ConstantReductionOnComponent.mem_place_of_off_discs hM2 X Q hQ m _ hD2 w hj) (fun w'' _ => hall2 w''.1)
      have hv : w.2.1.valuation (M.red w.1 (algebraMap Ω F c2 * f) - algebraMap κ _ cv) < 1 :=
        hcv w ((hM2 l Ω κ F b M).1.refl _)
      have hw1 : M.red w.1 (algebraMap Ω F c2 * f) = 1 := hw
      rw [hw1] at hv
      have hcv1 : cv = 1 := by
        have : (1 : κ) - cv = 0 := DiscParameterValuation.small w.2 _ (by rw [map_sub, map_one]; exact hv)
        exact (sub_eq_zero.1 this).symm
      have hv' : w'.2.1.valuation (M.red w'.1 (algebraMap Ω F c2 * f) - algebraMap κ _ cv) < 1 := hcv w' hs
      rw [hcv1, map_one] at hv'
      have hne : M.red w'.1 (algebraMap Ω F c2 * f) ≠ 0 := by
        intro h0
        rw [h0, zero_sub, Valuation.map_neg, map_one] at hv'
        exact lt_irrefl _ hv'
      obtain ⟨c3, hc3⟩ := ConstantReductionOnComponent.reduction_eq_const hM1 hM2 hCn X Q hQ m _ hD2 hall2 w'.1 hne
      rw [hc3] at hv'
      have h3 : c3 - 1 = 0 := DiscParameterValuation.small w'.2 _ (by rw [map_sub, map_one]; exact hv')
      show M.red w'.1 (algebraMap Ω F c2 * f) = 1
      rw [hc3, sub_eq_zero.1 h3, map_one]
  have hSu : S = Set.univ := by
    rcases hM4 l Ω κ F b M S hcl with h | h
    · exfalso
      have : i0 ∈ S := hred0
      rw [h] at this
      exact this
    · exact h
  refine ⟨c2, hc2, fun i => ?_⟩
  have hi : M.red i (algebraMap Ω F c2 * f) = 1 := by
    have : i ∈ S := by rw [hSu]; trivial
    exact this
  have hx : algebraMap Ω F c2 * f - 1 ∈ M.V i := (M.V i).sub_mem (hall2 i) (M.V i).one_mem
  have hR0 : M.R i ⟨_, hx⟩ = 0 := by
    have e : (⟨_, hx⟩ : M.V i) = ⟨_, hall2 i⟩ - 1 := rfl
    rw [e, map_sub, map_one]
    have : M.red i (algebraMap Ω F c2 * f) = M.R i ⟨_, hall2 i⟩ := by unfold GaussModel.red; rw [dif_pos (hall2 i)]
    rw [← this, hi, sub_self]
  have hnu : ¬ IsUnit (⟨_, hx⟩ : M.V i) := fun hu => by
    have := hu.map (M.R i)
    rw [hR0] at this
    exact not_isUnit_zero this
  exact ((M.V i).valuation_lt_one_iff _).1 ((IsLocalRing.mem_maximalIdeal _).2 hnu)
theorem principalDivisorClassZero_isAwayFromConstantTerms_M : M1 → M2 → ModelConstantsStatement → M4 → PrincipalDivisorClassZero := fun h1 h2 hc h4 =>
  principalDivisorClassZero_isAwayFromConstantTerms (discFunctionOneUnit_isAwayFromConstantTerms (discFunctionConstNormalization_isAwayFromConstantTerms h1 (discFunctionResidueOne_isAwayFromConstantTerms h1 h2 hc h4)) (discFunctionQuotientOneUnit_isAwayFromConstantTerms h2))
end PadicSections.G.LocalCurveModels
