import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.ZeroAndPole
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.ResidueNormalization
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def SimplePoleFunctionExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (P P' : HPlace Ω F) (w : M.SpecialFibrePlace), M.Gd w → (∀ j, X.w j ≠ w) → M.PlaceReducesTo₂ P w → M.PlaceReducesTo₂ P' w → P ≠ P' →
        ∃ (ph : F) (E : HDiv Ω F) (γ : Ω), IsPrincipalDivisorOf ph E ∧ (∀ i, ph ∈ M.V i) ∧ E P = -1 ∧
          (∀ R, R ≠ P → (∀ j, ¬ M.PlaceReducesTo₂ R (X.w j)) → 0 ≤ E R) ∧ γ ≠ 0 ∧ ‖b.j γ‖ < 1 ∧
          Val P' (algebraMap Ω F γ * ph) 1
namespace DivisorOrderValuation
variable {K L : Type} [Field K] [Field L] [Algebra K L]
theorem mem_place_iff_ord_nonneg {g : L} {E : HDiv K L} (hE : IsDivOf K L g E) (R : HPlace K L) (t : L) (ht : IsUnif R t) :
    g ∈ R.1 ↔ 0 ≤ E R := by
  rw [← R.1.valuation_le_one_iff, hE R t ht, ← zpow_zero (R.1.valuation t), valuation_zpow_le_zpow_iff_of_isUnif₂ ht]
theorem valuation_lt_one_iff_ord_pos {g : L} {E : HDiv K L} (hE : IsDivOf K L g E) (R : HPlace K L) (t : L) (ht : IsUnif R t) :
    R.1.valuation g < 1 ↔ 1 ≤ E R := by
  rw [hE R t ht, ← zpow_zero (R.1.valuation t), ← not_le, valuation_zpow_le_zpow_iff_of_isUnif₂ ht]
  omega
theorem valuation_eq_one_iff_ord_eq_zero {g : L} {E : HDiv K L} (hE : IsDivOf K L g E) (R : HPlace K L) (t : L) (ht : IsUnif R t) :
    R.1.valuation g = 1 ↔ E R = 0 := by
  rw [hE R t ht, ← zpow_zero (R.1.valuation t)]
  constructor
  · intro h
    have h1 := (valuation_zpow_le_zpow_iff_of_isUnif₂ ht _ _).1 h.le
    have h2 := (valuation_zpow_le_zpow_iff_of_isUnif₂ ht _ _).1 h.ge
    omega
  · intro h; rw [h]
end DivisorOrderValuation
theorem twoPointFunctionExists_isAwayFromConstantTerms : M2 → ModelConstantsStatement → SimplePoleFunctionExists → TwoPointFunctionExists := by
  intro hM2 hCn hPh l _ Ω κ F _ _ _ _ b M k τ hA hG
  obtain ⟨k0, h0⟩ := hPh l Ω κ F b M k τ hA hG
  refine ⟨k0, fun k' hk r X Q hQ D fn hD P P' w hw hj hP hP' hPP => ?_⟩
  obtain ⟨ph, E, γ, hDph, hphV, hEP, hEnn, hγ0, hγ1, hval'⟩ := h0 k' hk r X Q hQ D fn hD P P' w hw hj hP hP' hPP
  have hΩ := LtL_algClosed b
  have hunif : ∀ R : HPlace Ω F, ∃ t, IsUnif R t := fun R => PadicSections.G.SUnitFiniteGeneration.unif_ex M.ff.1 R
  have hgs : ∀ i (d : Ω), algebraMap Ω F d ∈ M.V i ↔ d ∈ b.O := fun i d => ((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1 d
  let f : F := 1 - algebraMap Ω F γ * ph
  obtain ⟨tP, htP⟩ := hunif P
  have hvph : P.1.valuation ph = P.1.valuation tP ^ (-1 : ℤ) := by rw [hDph.2 P tP htP, hEP]
  have norms_le_uniformBound : 1 < P.1.valuation (algebraMap Ω F γ * ph) := by
    rw [map_mul, DiscFunctionNormalization.cval P γ hγ0, one_mul, hvph, zpow_neg_one]
    exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 (valuation_ne_zero_of_isUnif₄ htP), htP.1⟩
  have hvf : P.1.valuation f = P.1.valuation (algebraMap Ω F γ * ph) := by
    have e : f = -(algebraMap Ω F γ * ph) + 1 := by simp only [f]; ring
    rw [e, Valuation.map_add_eq_of_lt_left, Valuation.map_neg]
    rw [Valuation.map_neg, map_one]; exact norms_le_uniformBound
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvf
    rw [← hvf] at norms_le_uniformBound
    exact absurd norms_le_uniformBound (by simp)
  obtain ⟨Ef, hEf⟩ := (PadicSections.V.CBaseT_base Ω F M.ff.1).2.2.1 f hf0
  refine ⟨f, Ef, ⟨hf0, hEf⟩, ?_⟩
  have hEfP : Ef P = -1 := by
    have h1 := hEf P tP htP
    rw [hvf, map_mul, DiscFunctionNormalization.cval P γ hγ0, one_mul, hvph] at h1
    have a1 := (valuation_zpow_le_zpow_iff_of_isUnif₂ htP _ _).1 h1.le
    have a2 := (valuation_zpow_le_zpow_iff_of_isUnif₂ htP _ _).1 h1.ge
    omega
  have hγV : ∀ i, (M.V i).valuation (algebraMap Ω F γ) < 1 := by
    intro i
    have hO : γ ∈ b.O := (b.ok.2.2.1 _).2 hγ1.le
    have h1 := ((M.V i).valuation_le_one_iff _).2 ((hgs i γ).2 hO)
    have hnot : γ⁻¹ ∉ b.O := by
      intro h
      have := (b.ok.2.2.1 _).1 h
      rw [map_inv₀, norm_inv] at this
      have hp : 0 < ‖b.j γ‖ := norm_pos_iff.2 ((map_ne_zero _).2 hγ0)
      rw [inv_le_one₀ hp] at this
      linarith
    have h2 : ¬ (M.V i).valuation (algebraMap Ω F γ⁻¹) ≤ 1 := fun h => hnot ((hgs i _).1 (((M.V i).valuation_le_one_iff _).1 h))
    rw [map_inv₀, map_inv₀] at h2
    have h3 : (M.V i).valuation (algebraMap Ω F γ) ≠ 0 := by simpa using hγ0
    by_contra hc
    exact h2 ((inv_le_one₀ (zero_lt_iff.2 h3)).2 (not_lt.1 hc))
  have hfV : ∀ i, f ∈ M.V i := fun i => (M.V i).sub_mem (M.V i).one_mem
    ((M.V i).mul_mem _ _ (((M.V i).valuation_le_one_iff _).1 (hγV i).le) (hphV i))
  have hred : ∀ i, M.red i f = 1 := by
    intro i
    have hm : algebraMap Ω F γ * ph ∈ M.V i := (M.V i).mul_mem _ _ (((M.V i).valuation_le_one_iff _).1 (hγV i).le) (hphV i)
    have hlt : (M.V i).valuation (algebraMap Ω F γ * ph) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (((M.V i).valuation_le_one_iff _).2 (hphV i))) (hγV i)
    have hR0 : M.R i ⟨_, hm⟩ = 0 := by
      by_contra hne
      have : IsLocalHom (M.R i) := (M.rd i).2.1
      have hu := isUnit_of_map_unit (M.R i) _ (Ne.isUnit hne)
      exact absurd (((M.V i).valuation_eq_one_iff _).1 hu) (ne_of_lt hlt)
    unfold GaussModel.red
    rw [dif_pos (hfV i)]
    have e : (⟨f, hfV i⟩ : M.V i) = 1 - ⟨_, hm⟩ := rfl
    rw [e, map_sub, map_one, hR0, sub_zero]
  have hcn : ∀ w' : M.SpecialFibrePlace, M.Gd w' → (Ef.sum fun R n => if M.PlaceReducesTo₂ R w' then n else 0) = 0 := by
    intro w' hw'
    have hdv : ∀ i, IsPrincipalDivisorOf (M.red i (algebraMap Ω F ((fun _ => (1 : Ω)) i) * f)) (0 : HDiv κ (M.Fb i)) := by
      intro i
      simp only [map_one, one_mul, hred]
      exact ⟨one_ne_zero, fun V t _ => by simp⟩
    rw [hCn l Ω κ F b M f Ef (fun _ => 1) (fun _ => 0) w' ⟨hf0, hEf⟩ hdv]
    simp
  have hdisc : ∀ j, (Ef.sum fun R n => if M.PlaceReducesTo₂ R (X.w j) then n else 0) = 0 := fun j => hcn _ (X.pl.2.2.2 j).1
  have hnotP : ∀ j, ¬ M.PlaceReducesTo₂ P (X.w j) := fun j h => hj j (ConstantReductionOnComponent.disc_eq_of_over hM2 X j P w h hP).symm
  have hreg : ∀ R, R ≠ P → (∀ j, ¬ M.PlaceReducesTo₂ R (X.w j)) → 0 ≤ Ef R := by
    intro R hR hRj
    obtain ⟨t, ht⟩ := hunif R
    have hphR : ph ∈ R.1 := (DivisorOrderValuation.mem_place_iff_ord_nonneg hDph.2 R t ht).2 (hEnn R hR hRj)
    have hγR : algebraMap Ω F γ ∈ R.1 := R.2.1 γ
    exact (DivisorOrderValuation.mem_place_iff_ord_nonneg hEf R t ht).1 (R.1.sub_mem R.1.one_mem (R.1.mul_mem _ _ hγR hphR))
  have hP'j : ∀ j, ¬ M.PlaceReducesTo₂ P' (X.w j) := fun j h => hj j (ConstantReductionOnComponent.disc_eq_of_over hM2 X j P' w h hP').symm
  have hEfP' : 1 ≤ Ef P' := by
    obtain ⟨t, ht⟩ := hunif P'
    apply (DivisorOrderValuation.valuation_lt_one_iff_ord_pos hEf P' t ht).1
    have e : f = -(algebraMap Ω F γ * ph - algebraMap Ω F 1) := by simp only [f, map_one]; ring
    rw [e, Valuation.map_neg]
    exact hval'
  have hsum := hcn w hw
  have hov : ∀ R, M.PlaceReducesTo₂ R w → R ≠ P → 0 ≤ Ef R := fun R hR hRP =>
    hreg R hRP fun j h => hj j (ConstantReductionOnComponent.disc_eq_of_over hM2 X j R w h hR).symm
  have hPs : P ∈ Ef.support := by rw [Finsupp.mem_support_iff, hEfP]; simp
  have hP's : P' ∈ Ef.support := by rw [Finsupp.mem_support_iff]; omega
  have hsplit : (Ef.sum fun R n => if M.PlaceReducesTo₂ R w then n else 0) =
      Ef P + Ef P' + ∑ R ∈ (Ef.support.erase P).erase P', (if M.PlaceReducesTo₂ R w then Ef R else 0) := by
    simp only [Finsupp.sum]
    rw [← Finset.add_sum_erase _ _ hPs, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hPP, hP's⟩)]
    rw [if_pos hP, if_pos hP', add_assoc]
  have hrest : ∀ R ∈ (Ef.support.erase P).erase P', 0 ≤ (if M.PlaceReducesTo₂ R w then Ef R else 0) := by
    intro R hR
    have h1 := Finset.mem_erase.1 hR
    have h2 := Finset.mem_erase.1 h1.2
    split_ifs with h
    · exact hov R h h2.1
    · exact le_rfl
  have hrs := Finset.sum_nonneg hrest
  rw [hsplit, hEfP] at hsum
  have hEfP'1 : Ef P' = 1 := by omega
  have hrest0 : ∑ R ∈ (Ef.support.erase P).erase P', (if M.PlaceReducesTo₂ R w then Ef R else 0) = 0 := by omega
  have hrest0' := (Finset.sum_eq_zero_iff_of_nonneg hrest).1 hrest0
  refine ⟨hEfP'1, hEfP, fun R hR1 hR2 hRj => ?_, hdisc⟩
  by_cases hRs : R ∈ Ef.support
  swap
  · exact Finsupp.notMem_support_iff.1 hRs
  obtain ⟨w', hw'⟩ := ((hM2 l Ω κ F b M).2.1) R
  by_cases hgw : M.Gd w'
  · by_cases hww : w' = w
    · subst hww
      have := hrest0' R (Finset.mem_erase.2 ⟨hR2, Finset.mem_erase.2 ⟨hR1, hRs⟩⟩)
      rwa [if_pos hw'] at this
    ·
      have hnn : ∀ R' ∈ Ef.support, 0 ≤ (if M.PlaceReducesTo₂ R' w' then Ef R' else 0) := by
        intro R' _
        split_ifs with h
        · have hR'P : R' ≠ P := fun h' => hww (by
            rw [h'] at h
            exact ((hw.1 w') ((((hM2 l Ω κ F b M).2.2 w).2.1 P w' hP).1 h)))
          exact hreg R' hR'P fun j hj' => hRj j (by
            have e1 := ConstantReductionOnComponent.disc_eq_of_over hM2 X j R' w' hj' h
            rw [e1] at hw'
            exact hw')
        · exact le_rfl
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (hcn w' hgw) R hRs
      rwa [if_pos hw'] at hz
  ·
    have hw'j : ∀ j, X.w j ≠ w' := fun j h => hgw (h ▸ (X.pl.2.2.2 j).1)
    have hfR : ∀ R', M.PlaceReducesTo₂ R' w' → f ∈ R'.1 := by
      intro R' hR'
      have hR'P : R' ≠ P := fun h' => hgw (by
        rw [h'] at hR'
        have := (hw.1 w') ((((hM2 l Ω κ F b M).2.2 w).2.1 P w' hP).1 hR')
        rw [this]; exact hw)
      obtain ⟨t, ht⟩ := hunif R'
      exact (DivisorOrderValuation.mem_place_iff_ord_nonneg hEf R' t ht).2 (hreg R' hR'P fun j hj' => hw'j j (ConstantReductionOnComponent.disc_eq_of_over hM2 X j R' w' hj' hR').symm)
    obtain ⟨cv, hcv, hcv'⟩ := ((hM2 l Ω κ F b M).2.2 w').2.2 f hfR (fun w'' _ => hfV w''.1)
    have hv : w'.2.1.valuation (M.red w'.1 f - algebraMap κ _ cv) < 1 := hcv w' ((hM2 l Ω κ F b M).1.refl _)
    rw [hred] at hv
    have hc1 : (1 : κ) - cv = 0 := DiscParameterValuation.small w'.2 _ (by rw [map_sub, map_one]; exact hv)
    obtain ⟨c', hc'v, hc'r⟩ := hcv' R hw'
    have hc'1 : b.r c' = 1 := by rw [hc'r]; exact (sub_eq_zero.1 hc1).symm
    have : IsLocalHom b.r := b.ok.1.2.2
    have hcu : IsUnit c' := isUnit_of_map_unit b.r c' (by rw [hc'1]; exact isUnit_one)
    have hc'0 : (c' : Ω) ≠ 0 := fun h0 => by
      have : c' = 0 := Subtype.ext h0
      rw [this] at hcu; exact not_isUnit_zero hcu
    obtain ⟨t, ht⟩ := hunif R
    apply (DivisorOrderValuation.valuation_eq_one_iff_ord_eq_zero hEf R t ht).1
    have e : f = (f - algebraMap Ω F c') + algebraMap Ω F c' := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, DiscFunctionNormalization.cval R _ hc'0]
    rw [DiscFunctionNormalization.cval R _ hc'0]
    exact hc'v
end PadicSections.G.LocalCurveModels
