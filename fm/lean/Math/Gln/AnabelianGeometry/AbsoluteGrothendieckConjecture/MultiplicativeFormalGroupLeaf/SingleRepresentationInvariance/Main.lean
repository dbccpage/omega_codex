import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.OpenSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.MainTheorems.Invariance

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.R AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def latticeTateCondition (S : W4Base p Cp G) : Prop :=
  ∀ (H : Subgroup G), IsOpen (H : Set G) → ∃ cT : ℝ, ∀ (ν : ℕ) (o : Cp), o ∈ S.C → ∀ ε : ℝ,
    (∀ σ : H, (∀ v i, ‖(((latticeRepresentation S).comp H.subtype) σ v - v) i‖ ≤ (p : ℝ) ^ (-(ν : ℤ))) →
      ‖(S.chi σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
      ‖S.ι (S.chi σ : ℤ_[p]) * (σ : G) • o - o‖ ≤ ε) →
    ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε

theorem latticeTateCondition_of_tateCondition (hT : openSubgroupLatticeActionStatement S) : latticeTateCondition S := fun H hH =>
  hT H hH S.h ((latticeRepresentation S).comp H.subtype)
    (fun v => (latticeRepresentation_cont S v).comp continuous_subtype_val) (fun σ hσ => latticeRepresentation_eq_one_of_fixes S σ hσ)

theorem le_of_twisted_almost_invariant_approximants (hN : W4Norm S) (hT : latticeTateCondition S) (H : Subgroup G) (hH : IsOpen (H : Set G))
    (A : ℝ) (hA : 0 < A) :
    ∃ ν0 : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ (a : padicRationalSpace p S.h) (ν : ℕ), ν0 ≤ ν →
      (p : ℚ_[p]) ^ ν • a ∈ S.T → (p : ℚ_[p]) ^ (ν - 1) • a ∉ S.T → ∀ ε' : ℝ,
      (∀ j, ∃ o ∈ S.C, ‖o - S.c j a‖ ≤ A ∧ ∀ σ ∈ H, S.act σ a - a ∈ S.T →
        ‖S.ι (S.chi σ : ℤ_[p]) * σ • o - o‖ ≤ A * ε') →
      κ ≤ ε' := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨cT, hcT⟩ := hT H hH
  obtain ⟨k, hk⟩ := act_sub_self_mem_T S hN
  obtain ⟨δ, hδ, hlow⟩ := c_lower S hN
  set D : ℝ := (p : ℝ) ^ ((k : ℝ) + cT) with hD
  have hDpos : 0 < D := Real.rpow_pos_of_pos hp0 _
  obtain ⟨N, hN'⟩ := pow_unbounded_of_one_lt (A / δ) hp1
  refine ⟨N + 1, δ / (D * A), div_pos hδ (mul_pos hDpos hA), ?_⟩
  intro a ν hν hTa hnT ε' ho
  obtain ⟨j, hj⟩ := hlow a ν (by omega) hTa hnT
  obtain ⟨o, hoC, hoc, hoσ⟩ := ho j
  have hpν : (p : ℝ) ^ N ≤ (p : ℝ) ^ ν := pow_le_pow_right₀ hp1.le (by omega)
  have hpνpos : 0 < (p : ℝ) ^ ν := pow_pos hp0 ν
  have hup : ‖o‖ ≤ (p : ℝ) ^ (((ν + k : ℕ) : ℝ) + cT) * (A * ε') := by
    refine hcT (ν + k) o hoC (A * ε') fun σ hρ _ => ?_
    have hσa : S.act σ a - a ∈ S.T := hk σ ν a hρ hTa
    exact hoσ σ σ.2 hσa
  have hAlt : A < δ * (p : ℝ) ^ ν := by
    have : A / δ < (p : ℝ) ^ ν := lt_of_lt_of_le hN' hpν
    rwa [div_lt_iff₀ hδ, mul_comm] at this
  have hlo : δ * (p : ℝ) ^ ν ≤ ‖o‖ := by
    have hne : ‖o - S.c j a‖ ≠ ‖S.c j a‖ := ne_of_lt (lt_of_le_of_lt hoc (lt_of_lt_of_le hAlt hj))
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
    rw [sub_add_cancel] at this
    rw [this]; exact hj.trans (le_max_right _ _)
  have hsplit : (p : ℝ) ^ (((ν + k : ℕ) : ℝ) + cT) = (p : ℝ) ^ ν * D := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_add hp0]; congr 1; push_cast; ring
  have hmain : δ ≤ D * A * ε' := by
    have h1 := hlo.trans hup
    rw [hsplit] at h1
    have h2 : (p : ℝ) ^ ν * δ ≤ (p : ℝ) ^ ν * (D * A * ε') := by linarith
    exact le_of_mul_le_mul_left h2 hpνpos
  rw [div_le_iff₀ (mul_pos hDpos hA)]; linarith


theorem gaussFieldCharacterEstimate_of_latticeTate (hT : latticeTateCondition S) (hEv : specializationProps S) (hK : existsNormPreservingPoint S) (hFix : fixedFieldClosedFinite S)
    (hTN : ∀ H : Subgroup G, IsOpen (H : Set G) →
      ∃ (A : ℝ) (l : Fin (S.d + 1) → Cp → Cp), tateTraceFunctionalProps S (S.fix H) H S.ta A l) :
    gaussFieldCharacterEstimate S := by
  intro hN _ H hH
  obtain ⟨hFc, hF'F, -, -⟩ := hFix H hH
  obtain ⟨A0, l, hl⟩ := hTN H hH
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hvr : 0 < ‖S.vr‖ := norm_pos_iff.mpr S.baseElementNeZero
  set A1 := max A0 1 with hA1
  have hA1pos : 0 < A1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set A := A1 / ‖S.vr‖ with hA
  have hApos : 0 < A := div_pos hA1pos hvr
  obtain ⟨ν0, κ, hκ, hass⟩ := le_of_twisted_almost_invariant_approximants S hN hT H hH A hApos
  set cR := max 0 (Real.logb p κ⁻¹) with hcR
  have hpcR1 : 1 ≤ (p : ℝ) ^ cR := Real.one_le_rpow hp1.le (le_max_left _ _)
  have hpcRκ : κ⁻¹ ≤ (p : ℝ) ^ cR := by
    calc κ⁻¹ = (p : ℝ) ^ (Real.logb p κ⁻¹) := (Real.rpow_logb hp0 hp1.ne' (inv_pos.mpr hκ)).symm
      _ ≤ (p : ℝ) ^ cR := Real.rpow_le_rpow_of_exponent_le hp1.le (le_max_right _ _)
  refine ⟨ν0, cR, fun a ν hν hTa hnT g hg k hk hk0 ε hε => ?_⟩
  have hkpos := gauss_pos_of_mem_OP₂ S hk hk0
  have hε0 : 0 ≤ ε := by
    have h0T : S.act 1 a - a ∈ S.T := by
      have h1a : S.act 1 a = a := by rw [map_one]; rfl
      rw [h1a, sub_self]
      show S.gnorm 0 < expConvergenceRadius p
      rw [gnorm_zero]; exact zero_lt_expConvergenceRadius
    have h1 := hε 1 H.one_mem h0T
    simp only [semilinearActPowerSeries_one₂] at h1
    have h2 : 0 ≤ S.gauss (g * S.expLin (S.lin (S.act 1 a - a)) * k - g * k) :=
      MvPowerSeries.gaussNorm_nonneg _ _ _ (fun x => norm_nonneg x)
    by_contra hneg; push Not at hneg
    have : ε * S.gauss k * S.gauss k < 0 := by
      have := mul_pos hkpos hkpos; nlinarith
    linarith
  have hgoal0 : 0 ≤ (p : ℝ) ^ cR * ε * S.gauss k :=
    mul_nonneg (mul_nonneg (by positivity) hε0) hkpos.le
  by_cases hg0 : g = 0
  · rw [hg0]
    have : S.gauss 0 = 0 := MvPowerSeries.gaussNorm_zero _ _ norm_zero
    rw [this]; exact hgoal0
  have hgpos := gauss_pos_of_mem_OP₂ S hg hg0
  by_cases norms_le_uniformBound : 1 ≤ ε * S.gauss k / S.gauss g
  · rw [le_div_iff₀ hgpos, one_mul] at norms_le_uniformBound
    calc S.gauss g ≤ ε * S.gauss k := norms_le_uniformBound
      _ = 1 * ε * S.gauss k := by ring
      _ ≤ (p : ℝ) ^ cR * ε * S.gauss k := by
        have := mul_nonneg hε0 hkpos.le
        nlinarith
  push Not at norms_le_uniformBound
  set ε' := ε * S.gauss k / S.gauss g with hε'
  obtain ⟨u0, hadm, hu⟩ := hK _ hFc hF'F (g * k) (mul_mem hg hk) (mul_ne_zero hg0 hk0)
  have hEvF := hEv.2.2
  obtain ⟨hmemT, hmul, hle, _, _⟩ := hEvF _ hFc hF'F u0 hadm
  have hg0T := (hmemT g hg).1
  have hk0T := (hmemT k hk).1
  have hleg := hle g hg
  have hlek := hle k hk
  have hprod : unitGaussNormOneVar (specializeSeries S u0 g) * unitGaussNormOneVar (specializeSeries S u0 k) = S.gauss g * S.gauss k := by
    rw [← gauss_mul_of_mem_OP₂ S hg hk, ← hu, (hmul g hg k hk).1]
    exact (polyradiusGaussNorm_mul (fun _ => one_pos) hg0T hk0T).symm
  have hn1 : 0 ≤ unitGaussNormOneVar (specializeSeries S u0 g) := polyradiusGaussNorm_nonneg _ _
  have hn2 : 0 ≤ unitGaussNormOneVar (specializeSeries S u0 k) := polyradiusGaussNorm_nonneg _ _
  have hgg : unitGaussNormOneVar (specializeSeries S u0 g) = S.gauss g := by
    by_contra hne
    have hlt := lt_of_le_of_ne hleg hne
    have : unitGaussNormOneVar (specializeSeries S u0 g) * unitGaussNormOneVar (specializeSeries S u0 k) < S.gauss g * S.gauss k :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt (by
        by_contra h0; push Not at h0
        have h00 : unitGaussNormOneVar (specializeSeries S u0 k) = 0 := le_antisymm h0 hn2
        rw [h00, mul_zero] at hprod; have := mul_pos hgpos hkpos; linarith))
        (mul_le_mul_of_nonneg_left hlek hgpos.le)
    linarith
  have hkk : unitGaussNormOneVar (specializeSeries S u0 k) = S.gauss k := by
    rw [hgg] at hprod
    exact mul_left_cancel₀ hgpos.ne' hprod
  set g0 := specializeSeries S u0 g with hyp405
  set k0 := specializeSeries S u0 k with hyp433
  have hyp408 : g0 ≠ 0 := by
    intro h; rw [h, unitGaussNormOneVar_zero] at hgg; linarith
  have hk0ne : k0 ≠ 0 := by
    intro h; rw [h, unitGaussNormOneVar_zero] at hkk; linarith
  set F := S.fix H with hFdef
  have hvrC : S.vr ∈ S.C := S.K'_le_C S.varrho_mem
  have hvrF : S.vr ∈ F := hF'F (S.C_le_F' hvrC)
  have hlg : weierstrassUnitRatio g0 ∈ F := weierstrassUnitRatio_fix S H hg0T hyp408 (hmemT g hg).2
  have hlk : weierstrassUnitRatio k0 ∈ F := weierstrassUnitRatio_fix S H hk0T hk0ne (hmemT k hk).2
  have hbeF : S.be a ∈ F := hF'F (be_mem_subfield S a)
  set b := weierstrassUnitRatio g0 - weierstrassUnitRatio k0 + S.vr * S.be a with hb
  have hbF : b ∈ F := add_mem (sub_mem hlg hlk) (mul_mem hvrF hbeF)
  have hlam1 : ‖weierstrassUnitRatio g0 - weierstrassUnitRatio k0‖ ≤ 1 :=
    (ultrametric_norm_sub_le_max₆ _ _).trans
      (max_le (norm_weierstrassUnitRatio_le_one hg0T hyp408) (norm_weierstrassUnitRatio_le_one hk0T hk0ne))
  have hκε := hass a ν hν hTa hnT ε' fun j => by
    obtain ⟨hlC, hladd, hllin, hlbd, hldual, hlequiv⟩ := hl j
    have hlbe : l j (S.be a) = S.c j a := by
      rw [W4Base.be, map_sum_of_additive_on_subfield (l j) hladd _ _
        (fun i _ => mul_mem (hF'F (S.C_le_F' (S.c_mem i a))) (hF'F (S.H'_le_F' (S.pointCoordMem i))))]
      rw [Finset.sum_congr rfl fun i _ => hllin _ (S.c_mem i a) _ (hF'F (S.H'_le_F' (S.pointCoordMem i)))]
      simp only [hldual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hlb : l j b = l j (weierstrassUnitRatio g0 - weierstrassUnitRatio k0) + S.vr * S.c j a := by
      rw [hb, hladd _ (sub_mem hlg hlk) _ (mul_mem hvrF hbeF), hllin _ hvrC _ hbeF, hlbe]
    refine ⟨l j b * S.vr⁻¹, mul_mem (hlC b hbF) (inv_mem hvrC), ?_, fun σ hσ hσa => ?_⟩
    · have : l j b * S.vr⁻¹ - S.c j a = l j (weierstrassUnitRatio g0 - weierstrassUnitRatio k0) * S.vr⁻¹ := by
        rw [hlb, add_mul, mul_comm S.vr, mul_assoc, mul_inv_cancel₀ S.baseElementNeZero, mul_one,
          add_sub_cancel_right]
      rw [this, norm_mul, norm_inv, ← div_eq_mul_inv, hA]
      refine div_le_div_of_nonneg_right ?_ hvr.le
      calc ‖l j (weierstrassUnitRatio g0 - weierstrassUnitRatio k0)‖ ≤ A0 * ‖weierstrassUnitRatio g0 - weierstrassUnitRatio k0‖ :=
            hlbd _ (sub_mem hlg hlk)
        _ ≤ A1 * ‖weierstrassUnitRatio g0 - weierstrassUnitRatio k0‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ A1 * 1 := mul_le_mul_of_nonneg_left hlam1 hA1pos.le
        _ = A1 := mul_one _
    · have hstep := norm_character_twist_sub_le S hEv hFc hF'F hadm hg hk hgg hkk hgpos hkpos a ε hσ hσa
        (hε σ hσ hσa) norms_le_uniformBound
      have hσb : σ • b ∈ F := smul_mem_fix₂ S hσ hbF
      have hι : S.ι (S.chi σ : ℤ_[p]) ∈ S.C := iota_memC S _
      have hyF : S.ι (S.chi σ : ℤ_[p]) * σ • b ∈ F := mul_mem (hF'F (S.C_le_F' hι)) hσb
      have hvrσ : σ • S.vr⁻¹ = S.vr⁻¹ := by rw [smul_inv'', S.K'_fix σ _ S.varrho_mem]
      have heq : S.ι (S.chi σ : ℤ_[p]) * σ • (l j b * S.vr⁻¹) - l j b * S.vr⁻¹ =
          l j (S.ι (S.chi σ : ℤ_[p]) * σ • b - b) * S.vr⁻¹ := by
        rw [smul_mul', hvrσ, ← hlequiv σ hσ b hbF, map_sub_of_additive_on_subfield (l j) hladd hyF hbF,
          hllin _ hι _ hσb]
        ring
      rw [heq, norm_mul, norm_inv, ← div_eq_mul_inv, hA, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hvr.le
      calc ‖l j (S.ι (S.chi σ : ℤ_[p]) * σ • b - b)‖
          ≤ A0 * ‖S.ι (S.chi σ : ℤ_[p]) * σ • b - b‖ := hlbd _ (sub_mem hyF hbF)
        _ ≤ A1 * ‖S.ι (S.chi σ : ℤ_[p]) * σ • b - b‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ A1 * ε' := mul_le_mul_of_nonneg_left hstep hA1pos.le
  have hfin : S.gauss g ≤ ε * S.gauss k / κ := by
    rw [hε', le_div_iff₀ hgpos] at hκε
    rw [le_div_iff₀ hκ]; linarith
  calc S.gauss g ≤ ε * S.gauss k / κ := hfin
    _ = κ⁻¹ * ε * S.gauss k := by ring
    _ ≤ (p : ℝ) ^ cR * ε * S.gauss k := by
      have := mul_nonneg hε0 hkpos.le
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hpcRκ this


theorem gaussFieldCharacterEstimate_of_specializationProps (hT : latticeTateCondition S) (hEv : specializationProps S) : gaussFieldCharacterEstimate S :=
  gaussFieldCharacterEstimate_of_latticeTate S hT hEv (existsNormPreservingPoint_thm S) (fixedFieldClosedFinite_thm S) (exists_trace_functionals_fixed_field S)

theorem gaussFieldCharacterEstimate_of_latticeTateCondition (hT : latticeTateCondition S) : gaussFieldCharacterEstimate S :=
  gaussFieldCharacterEstimate_of_specializationProps S hT (specializationProps_thm S)

theorem almostInvariantApproximation_of_special_case {S : W4Base p Cp G} (N : W4Norm S) (hmono : S.taAreMonomialVariables) (D : LeafData S)
    (hT : latticeTateCondition S) (hDec : gaussFieldComponentBound S) :
    ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation D H := by
  have hsn := supNormProperties_thm D
  have apply_eq_root_pow_mul : kummerExtensionStructure S := AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.Kum_thm S
  have hKA : KummerSupNormMultiplicative S := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S
  have hR : gaussFieldCharacterEstimate S := gaussFieldCharacterEstimate_of_latticeTateCondition S hT
  have hfix := fixedFieldFinite_thm S
  have hDesc : almostInvariantDescent D := descentOfDensityAndAx_thm p Cp G S D apply_eq_root_pow_mul hKA hsn hfix (algebraicCoeffDensity_thm S)
    (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxStep.axLemmaFiniteGaloisStep_thm D)
  have hComp : invariantComponentsBound D := invariantComponentsBound_thm hDesc hDec hR hKA hfix hsn (componentNormalForm_thm S)
    (gaussNormMulExpEq_thm S) (galoisPreservesSmallSubgroup_thm S) (actionPreservesGaussNorm_thm S) (subgroupPreservesFixedAlgebra_thm S D)
    (orderModSmallSubgroup_thm S) (lowOrderMemLattice_thm S)
  exact invarianceOfSteps_thm p Cp G S N hmono D (fun H _ => almostInvariantPowerScaling_thm D H) hsn hKA hComp
    (taylorSeriesLimitBound_thm D)

theorem almostInvariantApproximation_of_finite_extension {S : W4Base p Cp G} (N : W4Norm S) (hmono : S.taAreMonomialVariables) (D : LeafData S)
    (hT : latticeTateCondition S) (hfin : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.componentBoundFiniteExtension S) :
    ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation D H :=
  almostInvariantApproximation_of_special_case N hmono D hT
    (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.gaussFieldComponentBound_of_lift_of_multiplicative S
      (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.Lift_gens S hfin fun _ _ => AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_gens_C1 S)
      (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S))

theorem almostInvariantApproximation_of_lattice_case {S : W4Base p Cp G} (N : W4Norm S) (hmono : S.taAreMonomialVariables) (D : LeafData S)
    (hT : latticeTateCondition S) : ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation D H :=
  almostInvariantApproximation_of_finite_extension N hmono D hT (AbsoluteGrothendieck.LeafBundles.Top.componentBoundFiniteExtension_holds p Cp G S)

end

def invarianceOfLatticeTate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (_ : W4Norm S) (_ : S.taAreMonomialVariables) (D : LeafData S),
    latticeTateCondition S → ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation D H

theorem invarianceOfLatticeTate_thm : invarianceOfLatticeTate := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S N hmono D hT
  exact almostInvariantApproximation_of_lattice_case N hmono D hT

theorem almostInvariantTheorem_of_invarianceOfLatticeTate : almostInvariantTheoremMonomial := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S N hmono D hT
  exact almostInvariantApproximation_of_lattice_case N hmono D (latticeTateCondition_of_tateCondition S hT)

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance
