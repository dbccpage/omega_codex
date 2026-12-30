import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.Decomposition.FullRankPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.SingleRepresentationInvariance.Main

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.R AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance MvPowerSeries
  AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

section R

variable (S : W4Base p Cp G)

theorem fixedGaussFieldBound_of (hT : latticeTateCondition S) (hEv : specializationProps S) (hK : existsNormPreservingPoint S) (hFix : fixedFieldClosedFinite S)
    (hTN : ∀ H : Subgroup G, IsOpen (H : Set G) →
      ∃ (A : ℝ) (l : Fin (S.d + 1) → Cp → Cp), tateTraceFunctionalProps S (S.fix H) H S.ta A l) :
    FixedGaussFieldBound S := by
  intro hN H hH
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

theorem fixedGaussFieldBound_thm (hT : latticeTateCondition S) : FixedGaussFieldBound S :=
  fixedGaussFieldBound_of S hT (specializationProps_thm S) (existsNormPreservingPoint_thm S) (fixedFieldClosedFinite_thm S) (exists_trace_functionals_fixed_field S)

end R

theorem axLemmaDescent_of_thm (S : W4Base p Cp G) (D : LeafData S) (hkum : kummerExtensionStructure S)
    (hkabs : KummerSupNormMultiplicative S) (hsn : supNormProperties D) (hfix : fixedFieldFinite S) (hdens : algebraicCoeffDensity S)
    (hax : AxLemmaFiniteGaloisStep D) : AxLemmaDescent D := by
  intro N H hH n hn x hx hx1 δ hδ hinv η hη
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  set η1 : ℝ := min (η / (p : ℝ) ^ 2) 1 with hη1
  have hη1pos : 0 < η1 := lt_min (div_pos hη hp2) one_pos
  have hη1le : η1 ≤ 1 := min_le_right _ _
  have hη1η : (p : ℝ) ^ 2 * η1 ≤ η := by
    have := min_le_left (η / (p : ℝ) ^ 2) 1
    calc (p : ℝ) ^ 2 * η1 ≤ (p : ℝ) ^ 2 * (η / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_left this hp2.le
      _ = η := by field_simp
  have hη1η' : η1 ≤ η := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hp1.le
    nlinarith
  obtain ⟨L, hIsLocallyFiniteVector, hLgal, hFL, s, f, g, hfg, hxrep, -, hxy⟩ := hdens hfix H hH n x hx η1 hη1pos
  set y := ∑ a ∈ s, S.mono a (g a) with hydef
  have hyL : y ∈ S.A n L.toSubfield :=
    sum_mono_mem_A S s g fun a ha => ⟨(hfg a ha).1, (hfg a ha).2.2.1⟩
  have hy : y ∈ S.A n ⊤ := S.levelAlgebra_mono_subfield n le_top hyL
  have hxy' : x - y ∈ S.A n ⊤ := sub_mem hx hy
  have hy1 : S.snorm y ≤ 1 := by
    have : y = x - (x - y) := by ring
    rw [this]
    exact (supNormProperties_sub_le hsn N hn hx hxy').trans (max_le hx1 (hxy.trans hη1le))
  have hyinv : ∀ σ ∈ H ⊓ S.De, S.snorm (D.actA σ y - y) ≤ max δ η1 := by
    intro σ hσ
    have hσH : σ ∈ H := (Subgroup.mem_inf.mp hσ).1
    have e1 : D.actA σ y - y = (D.actA σ x - x) - (D.actA σ (x - y) - (x - y)) := by
      rw [map_sub]; ring
    have hA : S.snorm (D.actA σ (x - y)) = S.snorm (x - y) := (hsn N n hn).2.2.2.1 _ hxy' σ
    have hAx : D.actA σ x ∈ S.A n ⊤ := (hsn N n hn).2.2.2.2.2 x hx σ
    have hAxy : D.actA σ (x - y) ∈ S.A n ⊤ := (hsn N n hn).2.2.2.2.2 _ hxy' σ
    rw [e1]
    refine (supNormProperties_sub_le hsn N hn (sub_mem hAx hx) (sub_mem hAxy hxy')).trans (max_le ?_ ?_)
    · exact (hinv σ hσH).trans (le_max_left _ _)
    · refine (supNormProperties_sub_le hsn N hn hAxy hxy').trans (max_le ?_ ?_)
      · rw [hA]; exact hxy.trans (le_max_right _ _)
      · exact hxy.trans (le_max_right _ _)
  obtain ⟨k, hk, hk0, u, hu, hku⟩ := hax N hkum hkabs hsn hfix H hH L hIsLocallyFiniteVector hLgal hFL n hn s g
    (fun a ha => ⟨(hfg a ha).1, (hfg a ha).2.2.1, (hfg a ha).2.2.2.1⟩) y hydef hy1
    (max δ η1) (le_max_of_le_left hδ) hyinv η1 hη1pos
  refine ⟨k, hk, hk0, u, hu, ?_⟩
  have hk' : k ∈ S.PolydiscTateAlgebra ⊤ := OP_le_OP_of_le S le_top hk
  have hmk : S.mono 0 k ∈ S.A n ⊤ := mono_mem_A S (zero_mem _) hk'
  have hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := fun a ha => S.lat_mono hn (D.n0_T ha)
  have hcl : IsClosed ((⊤ : Subfield Cp) : Set Cp) := by
    rw [Subfield.coe_top]; exact isClosed_univ
  have hK := hkabs N ⊤ hcl le_top n hT
  have hu' : u ∈ S.A n ⊤ := S.levelAlgebra_mono_subfield n le_top hu
  have hg0 : 0 ≤ S.gauss k := MvPowerSeries.gaussNorm_nonneg _ _ _ fun a => norm_nonneg a
  have e2 : S.mono 0 k * x - u = S.mono 0 k * (x - y) + (S.mono 0 k * y - u) := by ring
  rw [e2]
  refine ((hsn N n hn).1 _ (mul_mem hmk hxy') _ (sub_mem (mul_mem hmk hy) hu')).trans (max_le ?_ ?_)
  · rw [hK.1 _ (hmk) _ hxy', hK.2.1 k hk']
    refine mul_le_mul_of_nonneg_left ?_ hg0
    exact hxy.trans (hη1η'.trans (le_max_right _ _))
  · refine hku.trans (mul_le_mul_of_nonneg_left ?_ hg0)
    refine max_le ?_ (hη1η'.trans (le_max_right _ _))
    rw [mul_max_of_nonneg _ _ hp2.le]
    exact max_le (le_max_left _ _) (hη1η.trans (le_max_right _ _))

theorem descendedComponentsBound_thm {S : W4Base p Cp G} {D : LeafData S} (hDesc : AxLemmaDescent D)
    (hDec : ComponentDecompositionBound S) (hR : FixedGaussFieldBound S) (hK : KummerSupNormMultiplicative S) (hfix : fixedFieldFinite S)
    (hsn : supNormProperties D) (hnf : componentNormalForm S) (hexp : gaussNormMulExpEq S) (hactT : galoisPreservesSmallSubgroup S)
    (hactPS : actionPreservesGaussNorm S) (hactFix : subgroupPreservesFixedAlgebra D) (hord : orderModSmallSubgroup S)
    (hlow : lowOrderMemLattice S) : DescendedComponentsBound D := by
  classical
  intro N H hH
  obtain ⟨hFcl, hF'le, hFfin⟩ := hfix H hH
  obtain ⟨ν0, cR, hRH⟩ := hR N H hH
  obtain ⟨CF0, hDecF⟩ := hDec N (S.fix H) hFcl hF'le hFfin
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpow : ∀ x y : ℝ, (p : ℝ) ^ x * (p : ℝ) ^ y = (p : ℝ) ^ (x + y) :=
    fun x y => (Real.rpow_add hp0 x y).symm
  set CF : ℝ := max CF0 1 with hCFdef
  have hCF1 : 1 ≤ CF := le_max_right _ _
  have hCF0 : 0 < CF := by linarith
  refine ⟨D.n0 + ν0, Nat.le_add_right _ _, CF, max 4 (cR + 4 + Real.logb p CF), ?_⟩
  intro b hb n hn x hx hx1 hσx
  have hb4 : 4 ≤ b := le_trans (le_max_left _ _) hb
  have hbR : cR + 4 + Real.logb p CF ≤ b := (le_max_right _ _).trans hb
  have hn0 : D.n0 ≤ n := le_trans (Nat.le_add_right _ _) hn
  have hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := fun a ha => S.lat_mono hn0 (D.n0_T ha)
  have hcl : IsClosed ((⊤ : Subfield Cp) : Set Cp) := by
    rw [Subfield.coe_top]; exact isClosed_univ
  have hKt := hK N ⊤ hcl le_top n hT
  set β : ℝ := (p : ℝ) ^ 2 * (p : ℝ) ^ (-b) with hβdef
  have hp2 : (p : ℝ) ^ 2 = (p : ℝ) ^ (2 : ℝ) := by norm_cast
  have hβe : β = (p : ℝ) ^ (2 + -b) := by rw [hβdef, hp2, hpow]
  have hβpos : 0 < β := by rw [hβe]; positivity
  have hβ2 : β ≤ (p : ℝ) ^ (-2 : ℝ) := by
    rw [hβe]; exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  have hβ1 : β ≤ 1 := hβ2.trans (Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by norm_num))
  have hpb : (p : ℝ) ^ (-b) ≤ β := by
    rw [hβe]; exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  have hRb : (p : ℝ) ^ cR * (CF * β) ≤ (p : ℝ) ^ (-2 : ℝ) := by
    have hCFe : CF = (p : ℝ) ^ (Real.logb p CF) := (Real.rpow_logb hp0 (ne_of_gt hp1) hCF0).symm
    rw [hCFe, hβe, hpow, hpow]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  obtain ⟨k, hk, hk0, u, hu, hku⟩ := hDesc N H hH n hn0 x hx hx1 ((p : ℝ) ^ (-b))
    (by positivity) hσx β hβpos
  rw [max_self] at hku
  have hgk := base_gauss_nonneg S k
  have hkt : k ∈ S.PolydiscTateAlgebra ⊤ := OP_le_OP_of_le S le_top hk
  set K0 := S.mono 0 k with hK0def
  have hK0F : K0 ∈ S.A n (S.fix H) := mono_mem_A S (zero_mem _) hk
  have hK0 : K0 ∈ S.A n ⊤ := S.levelAlgebra_mono_subfield n le_top hK0F
  have hut : u ∈ S.A n ⊤ := S.levelAlgebra_mono_subfield n le_top hu
  set err := K0 * x - u with herrdef
  have herr : err ∈ S.A n ⊤ := sub_mem (mul_mem hK0 hx) hut
  have hsnK0 : S.snorm K0 = S.gauss k := hKt.2.1 k hkt
  have hsnu : S.snorm u ≤ S.gauss k := by
    have : u = K0 * x - err := by rw [herrdef]; ring
    rw [this]
    refine (supNormProperties_sub_le hsn N hn0 (mul_mem hK0 hx) herr).trans (max_le ?_ ?_)
    · rw [hKt.1 _ hK0 _ hx, hsnK0]
      exact (mul_le_mul_of_nonneg_left hx1 hgk).trans (by rw [mul_one])
    · exact hku.trans ((mul_le_mul_of_nonneg_left hβ1 hgk).trans (by rw [mul_one]))
  obtain ⟨s, uc, hsu, hdist, hurep⟩ := hnf N (S.fix H) hFcl hF'le n hT u hu
  have hsn0 : ∀ z, 0 ≤ S.snorm z := fun z => AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S z
  have hhigh : ∀ a ∈ s, (p : ℚ_[p]) ^ (ν0 - 1) • a ∉ S.T →
      S.gauss (uc a) ≤ (p : ℝ) ^ cR * (CF * β) * S.gauss k := by
    intro a ha hha
    obtain ⟨ν, hν0, hνT, hνT'⟩ := hord N a ν0 hha
    refine hRH a ν hν0 hνT hνT' (uc a) (hsu a ha).2 k hk hk0 (CF * β) ?_
    intro σ hσH hσa
    set K1 := S.mono 0 (S.semilinearActPowerSeries σ k) with hyp195
    have hK1 : D.actA σ K0 = K1 := by rw [hK0def, D.actA_mono, map_zero]
    have hK1t : K1 ∈ S.A n ⊤ := hK1 ▸ (hsn N n hn0).2.2.2.2.2 K0 hK0 σ
    have hgσk : S.gauss (S.semilinearActPowerSeries σ k) = S.gauss k := hactPS.1 σ k hkt
    have hσkt : S.semilinearActPowerSeries σ k ∈ S.PolydiscTateAlgebra ⊤ := hactPS.2 σ ⊤ hcl (fun y _ => Subfield.mem_top _) k hkt
    have hsnK1 : S.snorm K1 = S.gauss k := by rw [hyp195, hKt.2.1 _ hσkt, hgσk]
    have hσu : D.actA σ u = ∑ b ∈ s, S.mono (S.act σ b) (S.semilinearActPowerSeries σ (uc b)) := by
      rw [hurep, map_sum]
      exact Finset.sum_congr rfl fun b _ => D.actA_mono σ b (uc b)
    have hwF : K0 * D.actA σ u - K1 * u ∈ S.A n (S.fix H) := by
      refine sub_mem (mul_mem hK0F (hactFix H σ hσH n u hu)) (mul_mem ?_ hu)
      rw [← hK1]; exact hactFix H σ hσH n K0 hK0F
    have hcomp : limitAlgebraClassComponent S a (K0 * D.actA σ u - K1 * u) =
        k * (S.semilinearActPowerSeries σ (uc a) * S.expLin (S.lin (S.act σ a - a))) - S.semilinearActPowerSeries σ k * uc a := by
      rw [← classComponentHom_apply, map_sub, classComponentHom_apply, classComponentHom_apply, hK0def, hyp195,
        limitAlgebraClassComponent_mul0, limitAlgebraClassComponent_mul0, hurep, limitAlgebraClassComponent_sum S hdist ha, ← hurep, hσu,
        ← classComponentHom_apply, map_sum]
      congr 2
      rw [Finset.sum_eq_single a]
      · rw [classComponentHom_apply, limitAlgebraClassComponent_mono]
        split_ifs with h0
        · rfl
        · exact absurd (AddSubgroup.subset_closure hσa) h0
      · intro c hc hca
        rw [classComponentHom_apply, limitAlgebraClassComponent_mono]
        split_ifs with hc'
        swap; · rfl
        exfalso
        apply hca
        refine hdist c hc a ha ?_
        have h1 : S.act σ (c - a) ∈ AddSubgroup.closure S.T := by
          have : S.act σ (c - a) = (S.act σ c - a) - (S.act σ a - a) := by rw [map_sub]; abel
          rw [this]; exact sub_mem hc' (AddSubgroup.subset_closure hσa)
        have h2 := hactT σ⁻¹ _ h1
        have h3 : S.act σ⁻¹ (S.act σ (c - a)) = c - a := by
          rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
        rwa [h3] at h2
      · intro h; exact absurd ha h
    have hσx' : D.actA σ x ∈ S.A n ⊤ := (hsn N n hn0).2.2.2.2.2 x hx σ
    have hσerr : D.actA σ err ∈ S.A n ⊤ := (hsn N n hn0).2.2.2.2.2 err herr σ
    have hweq : K0 * D.actA σ u - K1 * u =
        K0 * (K1 * (D.actA σ x - x)) - K0 * D.actA σ err + K1 * err := by
      have : u = K0 * x - err := by rw [herrdef]; ring
      rw [this, map_sub, map_mul, hK1]; ring
    have hsnerr : S.snorm err ≤ S.gauss k * β := hku
    have hw : S.snorm (K0 * D.actA σ u - K1 * u) ≤ S.gauss k * S.gauss k * β := by
      rw [hweq]
      have m1 : K0 * (K1 * (D.actA σ x - x)) ∈ S.A n ⊤ :=
        mul_mem hK0 (mul_mem hK1t (sub_mem hσx' hx))
      have m2 : K0 * D.actA σ err ∈ S.A n ⊤ := mul_mem hK0 hσerr
      have m3 : K1 * err ∈ S.A n ⊤ := mul_mem hK1t herr
      refine ((hsn N n hn0).1 _ (sub_mem m1 m2) _ m3).trans (max_le ?_ ?_)
      · refine (supNormProperties_sub_le hsn N hn0 m1 m2).trans (max_le ?_ ?_)
        · rw [hKt.1 _ hK0 _ (mul_mem hK1t (sub_mem hσx' hx)), hKt.1 _ hK1t _ (sub_mem hσx' hx),
            hsnK0, hsnK1, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left ((hσx σ hσH).trans hpb) (mul_nonneg hgk hgk)
        · rw [hKt.1 _ hK0 _ hσerr, hsnK0, (hsn N n hn0).2.2.2.1 err herr σ, mul_assoc]
          exact mul_le_mul_of_nonneg_left hsnerr hgk
      · rw [hKt.1 _ hK1t _ herr, hsnK1, mul_assoc]
        exact mul_le_mul_of_nonneg_left hsnerr hgk
    have hdc := gauss_classComponent_le_mul_snorm N hnf hexp hFcl hF'le hT (hDecF n hT) hwF a
    rw [hcomp] at hdc
    have heq : S.semilinearActPowerSeries σ (uc a) * S.expLin (S.lin (S.act σ a - a)) * k - uc a * S.semilinearActPowerSeries σ k =
        k * (S.semilinearActPowerSeries σ (uc a) * S.expLin (S.lin (S.act σ a - a))) - S.semilinearActPowerSeries σ k * uc a := by ring
    rw [heq, hgσk]
    calc _ ≤ max CF0 0 * S.snorm (K0 * D.actA σ u - K1 * u) := hdc
      _ ≤ CF * (S.gauss k * S.gauss k * β) :=
          mul_le_mul (max_le_max le_rfl zero_le_one) hw (hsn0 _) hCF0.le
      _ = CF * β * S.gauss k * S.gauss k := by ring
  set sl := s.filter (fun a => (p : ℚ_[p]) ^ (ν0 - 1) • a ∈ S.T) with hsl
  set sh := s.filter (fun a => ¬ (p : ℚ_[p]) ^ (ν0 - 1) • a ∈ S.T) with hsh
  have hsplit : u = ∑ a ∈ sl, S.mono a (uc a) + ∑ a ∈ sh, S.mono a (uc a) := by
    rw [hurep, hsl, hsh, Finset.sum_filter_add_sum_filter_not]
  have hshm : ∑ a ∈ sh, S.mono a (uc a) ∈ S.A n ⊤ :=
    sum_mono_mem_A S sh uc fun a ha =>
      ⟨(hsu a (Finset.mem_filter.mp ha).1).1, OP_le_OP_of_le S le_top (hsu a (Finset.mem_filter.mp ha).1).2⟩
  refine ⟨k, hk, hk0, ∑ a ∈ sl, S.mono a (uc a), ?_, ?_, ?_⟩
  · exact sum_mono_mem_A S sl uc fun a ha =>
      ⟨hlow D.n0 ν0 a D.n0_T (Finset.mem_filter.mp ha).2,
        OP_le_OP_of_le S le_top (hsu a (Finset.mem_filter.mp ha).1).2⟩
  · have e : K0 * x - ∑ a ∈ sl, S.mono a (uc a) = err + ∑ a ∈ sh, S.mono a (uc a) := by
      rw [herrdef, hsplit]; ring
    rw [e]
    refine ((hsn N n hn0).1 _ herr _ hshm).trans (max_le ?_ ?_)
    · exact hku.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hβ2 hgk)
    · have hM : 0 ≤ (p : ℝ) ^ cR * (CF * β) * S.gauss k := by positivity
      refine ((hsn N n hn0).2.2.2.2.1 sh uc
        (fun a ha => OP_le_OP_of_le S le_top (hsu a (Finset.mem_filter.mp ha).1).2) _ hM
        (fun a ha => hhigh a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)).trans ?_
      exact mul_le_mul_of_nonneg_right hRb hgk
  · have hM : 0 ≤ CF * S.gauss k := by positivity
    refine (hsn N n hn0).2.2.2.2.1 sl uc
      (fun a ha => OP_le_OP_of_le S le_top (hsu a (Finset.mem_filter.mp ha).1).2) _ hM ?_
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).1
    have h1 := hDecF n hT s uc hsu hdist a ha'
    rw [← hurep] at h1
    calc S.gauss (uc a) ≤ CF0 * S.snorm u := h1
      _ ≤ CF * S.snorm u := mul_le_mul_of_nonneg_right (le_max_left _ _) (hsn0 u)
      _ ≤ CF * S.gauss k := mul_le_mul_of_nonneg_left hsnu hCF0.le

theorem almostInvariantApproximation_of_bounds (S : W4Base p Cp G) (N : W4Norm S) (D : LeafData S)
    (exists_pow_mul_mem₂ : ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantPowerScaling D H) (hsn : supNormProperties D)
    (hkum : KummerSupNormMultiplicative S) (hcomp : DescendedComponentsBound D) (htay : taylorSeriesLimitBound D) :
    ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation D H := by
  intro H hH ε hε
  obtain ⟨m2, hm2, CF, b0, hcomp'⟩ := hcomp N H hH
  set b : ℕ := ⌈b0⌉₊ with hbdef
  have hb : b0 ≤ (b : ℝ) := Nat.le_ceil b0
  obtain ⟨e, he⟩ := exists_pow_mul_mem₂ H hH ε hε (b : ℝ)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpe : (0 : ℝ) < ((p ^ e : ℕ) : ℝ)⁻¹ := by
    have : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos e
    positivity
  refine ⟨((p : ℝ)⁻¹) ^ (((p ^ e : ℕ) : ℝ)⁻¹), ?_, ?_⟩
  · exact Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1) hpe
  intro κ hκ hκ1 f ⟨f0, hf0⟩ hinv I hI
  obtain ⟨c, hc1, hc2, g, hg, hginv⟩ := he κ hκ hκ1 f f0 hf0 hinv
  have key : ∀ n (hn : D.n0 ≤ n), m2 ≤ n → ∃ k ∈ S.PolydiscTateAlgebra ⊤, k ≠ 0 ∧ ∃ u3 ∈ S.A m2 ⊤,
      S.snorm (S.mono 0 k * (D.j n hn g : S.Ainf) - u3) ≤ (p : ℝ) ^ (-2 : ℝ) * S.gauss k ∧
      S.snorm u3 ≤ CF * S.gauss k := by
    intro n hn hmn
    have hx : (D.j n hn g : S.Ainf) ∈ S.A n ⊤ := (D.j n hn g).2
    have hx1 : S.snorm (D.j n hn g : S.Ainf) ≤ 1 := D.j_norm n hn g
    have hσ : ∀ σ ∈ H, S.snorm (D.actA σ (D.j n hn g : S.Ainf) - (D.j n hn g : S.Ainf)) ≤
        (p : ℝ) ^ (-(b : ℝ)) := by
      intro σ hσH
      rw [D.j_equiv n hn σ g]
      obtain ⟨h, hh⟩ := exists_eq_C_prime_pow_mul S b (D.actR σ g - g) (by
        intro I'
        have := hginv σ hσH I'
        simpa using this)
      have hj := D.j_lin n hn ((p : Cp) ^ b) h (D.actR σ g - g)
        (by rw [norm_prime_pow_eq_rpow_neg S b]; exact Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by simp)) hh
      have hsub : (D.j n hn (D.actR σ g) : S.Ainf) - (D.j n hn g : S.Ainf) =
          (D.j n hn (D.actR σ g - g) : S.Ainf) := by
        rw [map_sub]; rfl
      rw [hsub, hj, ((hsn N n hn).2.2.1 _ (D.j n hn h).2 _), norm_prime_pow_eq_rpow_neg S b]
      have := D.j_norm n hn h
      have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (-(b : ℝ)) := by positivity
      calc (p : ℝ) ^ (-(b : ℝ)) * S.snorm (D.j n hn h : S.Ainf) ≤ (p : ℝ) ^ (-(b : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left this h0
        _ = _ := mul_one _
    obtain ⟨k, hk, hk0, u3, hu3, h1, h2⟩ := hcomp' b hb n (le_trans le_rfl hmn) _ hx hx1 hσ
    exact ⟨k, OP_le_OP_top S _ hk, hk0, u3, hu3, h1, h2⟩
  have hT := htay N hkum hsn e c hc1 hc2 f0 g hg m2 hm2 CF m2 key I hI
  have hf : coeff I (f : MvPowerSeries (Fin S.g) Cp) = κ * coeff I (f0 : MvPowerSeries (Fin S.g) Cp) := by
    rw [hf0, coeff_C_mul]
  rw [hf, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have ht0 : 0 ≤ ‖coeff I (f0 : MvPowerSeries (Fin S.g) Cp)‖ := norm_nonneg _
  have hne : (p ^ e : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  calc ‖coeff I (f0 : MvPowerSeries (Fin S.g) Cp)‖
      = (‖coeff I (f0 : MvPowerSeries (Fin S.g) Cp)‖ ^ (p ^ e : ℕ)) ^ (((p ^ e : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast ht0 hne).symm
    _ ≤ ((p : ℝ)⁻¹) ^ (((p ^ e : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hT) hpe.le

theorem almostInvariantApproximation_of_tateBound {S : W4Base p Cp G} (N : W4Norm S) (D : LeafData S)
    (hT : latticeTateCondition S) (hDec : ComponentDecompositionBound S) :
    ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation D H := by
  have hsn := supNormProperties_thm D
  have apply_eq_root_pow_mul : kummerExtensionStructure S := AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.Kum_thm S
  have hKA : KummerSupNormMultiplicative S := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S
  have hR : FixedGaussFieldBound S := fixedGaussFieldBound_thm S hT
  have hfix := fixedFieldFinite_thm S
  have hDesc : AxLemmaDescent D := axLemmaDescent_of_thm S D apply_eq_root_pow_mul hKA hsn hfix (algebraicCoeffDensity_thm S)
    (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxStep.axLemmaFiniteGaloisStep_thm D)
  have hComp : DescendedComponentsBound D := descendedComponentsBound_thm hDesc hDec hR hKA hfix hsn (componentNormalForm_thm S)
    (gaussNormMulExpEq_thm S) (galoisPreservesSmallSubgroup_thm S) (actionPreservesGaussNorm_thm S) (subgroupPreservesFixedAlgebra_thm S D)
    (orderModSmallSubgroup_thm S) (lowOrderMemLattice_thm S)
  exact almostInvariantApproximation_of_bounds S N D (fun H _ => almostInvariantPowerScaling_thm D H) hsn hKA hComp (taylorSeriesLimitBound_thm D)

theorem almostInvariantApproximation_of_smallTranslation (hF2 : AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt.smallTranslationPreservesNorm) {S : W4Base p Cp G} (N : W4Norm S)
    (D : LeafData S) (hT : latticeTateCondition S) : ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation D H :=
  almostInvariantApproximation_of_tateBound N D hT (componentDecompositionBound_of S (groupRingComponentBound_thm S hF2))

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A
