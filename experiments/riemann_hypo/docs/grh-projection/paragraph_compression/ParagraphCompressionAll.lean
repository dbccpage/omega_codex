import DualAccountAmplification
import SeesawEndgameCompression
import CongruenceProgressionCompression

set_option autoImplicit false

namespace GRH.ParagraphCompressionAll

/-!
# Unified Barrel Module for the GRH Paragraph Compression Study

Imports all three hermetic Core Lean 4.33.0 modules (`DualAccountAmplification`,
`SeesawEndgameCompression`, `CongruenceProgressionCompression`) with zero namespace collisions
across `GRHCompression`, `GRH.SeesawEndgame`, and `GRH.CongruenceProgression`, and exports
unified synthesis theorems tying together:
1. Target 1 Route 1A (`0 ≤ D.dirCost`, `0 ≤ D.mainHeight`, direct `star_inequality` elimination
   without `abs_mainHeight_add_remainder_le` or `have crude`),
2. Target 1 Route 1B obstructions (`IsSpread` hyperplane rank saturation `d - 1 < d`, `IndexLe`
   column-translate budget overflow, and `5^(n+1)` uncoupled quotient-shear divisibility),
3. Target 2 conditional congruence-progression bridge (`odd_power_parity_filter`, `M ≥ 1` Mellin
   support & kernel positivity, global `IsPolar` simple-pole algebra, and `ZeroFreeTwist`-free
   strip zero exclusion),
4. Target 2 four structural obstructions (off-line zero growth witness, conductor-dividing-`M`
   collapse & Shimura-Taniyama ordinary slope `{0, 1}`, fixed-`d0` congruence failure, and
   dyadic sign reversal / scale threshold cardinality / finite-`d` negative twist poles).
-/

/-- Unified synthesis theorem across Target 1 (Route 1A & Route 1B obstructions) and Target 2
(conditional congruence-progression bridge & four structural obstructions). -/
theorem grh_paragraph_compression_master_synthesis
    (D : GRH.SeesawEndgame.AdmissibleEndgameData)
    (S : GRH.CongruenceProgression.DyadicMeanSpec) :
    -- Target 1 Route 1A: unconditional `0 ≤ dirCost` and `0 ≤ mainHeight` on `AdmissibleEndgameData`
    (0 ≤ D.dirCost ∧ 0 ≤ D.mainHeight) ∧
    -- Target 1 Route 1B: `IsSpread` hyperplane saturation (`d - 1 < d`) and `5^(n+1)` shear loss
    (∀ (d : Nat) (hd : 2 ≤ d),
      ¬ GRH.SeesawEndgame.inSpan (GRH.SeesawEndgame.hyperplaneGen d)
          (GRH.SeesawEndgame.basisVec d
            ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hd) (by decide)⟩)) ∧
    (∀ n : Nat, ∃ u h : Int,
      GRHCompression.henselParam n = 5 * u + 2 ∧
      GRHCompression.visibleGram (GRHCompression.henselParam n) =
        GRHCompression.fivePow (n + 1) * h) ∧
    -- Target 2 Conditional Bridge: positive dyadic kernel & `ZeroFreeTwist`-free zero exclusion
    (0 < S.kernelVal ∧
      (S.residueAtRho = 0 → ∀ χ : Fin S.phiM, S.untwistedOrd χ = 0)) ∧
    -- Target 2 Obstructions 1-4:
    -- (1) Off-line zero growth witness & distinct conditional vs CM terms;
    -- (2) Conductor-dividing-M localAsk vanishing & Shimura-Taniyama slope ≠ 1/2 at split primes;
    -- (3) Fixed-d0 congruence failure `¬ (18480 * d0 ∣ 2 * (d0 + 1))`;
    -- (4) One-sided dyadic sign reversal, threshold cardinality shortfall, & negative twist poles.
    (GRH.CongruenceProgression.conditionalBridgeTerms ≠
        GRH.CongruenceProgression.cmSupersingularProducerTerms ∧
      (∀ (phiM : Nat) (K_rho0 : Rat) (ordE : Fin phiM → Nat) (χ0 : Fin phiM),
        0 < phiM → 0 < K_rho0 → 1 ≤ ordE χ0 →
          0 < (K_rho0 / (phiM : Rat)) *
            GRH.CongruenceProgression.finSum (fun χ : Fin phiM => (ordE χ : Rat))) ∧
      (∀ (M : Nat) (χ_K : Nat → Int) (p k : Nat),
        1 ≤ M →
        (∀ a b : Nat, a % M = b % M → χ_K a = χ_K b) →
        χ_K 1 = 1 →
        (∀ a b : Nat, χ_K (a * b) = χ_K a * χ_K b) →
        (χ_K p = 1 ∨ χ_K p = -1) →
        (p ^ (2 * k + 1)) % M = 1 % M →
          1 - χ_K p = 0) ∧
      (∀ (gOrder : Nat), 0 < gOrder → ∀ (Phi D_v : Fin gOrder → Bool),
        (GRH.CongruenceProgression.finCard D_v = 1 →
          GRH.CongruenceProgression.shimuraTaniyamaSlope Phi D_v ≠ (1 : Rat) / 2) ∧
        (GRH.CongruenceProgression.shimuraTaniyamaSlope Phi D_v = (1 : Rat) / 2 →
          2 ≤ GRH.CongruenceProgression.finCard D_v)) ∧
      (∀ d0 : Nat, 2 ≤ d0 → ¬ (18480 * d0 ∣ 2 * (d0 + 1))) ∧
      (GRH.CongruenceProgression.signReversalB 1 <
        GRH.CongruenceProgression.signReversalR 1 -
          GRH.CongruenceProgression.signReversalR (2 * 1)) ∧
      (∀ (p_units m : Nat), 2 ≤ p_units → m < p_units →
        ∀ (sample : Fin m → Fin p_units),
          ∃ u : Fin p_units, ∀ i : Fin m, sample i ≠ u) ∧
      (∀ (R_count : Nat) (twistOrd : Fin R_count → Nat),
        1 ≤ R_count → (∃ r0 : Fin R_count, 1 ≤ twistOrd r0) →
          ((0 : Nat) : Rat) - (GRH.CongruenceProgression.finNatSum twistOrd : Rat) / (R_count : Rat) < 0)) := by
  refine ⟨⟨GRH.SeesawEndgame.dirCost_nonneg D, GRH.SeesawEndgame.mainHeight_nonneg D⟩,
    ?_, GRHCompression.uncoupled_quotient_shear_divisibility,
    ⟨S.kernelVal_pos, S.untwistedOrd_eq_zero_of_residue_zero⟩,
    ⟨GRH.CongruenceProgression.conditional_vs_cm_terms_distinct,
      ?_, ?_, ?_,
      GRH.CongruenceProgression.fixed_cm_prime_congruence_obstruction,
      GRH.CongruenceProgression.dyadic_sign_reversal_counterexample.2.2.1,
      ?_, ?_⟩⟩
  · intro d hd
    have hEta : (1 : Rat) / (2 * (d : Rat)) ≤ (1 : Rat) / (2 * (d : Rat)) := Rat.le_refl
    exact (GRH.SeesawEndgame.isSpread_hyperplane_countermodel d hd _ hEta).2.2.1
  · intro phiM K_rho0 ordE χ0 hPhi hK hOrd
    exact (GRH.CongruenceProgression.offline_zero_violates_dyadicMeanBound
      phiM hPhi K_rho0 hK ordE χ0 hOrd).2.1
  · intro M χ_K p k hM hPer hOne hMul hQuad hCongr
    exact (GRH.CongruenceProgression.conductor_dvd_modulus_kills_localAsk
      M hM χ_K hPer hOne hMul p k hQuad hCongr).2.1
  · intro gOrder hg Phi D_v
    have hST := GRH.CongruenceProgression.shimura_taniyama_ordinary_of_split gOrder hg Phi D_v
    exact ⟨fun h1 => (hST.1 h1).2, hST.2⟩
  · intro p_units m hp hm sample
    rcases GRH.CongruenceProgression.threshold_cardinality_shortfall p_units m hp hm sample with
      ⟨u, _, hu, _⟩
    exact ⟨u, hu⟩
  · intro R_count twistOrd hR hEx
    exact (GRH.CongruenceProgression.finite_twist_average_negative_pole
      R_count hR 0 rfl twistOrd).1 hEx

/-- Concrete inhabited cross-module check instantiating `exampleAdmissibleEndgameData`,
`exampleDyadicMeanSpec`, and `dirichletCharsMod24` simultaneously. -/
theorem paragraph_compression_concrete_witnesses :
    0 ≤ GRH.SeesawEndgame.exampleAdmissibleEndgameData.mainHeight ∧
    0 < GRH.CongruenceProgression.exampleDyadicMeanSpec.kernelVal ∧
    (GRH.CongruenceProgression.finSum fun c =>
        GRH.CongruenceProgression.parityFilteredCoeff
          (GRH.CongruenceProgression.dirichletCharsMod24.chars c) 73 1) / (8 : Rat) = 1 :=
  ⟨GRH.SeesawEndgame.mainHeight_nonneg GRH.SeesawEndgame.exampleAdmissibleEndgameData,
    GRH.CongruenceProgression.exampleDyadicMeanSpec.kernelVal_pos,
    GRH.CongruenceProgression.mod24_parity_orthogonality_examples.2.2⟩

#print axioms grh_paragraph_compression_master_synthesis
#print axioms paragraph_compression_concrete_witnesses

end GRH.ParagraphCompressionAll
