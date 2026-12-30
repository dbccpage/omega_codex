import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Assembly.InverseMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.PolynomialReduction

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {hgh : S.g = S.h}

theorem int_tate {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : S.integralPowerSeries) :
    (f : S.PS) ∈ tateAlgebraEqualRadius Cp S.g r ∧ polyradiusGaussNorm (fun _ : Fin S.g => r) (f : S.PS) ≤ 1 :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.bounded_mem (fun _ => ⟨hr0, hr1⟩) (fun t => f.2 t)

theorem tendsto_radiusShiftDown (c : ℕ) : Tendsto (radiusShiftDown (p := p) c) atTop (𝓝 1) :=
  (tendsto_levelRadius_one p).comp (tendsto_sub_atTop_nat c)

theorem mulGroupLeafExists_of_level_statements (hd : S.d = 0) (hN : W4Norm S) (hsd : S.sDom)
    (PM : linearFormMatrixIsUnit S hgh) (Pua : binomialUnitLaws S hgh) (Pds : invariantDerivationLaws S hgh) (Pact : seriesActionLaws S hgh)
    (PDe : groupLawTaylorExists S hgh) (Pk : restrictionIdentities S hgh) (Pkinj : restrictionInjective S hgh)
    (Pshift : admissibleShiftExists S hgh) (RestrictionNormBounded : restrictionSpectralBound S hgh) (Pjt : restrictionBoundedLift S hgh)
    (PdAmem : derivationPreservesLevel S) (Ptau : levelTaylorMapsExist S hgh) (PdA : derivationLevelBound S hgh) :
    mulGroupLeafExists S := by
  obtain ⟨c, n0, hOK⟩ := Pshift hd hN
  obtain ⟨⟨A, hAspec, hAlaws⟩, hactX, hactsubst, hdsequiv, hppact, hactua, -⟩ := Pact hd
  obtain ⟨De, hDelaws, hDecoeff, hDeinv, hDeua⟩ := PDe hd
  obtain ⟨tau, htmem, htconst, htbound, htk, hti⟩ := Ptau hd hN hsd c n0 hOK
  obtain ⟨huaint, huaconst, huazero, huaadd, huapp, hdsua, huae⟩ := Pua hd
  obtain ⟨hcs, hgcint, hdseq, hdsX, hdpp, hsFmem, huFmem, hsF0, huF0, hdssF, hdsuF, hlin⟩ := Pds hd
  have hk := Pk hd
  have hT : ∀ n, n0 ≤ n → S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := fun n hn =>
    hOK.2.2.2.trans (fun a ha => S.lat_mono hn ha)
  have hrho0 : ∀ n, 0 < radiusShiftUp (p := p) c n := fun n => levelRadius_pos₄ p _
  have hrho1 : ∀ n, radiusShiftUp (p := p) c n < 1 := fun n => (levelRadius_bounds Fact.out _).2
  have hjt : ∀ n, n0 ≤ n → ∀ f ∈ tateAlgebraEqualRadius Cp S.g (radiusShiftUp (p := p) c n),
      ainfExpMapScaledInv S hgh n f ∈ S.A n ⊤ ∧ ainfExpMapScaled S hgh n (ainfExpMapScaledInv S hgh n f) = f ∧
      S.snorm (ainfExpMapScaledInv S hgh n f) ≤ polyradiusGaussNorm (fun _ : Fin S.g => radiusShiftUp (p := p) c n) f := by
    intro n hn f hf
    obtain ⟨x, hx, hkx, hsx⟩ := Pjt hd hN hsd c n0 hOK n hn f hf
    have he := ainfExpMapScaledInv_eq_of_eq Pk Pkinj hd hN (hT n hn) hx f hkx
    rw [he]
    exact ⟨hx, hkx, hsx⟩
  have hjtk : ∀ n, n0 ≤ n → ∀ x ∈ S.A n ⊤, ∀ f, ainfExpMapScaled S hgh n x = f → ainfExpMapScaledInv S hgh n f = x :=
    fun n hn x hx f hf => ainfExpMapScaledInv_eq_of_eq Pk Pkinj hd hN (hT n hn) hx f hf
  have hintT : ∀ n (f : S.integralPowerSeries), (f : S.PS) ∈ tateAlgebraEqualRadius Cp S.g (radiusShiftUp (p := p) c n) :=
    fun n f => (int_tate (hrho0 n) (hrho1 n) f).1
  let j : (n : ℕ) → n0 ≤ n → (S.integralPowerSeries →+* S.A n ⊤) := fun n hn =>
    { toFun := fun f => ⟨ainfExpMapScaledInv S hgh n f, (hjt n hn f (hintT n f)).1⟩
      map_one' := by
        apply Subtype.ext
        show ainfExpMapScaledInv S hgh n ((1 : S.integralPowerSeries) : S.PS) = 1
        refine hjtk n hn 1 (Subring.one_mem _) _ ?_
        rw [Subring.coe_one, ← map_one (C (R := Cp) (σ := Fin S.g)), ← (hk n).2.2.1 1]
        congr 1
      map_mul' := fun f g => by
        apply Subtype.ext
        show ainfExpMapScaledInv S hgh n ((f * g : S.integralPowerSeries) : S.PS) =
          ainfExpMapScaledInv S hgh n (f : S.PS) * ainfExpMapScaledInv S hgh n (g : S.PS)
        refine hjtk n hn _ (Subring.mul_mem _ (hjt n hn f (hintT n f)).1 (hjt n hn g (hintT n g)).1) _ ?_
        rw [(hk n).2.1, (hjt n hn f (hintT n f)).2.1, (hjt n hn g (hintT n g)).2.1, Subring.coe_mul]
      map_zero' := by
        apply Subtype.ext
        show ainfExpMapScaledInv S hgh n ((0 : S.integralPowerSeries) : S.PS) = 0
        refine hjtk n hn 0 (Subring.zero_mem _) _ ?_
        rw [ainfExpMapScaled_zero Pk hd, Subring.coe_zero]
      map_add' := fun f g => by
        apply Subtype.ext
        show ainfExpMapScaledInv S hgh n ((f + g : S.integralPowerSeries) : S.PS) =
          ainfExpMapScaledInv S hgh n (f : S.PS) + ainfExpMapScaledInv S hgh n (g : S.PS)
        refine hjtk n hn _ (Subring.add_mem _ (hjt n hn f (hintT n f)).1 (hjt n hn g (hintT n g)).1) _ ?_
        rw [(hk n).1, (hjt n hn f (hintT n f)).2.1, (hjt n hn g (hintT n g)).2.1, Subring.coe_add] }
  have hj : ∀ n (hn : n0 ≤ n) (f : S.integralPowerSeries), (j n hn f : S.Ainf) = ainfExpMapScaledInv S hgh n (f : S.PS) :=
    fun _ _ _ => rfl
  have hrk0 : ∀ n, 0 < radiusShiftDown (p := p) c n := fun n => levelRadius_pos₄ p _
  have hjtmem : ∀ n (hn : n0 ≤ n) (f : S.integralPowerSeries), ainfExpMapScaledInv S hgh n (f : S.PS) ∈ S.A n ⊤ :=
    fun n hn f => (hjt n hn f (hintT n f)).1
  have hjtkf : ∀ n (hn : n0 ≤ n) (f : S.integralPowerSeries), ainfExpMapScaled S hgh n (ainfExpMapScaledInv S hgh n (f : S.PS)) = f :=
    fun n hn f => (hjt n hn f (hintT n f)).2.1
  let L : LeafData S :=
    { n0 := n0
      n0_T := hOK.2.2.2
      actR := A
      actR_semi := hAlaws.hsemi
      actR_X := hAlaws.hX
      action_preserves_scalarMultiples := hAlaws.hka
      De := De
      TaylorExpansion_constantCoeff := hDelaws.hzero
      TaylorExpansion_coeff := hDelaws.hcoeff
      TaylorExpansion_linear := hDelaws.hlin
      pp := multiplicativePSeries S
      leafSeriesIntegral := multiplicativePSeries_int S
      leafSeriesConstantCoeff := multiplicativePSeries_const S
      linearity_property := multiplicativePSeries_lin S
      actA := ainfAction S
      actA_mono := ainfAction_mono₂ S
      ev := ainfConstantTermEval S
      ev_mono := constantEval_mono S
      j := j
      j_equiv := fun n hn σ f => by
        show ainfAction S σ (ainfExpMapScaledInv S hgh n (f : S.PS)) = ainfExpMapScaledInv S hgh n ((A σ f : S.integralPowerSeries) : S.PS)
        symm
        refine hjtk n hn _ (actA_mem S σ (hjtmem n hn f)) _ ?_
        rw [(hk n).2.2.2.2.2.2.2.2, hjtkf n hn f, hAspec]
      j_lin := fun n hn c' f g hc hg => by
        show ainfExpMapScaledInv S hgh n (g : S.PS) = S.mono 0 (C c') * ainfExpMapScaledInv S hgh n (f : S.PS)
        refine hjtk n hn _ (Subring.mul_mem _ (monoC_mem S n c') (hjtmem n hn f)) _ ?_
        rw [(hk n).2.1, (hk n).2.2.1, hjtkf n hn f, hg]
      j_norm := fun n hn f => by
        show S.snorm (ainfExpMapScaledInv S hgh n (f : S.PS)) ≤ 1
        exact (hjt n hn f (hintT n f)).2.2.trans (int_tate (hrho0 n) (hrho1 n) f).2
      j_ev := fun n hn f => by
        show ainfConstantTermEval S (ainfExpMapScaledInv S hgh n (f : S.PS)) = _
        rw [← (hk n).2.2.2.2.2.2.2.1, hjtkf n hn f]
      ev_le := fun n _ x hx => norm_constantEval_le_snorm S n x hx
      r := radiusShiftDown (p := p) c
      r_pos := hrk0
      r_tend := tendsto_radiusShiftDown c
      tau := tau
      tau_mem := htmem
      tau_const := htconst
      tau_bound := htbound
      tau_j := fun n hn f => by
        ext I : 1
        rw [coeff_map]
        show _ = ainfExpMapScaledInv S hgh n ((coeff I (De f) : S.integralPowerSeries) : S.PS)
        symm
        refine hjtk n hn _ (htmem n hn _ I) _ ?_
        rw [htk, hDecoeff]
        congr 1
        exact hjtkf n hn f
      tau_i := hti }
  have hLn0 : L.n0 = n0 := rfl
  let Y : leafFunctionData S L :=
    { gc := multLeafNormalizedCoeff S hgh
      gc_int := hgcint
      cs := multLeafMaxCoeff S hgh
      cs_ne := hcs
      ds := multLeafDerivation S hgh
      derivationEq := hdseq
      dprime_invariant := hDeinv
      dprime_mulP_pullback := hdpp
      act := multLeafAct S hgh
      act_int := fun σ f => (hAspec σ f).symm
      act_subst := hactsubst
      leafDeriv_equivariant := hdsequiv
      ua := multLeafGroupElement S hgh
      unit_integral := huaint
      unit_constantCoeff := huaconst
      unit_zero₂ := huazero
      unit_add₂ := huaadd
      unit_character := hDeua
      unit_subst_mulP := huapp
      mulP_act := hppact
      leafDeriv_unit := hdsua
      act_unit₂ := hactua
      sF := multLeafZerothCoord S hgh
      uF := multLeafSuccCoord S hgh
      leafCoord_mem := hsFmem
      leafFunctionMem := huFmem
      leafCoord_constantCoeff := hsF0
      transverseCoord_constantCoeff := huF0
      leafDeriv_leafCoord := hdssF
      leafDeriv_transverseCoord := hdsuF
      lin_basis := hlin
      rho := radiusShiftUp (p := p) c
      rho_mem := fun n => levelRadius_mem_admissibleNormRadii p S.norm_p _
      jt := ainfExpMapScaledInv S hgh
      levelRestriction_mem₂ := fun n hn f hf => (hjt n hn f hf).1
      jt_add := fun n hn f hf f' hf' => by
        refine hjtk n hn _ (Subring.add_mem _ (hjt n hn f hf).1 (hjt n hn f' hf').1) _ ?_
        rw [(hk n).1, (hjt n hn f hf).2.1, (hjt n hn f' hf').2.1]
      jt_mul := fun n hn f hf f' hf' => by
        refine hjtk n hn _ (Subring.mul_mem _ (hjt n hn f hf).1 (hjt n hn f' hf').1) _ ?_
        rw [(hk n).2.1, (hjt n hn f hf).2.1, (hjt n hn f' hf').2.1]
      jt_C := fun n hn c' => hjtk n hn _ (monoC_mem S n c') _ ((hk n).2.2.1 c')
      levelRestriction_integral := fun n hn f => (hj n hn f).symm
      levelRestriction_unit := fun n hn a ha => by
        refine hjtk n hn _ ?_ _ ((hk n).2.2.2.2.2.1 a ha)
        refine mono_mem_A_of_mem_lat S ?_ (Subring.one_mem _)
        intro i
        have hai : ‖a i‖ ≤ 1 := by simpa using ha i
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
        calc (p : ℝ) ^ n * ‖a i‖ ≤ (p : ℝ) ^ n * 1 :=
              mul_le_mul_of_nonneg_left hai (pow_nonneg (Nat.cast_nonneg _) _)
          _ = (p : ℝ) ^ n := mul_one _
      levelRestriction_leafCoord := fun n hn => hjtk n hn _ (mono_mem_A_of_mem_lat S (S.lat n).zero_mem
        (Subring.mul_mem _ (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.C_mem_restricted_top S _) (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.X_mem_OP_top S _))) _ ((hk n).2.2.2.2.2.2.1 0)
      levelRestriction_transverseCoord := fun n hn l => hjtk n hn _ (mono_mem_A_of_mem_lat S (S.lat n).zero_mem
        (Subring.mul_mem _ (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.C_mem_restricted_top S _) (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.X_mem_OP_top S _))) _ ((hk n).2.2.2.2.2.2.1 l.succ)
      levelRestriction_mulP := fun n hn f hf => by
        refine hjtk (n + 1) (hn.trans (Nat.le_succ n)) _ (S.A_mono (Nat.le_succ n) ⊤ (hjt n hn f hf).1) _ ?_
        rw [(hk n).2.2.2.1, (hjt n hn f hf).2.1]
      levelRestriction_norm := fun n hn f hf => (hjt n hn f hf).2.2
      jt_act := fun n hn σ f hf => by
        symm
        refine hjtk n hn _ (actA_mem S σ (hjt n hn f hf).1) _ ?_
        rw [(hk n).2.2.2.2.2.2.2.2, (hjt n hn f hf).2.1]
      dA := ainfDerivation S
      levelDeriv_monomial := ainfDerivation_mono S
      levelRestriction_leafDeriv := fun n hn f hf => by
        refine hjtk n hn _ (PdAmem n _ (hjt n hn f hf).1) _ ?_
        rw [(hk n).2.2.2.2.1, (hjt n hn f hf).2.1]
      rk := radiusShiftDown (p := p) c
      rk_mem := fun n => levelRadius_mem_admissibleNormRadii p S.norm_p _
      rk_tend := tendsto_radiusShiftDown c
      k := ainfExpMapScaled S hgh
      k_mem := fun n hn x hx => (RestrictionNormBounded hd hN hsd c n0 hOK n hn x hx).1
      k_add := fun n _ x _ y _ => (hk n).1 x y
      k_mul := fun n _ x _ y _ => (hk n).2.1 x y
      k_norm := fun n hn x hx => (RestrictionNormBounded hd hN hsd c n0 hOK n hn x hx).2
      k_levelRestriction := fun n hn f hf => (hjt n hn f hf).2.1
      k_levelDeriv := fun n _ x _ => (hk n).2.2.2.2.1 x
      k_inj := fun n hn x hx h0 => Pkinj hd hN n (hT n hn) x hx h0
      k_succ_eq_subst_mulP := fun n _ x _ => (hk n).2.2.2.1 x }
  obtain ⟨C0, hC0⟩ := PdA hd hN hsd c n0 hOK
  refine ⟨L, Y, ⟨hgh, huae, fun σ i => hactX σ i, fun i => rfl, fun i => hdsX i⟩, C0, fun n hn x hx => ?_⟩
  exact hC0 n hn x hx

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
