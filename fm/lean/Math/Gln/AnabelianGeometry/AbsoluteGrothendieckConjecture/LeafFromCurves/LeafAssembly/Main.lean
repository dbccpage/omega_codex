import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LeafAssembly.DerivationBound

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {D : FormalLogarithmData S}

theorem as_concl (hN : W4Norm S) (hd : DiscAll S) (Pua : D.Pua) (Pds : D.Pds) (Pact : D.ActionProperty)
    (PDe : D.PDe) (hk : D.RestrictionMapIdentities₂) (RestrictionNormBounded : D.RestrictionNormBounded) (Pjt : D.Pjt) (Ptb : D.Ptb) (Ptau : D.TaylorMapProperty) :
    ∃ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 := by
  obtain ⟨n2, hn2⟩ := hN.T_sub
  obtain ⟨n1, rk, hrk, hrkt, hK1⟩ := as_rk RestrictionNormBounded
  obtain ⟨rho, hrho, hJ⟩ := as_rho Pjt
  obtain ⟨n0, hn01, hn02⟩ : ∃ n0 : ℕ, n1 ≤ n0 ∧ n2 ≤ n0 := ⟨max n1 n2, le_max_left _ _, le_max_right _ _⟩
  have hT : ∀ n, n0 ≤ n → S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := fun n hn =>
    hn2.trans (fun a ha => S.lat_mono (hn02.trans hn) ha)
  have hKAt : ∀ n, n0 ≤ n → D.KAt n (rk n) := fun n hn => hK1 n (hn01.trans hn)
  have hrk0 : ∀ n, 0 < rk n := fun n => as_rad_pos (hrk n)
  obtain ⟨cs, hcs, hgcint⟩ := as_cs PDe
  obtain ⟨C0, hC0⟩ := snorm_ainfDerivation_le hN hd hk PDe Ptb
  obtain ⟨⟨A, hAspec, hAlaws⟩, hactsubst, hdsequiv, hppact, hactua, hkact⟩ := Pact
  obtain ⟨-, -, ⟨De, hDelaws, hDecoeff⟩, -, hDC, hDds, hDua, -⟩ := PDe
  obtain ⟨tau, htmem, htconst, htbound, htk, hti⟩ :=
    Ptau n0 rk (hT n0 le_rfl) (fun n => ⟨hrk0 n, (hrk n).2.1⟩) hKAt
  obtain ⟨hppint, hppconst, hpplin, -, huaint, huaconst, huazero, huaadd, huapp⟩ := Pua
  obtain ⟨-, hdsua, hdspp, hdssF, hdsuF, hlmem⟩ := Pds
  have hdseq : ∀ f : S.PS, D.ds f =
      C cs * vectorFieldDerivation (fun i : Fin S.g => (C cs⁻¹ * D.dX i : S.PS)) f := fun f => by
    rw [as_dprime_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcs, map_one, one_mul]
  have hDeinv : ∀ (f : S.integralPowerSeries)
      (hf : vectorFieldDerivation (fun i : Fin S.g => (C cs⁻¹ * D.dX i : S.PS)) (f : S.PS) ∈ S.integralPowerSeries)
      (I : Fin S.g →₀ ℕ), ((coeff I (De ⟨_, hf⟩) : S.integralPowerSeries) : S.PS) =
        vectorFieldDerivation (fun i : Fin S.g => (C cs⁻¹ * D.dX i : S.PS))
          ((coeff I (De f) : S.integralPowerSeries) : S.PS) := fun f hf I => by
    rw [hDecoeff, hDecoeff]
    show D.TranslateCoefficient I (vectorFieldDerivation (fun i : Fin S.g => (C cs⁻¹ * D.dX i : S.PS)) (f : S.PS)) = _
    rw [as_dprime_C, as_dprime_C, hDC, hDds]
  have hdpp : ∀ f : S.PS,
      vectorFieldDerivation (fun i : Fin S.g => (C cs⁻¹ * D.dX i : S.PS)) (subst D.pp f) = C (p : Cp) *
        subst D.pp (vectorFieldDerivation (fun i : Fin S.g => (C cs⁻¹ * D.dX i : S.PS)) f) := fun f => by
    have hs : HasSubst D.pp := hasSubst_of_constantCoeff_zero hppconst
    rw [as_dprime_C, as_dprime_C, hdspp, subst_mul hs, subst_C, mul_left_comm]
  have hlin : IsUnit (Matrix.det (Matrix.of fun (i j : Fin S.g) => coeff (Finsupp.single j 1)
      ((Fin.cons (D.l 0) (fun m : Fin S.e => D.l m.succ) :
        Fin S.g → MvPowerSeries (Fin S.g) Cp) i))) := by
    have e : (Fin.cons (D.l 0) (fun m : Fin S.e => D.l m.succ) :
        Fin S.g → MvPowerSeries (Fin S.g) Cp) = D.l := Fin.cons_self_tail D.l
    rw [e]
    exact D.coord.2
  have hrho0 : ∀ n, 0 < rho n := fun n => as_rad_pos (hrho n)
  have hrho1 : ∀ n, rho n < 1 := fun n => (hrho n).2.1
  have hjt : ∀ n, n0 ≤ n → ∀ f ∈ tateAlgebraEqualRadius Cp S.g (rho n),
      restrictionPreimage D n f ∈ S.A n ⊤ ∧ D.k n (restrictionPreimage D n f) = f ∧
      S.snorm (restrictionPreimage D n f) ≤ polyradiusGaussNorm (fun _ : Fin S.g => rho n) f := by
    intro n hn f hf
    obtain ⟨x, hx, hkx, hsx⟩ := hJ n (hT n hn) f hf
    rw [restrictionPreimage_eq hk hd (hT n hn) hx f hkx]
    exact ⟨hx, hkx, hsx⟩
  have hjtk : ∀ n, n0 ≤ n → ∀ x ∈ S.A n ⊤, ∀ f, D.k n x = f → restrictionPreimage D n f = x :=
    fun n hn x hx f hf => restrictionPreimage_eq hk hd (hT n hn) hx f hf
  have hintT : ∀ n (f : S.integralPowerSeries), (f : S.PS) ∈ tateAlgebraEqualRadius Cp S.g (rho n) :=
    fun n f => (int_tate (hrho0 n) (hrho1 n) f).1
  let j : (n : ℕ) → n0 ≤ n → (S.integralPowerSeries →+* S.A n ⊤) := fun n hn =>
    { toFun := fun f => ⟨restrictionPreimage D n f, (hjt n hn f (hintT n f)).1⟩
      map_one' := by
        apply Subtype.ext
        show restrictionPreimage D n ((1 : S.integralPowerSeries) : S.PS) = 1
        refine hjtk n hn 1 (Subring.one_mem _) _ ?_
        rw [Subring.coe_one, ← map_one (C (R := Cp) (σ := Fin S.g)), ← (hk n).2.2.1 1]
        congr 1
      map_mul' := fun f g => by
        apply Subtype.ext
        show restrictionPreimage D n ((f * g : S.integralPowerSeries) : S.PS) =
          restrictionPreimage D n (f : S.PS) * restrictionPreimage D n (g : S.PS)
        refine hjtk n hn _ (Subring.mul_mem _ (hjt n hn f (hintT n f)).1 (hjt n hn g (hintT n g)).1) _ ?_
        rw [(hk n).2.1, (hjt n hn f (hintT n f)).2.1, (hjt n hn g (hintT n g)).2.1, Subring.coe_mul]
      map_zero' := by
        apply Subtype.ext
        show restrictionPreimage D n ((0 : S.integralPowerSeries) : S.PS) = 0
        refine hjtk n hn 0 (Subring.zero_mem _) _ ?_
        rw [as_k_zero hk, Subring.coe_zero]
      map_add' := fun f g => by
        apply Subtype.ext
        show restrictionPreimage D n ((f + g : S.integralPowerSeries) : S.PS) =
          restrictionPreimage D n (f : S.PS) + restrictionPreimage D n (g : S.PS)
        refine hjtk n hn _ (Subring.add_mem _ (hjt n hn f (hintT n f)).1 (hjt n hn g (hintT n g)).1) _ ?_
        rw [(hk n).1, (hjt n hn f (hintT n f)).2.1, (hjt n hn g (hintT n g)).2.1, Subring.coe_add] }
  have hj : ∀ n (hn : n0 ≤ n) (f : S.integralPowerSeries), (j n hn f : S.Ainf) = restrictionPreimage D n (f : S.PS) :=
    fun _ _ _ => rfl
  have hjtmem : ∀ n (hn : n0 ≤ n) (f : S.integralPowerSeries), restrictionPreimage D n (f : S.PS) ∈ S.A n ⊤ :=
    fun n hn f => (hjt n hn f (hintT n f)).1
  have hjtkf : ∀ n (hn : n0 ≤ n) (f : S.integralPowerSeries), D.k n (restrictionPreimage D n (f : S.PS)) = f :=
    fun n hn f => (hjt n hn f (hintT n f)).2.1
  let L : LeafData S :=
    { n0 := n0
      n0_T := hT n0 le_rfl
      actR := A
      actR_semi := hAlaws.hsemi
      actR_X := hAlaws.hX
      action_preserves_scalarMultiples := hAlaws.hka
      De := De
      TaylorExpansion_constantCoeff := hDelaws.hzero
      TaylorExpansion_coeff := hDelaws.hcoeff
      TaylorExpansion_linear := hDelaws.hlin
      pp := D.pp
      leafSeriesIntegral := hppint
      leafSeriesConstantCoeff := hppconst
      linearity_property := hpplin
      actA := ainfAction S
      actA_mono := ainfAction_mono₂ S
      ev := ainfConstantTermEval S
      ev_mono := constantEval_mono S
      j := j
      j_equiv := fun n hn σ f => by
        show ainfAction S σ (restrictionPreimage D n (f : S.PS)) = restrictionPreimage D n ((A σ f : S.integralPowerSeries) : S.PS)
        symm
        refine hjtk n hn _ (actA_mem S σ (hjtmem n hn f)) _ ?_
        rw [hkact n, hjtkf n hn f, hAspec]
      j_lin := fun n hn c' f g hc hg => by
        show restrictionPreimage D n (g : S.PS) = S.mono 0 (C c') * restrictionPreimage D n (f : S.PS)
        refine hjtk n hn _ (Subring.mul_mem _ (monoC_mem S n c') (hjtmem n hn f)) _ ?_
        rw [(hk n).2.1, (hk n).2.2.1, hjtkf n hn f, hg]
      j_norm := fun n hn f => by
        show S.snorm (restrictionPreimage D n (f : S.PS)) ≤ 1
        exact (hjt n hn f (hintT n f)).2.2.trans (int_tate (hrho0 n) (hrho1 n) f).2
      j_ev := fun n hn f => by
        show ainfConstantTermEval S (restrictionPreimage D n (f : S.PS)) = _
        rw [← (hk n).2.2.2.2.2.2.2.1, hjtkf n hn f]
      ev_le := fun n _ x hx => norm_constantEval_le_snorm S n x hx
      r := rk
      r_pos := hrk0
      r_tend := hrkt
      tau := tau
      tau_mem := htmem
      tau_const := htconst
      tau_bound := htbound
      tau_j := fun n hn f => by
        ext I : 1
        rw [coeff_map]
        show _ = restrictionPreimage D n ((coeff I (De f) : S.integralPowerSeries) : S.PS)
        symm
        refine hjtk n hn _ (htmem n hn _ I) _ ?_
        rw [htk, hDecoeff]
        congr 1
        exact hjtkf n hn f
      tau_i := hti }
  have hLn0 : L.n0 = n0 := rfl
  let Y : leafFunctionData S L :=
    { gc := fun i => C cs⁻¹ * D.dX i
      gc_int := hgcint
      cs := cs
      cs_ne := hcs
      ds := D.ds
      derivationEq := hdseq
      dprime_invariant := hDeinv
      dprime_mulP_pullback := hdpp
      act := D.act
      act_int := fun σ f => (hAspec σ f).symm
      act_subst := hactsubst
      leafDeriv_equivariant := hdsequiv
      ua := D.ua
      unit_integral := huaint
      unit_constantCoeff := fun a _ => huaconst a
      unit_zero₂ := huazero
      unit_add₂ := fun a _ b _ => huaadd a b
      unit_character := fun a _ h I => (hDecoeff ⟨_, h⟩ I).trans (hDua a I)
      unit_subst_mulP := fun a _ => huapp a
      mulP_act := hppact
      leafDeriv_unit := fun a _ => hdsua a
      act_unit₂ := fun σ a _ => hactua σ a
      sF := D.l 0
      uF := fun m => D.l m.succ
      leafCoord_mem := fun r hr => hlmem r (as_rad_pos hr) hr.2.1 0
      leafFunctionMem := fun r hr m => hlmem r (as_rad_pos hr) hr.2.1 m.succ
      leafCoord_constantCoeff := D.coord.1 0
      transverseCoord_constantCoeff := fun m => D.coord.1 m.succ
      leafDeriv_leafCoord := hdssF
      leafDeriv_transverseCoord := hdsuF
      lin_basis := hlin
      rho := rho
      rho_mem := hrho
      jt := restrictionPreimage D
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
        refine hjtk n hn _ ?_ _ ((hk n).2.2.2.2.2.1 a)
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
        rw [hkact n, (hjt n hn f hf).2.1]
      dA := ainfDerivation S
      levelDeriv_monomial := ainfDerivation_mono S
      levelRestriction_leafDeriv := fun n hn f hf => by
        refine hjtk n hn _ (dAmem_thm S n _ (hjt n hn f hf).1) _ ?_
        rw [(hk n).2.2.2.2.1, (hjt n hn f hf).2.1]
      rk := rk
      rk_mem := hrk
      rk_tend := hrkt
      k := D.k
      k_mem := fun n hn x hx => (hKAt n hn x hx).1
      k_add := fun n _ x _ y _ => (hk n).1 x y
      k_mul := fun n _ x _ y _ => (hk n).2.1 x y
      k_norm := fun n hn x hx => (hKAt n hn x hx).2
      k_levelRestriction := fun n hn f hf => (hjt n hn f hf).2.1
      k_levelDeriv := fun n _ x _ => (hk n).2.2.2.2.1 x
      k_inj := fun n hn x hx h0 => as_k_inj hk hd (hT n hn) hx h0
      k_succ_eq_subst_mulP := fun n _ x _ => (hk n).2.2.2.1 x }
  exact ⟨L, Y, C0, fun n hn x hx => hC0 n (rk n) (hT n hn) (hrk n) (hKAt n hn) x hx⟩

theorem invariantCentralSubgroupOfLeadingForms_holds₂ (p : ℕ) [Fact p.Prime] : AssemblyStatement p :=
  fun _ _ _ hN hd h1 h2 h3 h4 h5 h6 h7 h8 h9 => as_concl hN hd h1 h2 h3 h4 h5 h6 h7 h8 h9

end

end AbsoluteGrothendieck.TiltCurvesLeaf
