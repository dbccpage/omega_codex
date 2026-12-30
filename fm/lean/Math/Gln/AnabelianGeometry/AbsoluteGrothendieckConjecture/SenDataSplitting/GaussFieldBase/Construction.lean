import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.Approximations

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

attribute [local instance] isometricAutKrullTopology isTopologicalGroup_isometricAutFixing

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g) {d e m : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  (ι : Fin (d + 1) ↪ Fin g) (hg : d + 1 ≤ g) (hHT : openActionHodgeTateData p d e act c up)
  (Q : AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.finiteExtOpenFixer act m)
  (res : isometricAutFixing (gaussFixedSubfield G Q.K Q.fix_open) →* (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open).U)

def restrictionToActingGroup : isometricAutFixing (gaussFixedSubfield G Q.K Q.fix_open) →* act.G :=
  (restrictionToInertia G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open res).codRestrict act.G (fun σ => Q.fix_le (res σ).2)

theorem hom_restrictionToActingGroup (σ : isometricAutFixing (gaussFixedSubfield G Q.K Q.fix_open)) :
    act.hom (restrictionToActingGroup G Q res σ) = act (restrictionToInertia G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open res σ) :=
  (act.fn_mem (Q.fix_le (res σ).2)).symm

theorem inv_prime_mem_gaussFixedSubfield : ((p : G.CC))⁻¹ ∈ gaussFixedSubfield G Q.K Q.fix_open ∧ 1 < ‖((p : G.CC))⁻¹‖ := by
  refine ⟨inv_mem (natCast_mem _ p), ?_⟩
  rw [norm_inv, G.norm_p, inv_inv]
  exact_mod_cast (Fact.out : p.Prime).one_lt

variable (hR : GaussFieldAbelConverse.IsRes (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open) res) (t N : ℕ) (hm : 0 < m)
  (hHc : IsClosed (gaussFixedSubfield G Q.K Q.fix_open : Set G.CC))
  (hD : closure {s : G.CC | isAlgebraicOverSubfield (gaussFixedSubfield G Q.K Q.fix_open) s} = Set.univ)

include hR in
theorem smul_io_eq_io_restrict_smul (σ : isometricAutFixing (gaussFixedSubfield G Q.K Q.fix_open)) (z : ℂ_[p]) :
    σ • G.io z = G.io (restrictionToInertia G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open res σ • z) := hR σ z

def gaussFieldLeafBase : W4Base p G.CC (isometricAutFixing (gaussFixedSubfield G Q.K Q.fix_open)) where
  norm_p := G.norm_p
  isom := fun σ x => σ.2.1 x
  G_compact := compactSpace_isometricAutKrullTopology _ _ (inv_prime_mem_gaussFixedSubfield G Q).1 (inv_prime_mem_gaussFixedSubfield G Q).2 hHc hD
  orbit_cont := continuous_isometricAut_orbit _ hD
  ι := G.io.comp (rankOneBaseCp p).ι
  ι_cont := (gaussField_continuous_io G).comp (rankOneBaseCp p).ι_cont
  C := G.C'
  C_closed := G.C'_closed
  C_stable := fun σ => isometricAut_mem_constants G Q.K Q.fix_open res hR σ
  F' := G.FF
  F'_closed := gaussField_isClosed_FF G
  C_le_F' := gaussField_C_le_FF G
  F'_stable := fun σ => isometricAutFixing_apply_mem_FF G Q.K Q.fix_open res hR σ
  dense_alg := fun x ε hε => by
    have hx : x ∈ closure {s : G.CC | isAlgebraicOverSubfield G.FF s} := by rw [G.dense]; trivial
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx ε hε
    exact ⟨y, AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.isAlgebraic_of_isAlgebraicOverSubfield _ y hy, by rw [← dist_eq_norm]; exact hxy⟩
  galois := fun L hL _ e => galois_exists_isometricAut_fixing_extending_algEquiv G Q.K Q.fix_open (fixedClosureField_le_FF G Q.K Q.fix_open) L hL e
  chi := (inertiaCyclotomicChar p).comp (restrictionToInertia G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open res)
  chi_cont := (inertiaCyclotomicChar_cont (p := p)).comp (continuous_restrictionToInertia G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open res hR)
  chi_cyc := fun n ζ hζ σ => isometricAut_rootOfUnity_eq_pow_cyclotomicChar G Q.K Q.fix_open res hR n ζ hζ σ
  chi_eq_one_of_fixes := fun σ hσ => inertiaCyclotomicChar_triv _ (restriction_smul_eq_of_fixes G Q.K Q.fix_open res hR σ hσ)
  h := d + 1 + e
  act := act.hom.comp (restrictionToActingGroup G Q res)
  act_lat := fun σ a ha i => by
    rw [MonoidHom.comp_apply, hom_restrictionToActingGroup]
    exact hHT.1 _ a ha i
  act_cont := fun a => ((hHT.2.1 a).comp (continuous_restrictionToInertia G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open res hR)).congr
    (fun σ => by
      show act (restrictionToInertia G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open res σ) a = act.hom (restrictionToActingGroup G Q res σ) a
      rw [hom_restrictionToActingGroup])
  act_eq_self_of_fixes := fun σ hσ a => by
    have h1 : restrictionToInertia G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open res σ = 1 :=
      AbsoluteGrothendieck.MultivariableSenOperator.Base.padicInertia_eq_one_of_smul_eq _ (restriction_smul_eq_of_fixes G Q.K Q.fix_open res hR σ hσ)
    have h2 : act (restrictionToInertia G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open res σ) = 1 := by rw [h1]; exact act.fn_one
    rw [MonoidHom.comp_apply, hom_restrictionToActingGroup, h2] <;> rfl
  d := d
  e := e
  c := fun j => (G.io : ℂ_[p] →+ G.CC).comp (c j)
  c_cont := fun j => (gaussField_continuous_io G).comp (hHT.2.2.1 j)
  c_mem := fun j a => (G.memIffMemRangeEmbedding _).2 ⟨c j a, rfl⟩
  c_inj := fun a ha => hHT.2.2.2.2.1 a fun j => gaussFieldBase_lemma6 G (by simpa using ha j)
  c_equiv := fun σ j a => by
    show G.io (c j (act.hom (restrictionToActingGroup G Q res σ) a)) = G.io ((rankOneBaseCp p).ι
      ((inertiaCyclotomicChar p (restrictionToInertia G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open res σ) : ℤ_[p]ˣ) : ℤ_[p])) * σ • G.io (c j a)
    rw [hom_restrictionToActingGroup, hHT.2.2.2.2.2.1 (restrictionToInertia G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open res σ) (Q.fix_le (res σ).2), map_mul, smul_io_eq_io_restrict_smul G Q res hR]
  up := fun l => (G.io : ℂ_[p] →+ G.CC).comp (up l)
  up_cont := fun l => (gaussField_continuous_io G).comp (hHT.2.2.2.1 l)
  up_mem := fun l a => (G.memIffMemRangeEmbedding _).2 ⟨up l a, rfl⟩
  up_equiv := fun σ l a => by
    show G.io (up l (act.hom (restrictionToActingGroup G Q res σ) a)) = σ • G.io (up l a)
    rw [hom_restrictionToActingGroup, hHT.2.2.2.2.2.2.1 (restrictionToInertia G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open res σ) (Q.fix_le (res σ).2), smul_io_eq_io_restrict_smul G Q res hR]
  ta := gaussRatioPoint G ι
  K' := gaussFieldBaseDef1 G Q.K
  K'_closed := gaussFieldBase_lemma2 G Q.K
  K'_le_C := gaussFieldBase_lemma4 G Q.K
  K'_fix := fun σ x hx => by
    obtain ⟨k, hk, rfl⟩ := Subfield.mem_map.1 hx
    rw [smul_io_eq_io_restrict_smul G Q res hR]
    exact congrArg G.io ((AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.mem_fixH Q.K _).1 (res σ).2 k hk)
  K'_discrete := gaussFieldBase_lemma3 G Q.K
  vr := G.io (rootOfPPadicComplex p m) ^ t
  vr' := fun _ => (p : G.CC) ^ N
  varrho_mem := pow_mem (gaussFieldBase_lemma7 G Q.K _ Q.pi_mem) t
  vr'_mem := fun _ => pow_mem (natCast_mem _ p) N
  baseElementNeZero := pow_ne_zero t (by
    intro h0
    have h1 := rootOfPPadicComplex_norm_pos (p := p) hm
    rw [← G.io_norm, h0, norm_zero] at h1
    exact lt_irrefl _ h1)
  vr'_ne := fun _ => pow_ne_zero N (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  K'_res := gaussFieldBase_lemma8 G Q.K
  KPrimeExtensionsTotallyRamified := gaussFieldBase_lemma9 G Q.K
  C_alg := fun y hy => gaussFieldBase_lemma1 G (AbsoluteGrothendieck.GaussPointSenTheory.G.isAlgebraic_subfield_mono (gaussFieldBase_lemma4 G Q.K) hy)
  C_dense := exists_isAlgebraic_norm_sub_lt₂ G Q.K
  C_algClosed := fun Q0 hQ => by
    haveI := G.C'_alg
    exact IsAlgClosed.exists_root Q0 (by
      intro h0; rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hQ)] at h0
      exact absurd h0 (by exact_mod_cast hQ.ne'))
  h_eq := rfl
  ht_indep := by
    intro lc lu hc hu hl
    choose l0 hl0 using fun j => (G.memIffMemRangeEmbedding _).1 (hc j)
    choose m0 hm0 using fun l => (G.memIffMemRangeEmbedding _).1 (hu l)
    have key : ∀ a, ∑ j, l0 j * c j a + ∑ l, m0 l * up l a = 0 := fun a => by
      apply gaussFieldBase_lemma6 G
      rw [map_zero, map_add, map_sum, map_sum]
      simp only [map_mul, hl0, hm0]
      exact hl a
    obtain ⟨h1, h2⟩ := hHT.2.2.2.2.2.2.2 l0 m0 key
    exact ⟨funext fun j => by rw [← hl0 j, h1]; simp, funext fun l => by rw [← hm0 l, h2]; simp⟩
  galK := fun L hL _ e0 => exists_isometricAut_extending_algEquiv G Q.K Q.fix_open res hR L hL e0
  m2 := g - d
  y := gaussBaseVariable G ι hg
  y_ne := gaussVariableRatio_ne_zero G _ _ _
  y_z := fun i => Subfield.subset_closure (Or.inr ⟨i.succ, (y_cast G ι hg i).symm⟩)
  pointCoordAlgebraic := isAlgebraic_gaussPoint G ι hg Q.K
  y_gauss := fun i => norm_gaussVariableRatio_eq_one G _ _ _ _
  y_indep := fun n hn _ => funext fun i => hn i (norm_gaussVariableRatio_eq_one G _ _ _ i)
  y_monomial := fun P hP => norm_eval_gaussBaseVariable_eq_iSup G ι hg P (fun I => gaussFieldBase_lemma4 G Q.K (hP I))
  y_monomialC := norm_eval_gaussBaseVariable_eq_iSup G ι hg
  Ph0 := gaussBaseVariableField G ι hg Q.K
  Ph0_closed := Subfield.isClosed_topologicalClosure _
  Ph0_gen := Subfield.le_topologicalClosure _
  Ph0_dense := fun x hx ε hε => exists_norm_sub_lt_of_mem_topologicalClosure G hx ε hε
  H' := gaussBaseVariableField G ι hg Q.K
  Hgen := ∅
  HgenIsAlgebraic := fun x hx => absurd hx (Finset.notMem_empty x)
  H'_eq := by rw [Finset.coe_empty, Set.union_empty, Subfield.closure_eq]
  H'_reg := fun x hx hal => mem_of_isAlgebraic_of_fixed_isometricAut G Q.K Q.fix_open res hR x
    (fun σ => σ.2.2 x (Ph_le_fixedClosureField_of_isClosed G ι hg Q.K Q.fix_open hHc hx)) hal
  H'_fix := fun σ x hx => σ.2.2 x (Ph_le_fixedClosureField_of_isClosed G ι hg Q.K Q.fix_open hHc hx)
  H'_le_F' := (Ph_le_fixedClosureField_of_isClosed G ι hg Q.K Q.fix_open hHc).trans (fixedClosureField_le_FF G Q.K Q.fix_open)
  F'_dense := fun x hx ε hε => exists_norm_sub_lt_of_mem_topologicalClosure G (FF_le_topologicalClosure_closure_union_isAlgebraic G ι hg Q.K hx) ε hε
  F'_fin := ⟨{1}, by
    rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact one_mem _, fun x hx =>
    ⟨fun _ => x, fun _ _ ε hε => exists_norm_sub_lt_of_mem_topologicalClosure G (FF_le_topologicalClosure_closure_union_range_y G ι hg hx) ε hε, by simp⟩⟩
  pointCoordMem := gaussPoint_mem_Ph G ι hg Q.K
  auxiliary_zero_case := gaussPoint_zero_eq_one G ι
  tau_linearIndependent := eq_zero_of_sum_mul_gaussPoint_eq_zero G ι Q.K

end

end AbsoluteGrothendieck.W71.GaussFieldBase
