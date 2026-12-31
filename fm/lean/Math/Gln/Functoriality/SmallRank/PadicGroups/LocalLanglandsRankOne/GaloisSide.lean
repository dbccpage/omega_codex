import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.QuasiCharacterParameters
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.RationalWhittakerFamilies
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Loc
theorem WeilGroupRankOne.weil : T.Weil := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1
theorem WeilGroupRankOne.dec : T.Dec := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.1
theorem WeilGroupRankOne.rc : T.Rec := (WeilDeligneTheory.mainCFT ClassFieldsTheory.classFieldTheory_of_reciprocity).1
theorem WeilGroupRankOne.psi : T.Psi := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.2.2.1
variable {x : Pt} {ψ : AddChar x.K Circle} {ω : x.Kˣ →* ℂˣ}
def al (ω : x.Kˣ →* ℂˣ) : ℂ := if cond x ω = 0 then (ω (SymplecticTransfer.unif x.v) : ℂ) else 0
theorem norm_eq_qv_zpow_neg_od (a : x.Kˣ) : ‖(a : x.K)‖ = SymplecticTransfer.qv x.v ^ (-od a) := SymplecticTransfer.norm_of_val _ (completion_valued_eq_exp_neg_ord₂ a)
theorem q1 (x : Pt) : 1 < SymplecticTransfer.qv x.v := by
  rw [← ClassFieldsTheory.H.residueCard_cast_eq]; exact_mod_cast (WeilGroupRankOne.weil.phi x).2.2.1
theorem od_eq_of_norm_eq₂ {a : x.Kˣ} {k : ℤ} (h : ‖(a : x.K)‖ = SymplecticTransfer.qv x.v ^ (-k)) : od a = k :=
  neg_injective (zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ _) (q1 x).ne' ((norm_eq_qv_zpow_neg_od a).symm.trans h))
theorem od_uniformizer (x : Pt) : od (SymplecticTransfer.unif x.v) = 1 := od_eq_of_norm_eq₂ (by rw [SymplecticTransfer.norm_unif]; simp)
theorem od_recL_eq_neg_deg (w : x.W) : od (weilReciprocityMap x w) = -deg x.k x.P w := completion_ord_eq_iff.2 (by rw [WeilGroupRankOne.rc.val, neg_neg])
theorem linv (h : Continuous ω) (s : ℂ) : ParameterLFactorInv (parameterOfQuasicharacter x ω) s = 1 - al ω * (SymplecticTransfer.qv x.v : ℂ) ^ (-s) := by
  obtain ⟨a, t, e⟩ := DefiniteUnitaryGroup.exists_mul_normCharacter_eq_weilCharacter WeilGroupRankOne.weil WeilGroupRankOne.dec WeilGroupRankOne.rc h
  have W := WeilGroupRankOne.weil
  have k : ∀ w : x.W, a.1 w * nrm x.k x.P t w = ω (weilReciprocityMap x w) := fun w => by
    have := congrFun e w
    rwa [chQ, subgroupExtendByZero_of_mem₂ _ w.2] at this
  have u : IsUnramifiedIrreducible a ↔ cond x ω = 0 := by
    rw [ClassFieldsTheory.H.cond_zero h]
    refine ⟨fun u b hb => ?_, fun u g hg => ?_⟩
    · obtain ⟨w, rfl⟩ := WeilGroupRankOne.rc.surj x b
      have hw := (W.ker x w w.2).1.1 (neg_eq_zero.1 ((od_recL_eq_neg_deg w).symm.trans hb))
      have := k w
      rw [u _ hw, DefiniteUnitaryGroup.normCharacter_eq_one_of_mem_inertia W _ hw, mul_one] at this
      exact Units.ext this.symm
    · have := k ⟨g, (W.le x).1 hg⟩
      rw [u _ (mem_completionUnits_iff_ord.2 (by rw [od_recL_eq_neg_deg, (W.ker x g ((W.le x).1 hg)).1.2 hg]; rfl)), DefiniteUnitaryGroup.normCharacter_eq_one_of_mem_inertia W _ hg, mul_one] at this
      exact this
  rw [DefiniteUnitaryGroup.quasiCharacterParameter_eq_singleton WeilGroupRankOne.dec e, ParameterLFactorInv, Multiset.map_singleton, Multiset.prod_singleton, al]
  show (if IsUnramifiedIrreducible a then _ else _) = _
  by_cases c : cond x ω = 0
  · rw [if_pos (u.2 c), if_pos c]
    have := k ⟨_, (W.phi x).1⟩
    rw [ClassFieldsTheory.H.unr_eq ((ClassFieldsTheory.H.cond_zero h).1 c) (od_uniformizer x), od_recL_eq_neg_deg, nrm] at this
    simp only [(W.phi x).2.1, neg_neg, zpow_one] at this
    rw [← this, ← ClassFieldsTheory.H.residueCard_cast_eq, mul_assoc]
    congr 2
    show (x.q : ℂ) ^ _ = (x.q : ℂ) ^ _ * _
    rw [Complex.ofReal_natCast, ← Complex.cpow_add _ _ (ClassFieldsTheory.H.q_ne x)]
    congr 1; push_cast; ring
  · rw [if_neg (u.not.2 c), if_neg c]; simp
theorem eps (hD : DeligneEpsilonExistsUnique₂) (h : Continuous ω) (g : GoodPsi x ψ) (s : ℂ) : epsPsi x ψ (parameterOfQuasicharacter x ω) s =
    tate x ω ψ (sd x ψ) * ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) ^ (cond x ω + nPsi x ψ : ℤ) := by
  obtain ⟨a, t, e⟩ := DefiniteUnitaryGroup.exists_mul_normCharacter_eq_weilCharacter WeilGroupRankOne.weil WeilGroupRankOne.dec WeilGroupRankOne.rc h
  rw [DefiniteUnitaryGroup.quasiCharacterParameter_eq_singleton WeilGroupRankOne.dec e, epsPsi, Multiset.map_singleton, Multiset.prod_singleton, indecomposableEpsilon]
  simp only [seg, Finset.range_zero, Finset.prod_empty, ite_self, mul_one, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.cast_zero, zero_div, add_zero, sub_zero]
  rw [add_comm s, nrm_add WeilGroupRankOne.weil, ← mul_assoc, e, ← E.character_mul_normQuasicharacter WeilGroupRankOne.rc,
    (E.isEps hD).one x ψ _ _ g (WeilGroupRankOne.psi.sd x ψ g).1 (h.mul (E.continuous_normQuasicharacter s)), E.tate_mul_normQuasicharacter,
    AutomorphicRepresentationsGL.Lc.zpow_cpow (ClassFieldsTheory.H.q_pos x), ClassFieldsTheory.H.residueCard_cast_eq, ← Complex.cpow_int_mul]
  congr 2; push_cast; ring
theorem ser {a : ℤ → ℂ} {M N : ℤ} {c α X : ℂ} (l : M ≤ N) (h0 : ∀ μ < M, a μ = 0) (h1 : ∀ k : ℕ, a (N + k) = c * α ^ k)
    (hX : ‖α * X‖ < 1) (X0 : X ≠ 0) :
    (∑' μ, a μ * X ^ μ) * (1 - α * X) = (∑ μ ∈ Finset.Ico M N, a μ * X ^ μ) * (1 - α * X) + c * X ^ N := by
  have g := (hasSum_geometric_of_norm_lt_one hX).mul_left (c * X ^ N)
  have A : HasSum (fun μ => if μ < N then a μ * X ^ μ else 0) (∑ μ ∈ Finset.Ico M N, a μ * X ^ μ) := by
    rw [← Finset.sum_congr rfl fun μ hμ => if_pos (Finset.mem_Ico.1 hμ).2]
    refine hasSum_sum_of_ne_finset_zero fun μ hμ => ?_
    split_ifs with e
    · rw [h0 μ (by simp at hμ; omega), zero_mul]
    · rfl
  have B : HasSum (fun μ => if μ < N then 0 else a μ * X ^ μ) (c * X ^ N * (1 - α * X)⁻¹) := by
    refine (Function.Injective.hasSum_iff (g := fun k : ℕ => N + k) (fun _ _ e => by simpa using e) fun μ hμ =>
      if_pos (by_contra fun e => hμ ⟨(μ - N).toNat, by simp only; omega⟩)).1 ?_
    refine Eq.mp (congrArg (HasSum · _) (funext fun k => Eq.symm ?_)) g
    simp only [Function.comp, if_neg (show ¬ N + k < N by omega), h1, zpow_add₀ X0, zpow_natCast, mul_pow]; ring
  have n : 1 - α * X ≠ 0 := fun e => by rw [← sub_eq_zero.1 e] at hX; simp at hX
  have := (A.add B).tsum_eq
  rw [tsum_congr (g := fun μ => a μ * X ^ μ) fun μ => by split_ifs <;> simp] at this
  rw [this]; field_simp
theorem small (α : ℂ) : ∀ᶠ s in LocalHarmonicAnalysis.MirabolicRankinSelberg.lR, ‖α * LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs x.v s‖ < 1 := by
  have : Tendsto (fun r : ℝ => ‖α‖ * SymplecticTransfer.qv x.v ^ (-r)) atTop (𝓝 (‖α‖ * 0)) :=
    ((tendsto_rpow_atTop_of_base_gt_one _ (q1 x)).inv_tendsto_atTop.congr fun r => by
      simp [Real.rpow_neg (SymplecticTransfer.residueCard_pos₃ _).le]).const_mul _
  refine ((this.comp tendsto_comap).eventually (gt_mem_nhds (show ‖α‖ * 0 < 1 by simp))).mono fun s h => ?_
  rwa [norm_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _)]
end LocalCoefficients.Loc
