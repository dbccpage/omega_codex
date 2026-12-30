import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.CofinalLevels
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.GaussPointClasses


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Cof
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def isLevelChain₂AtEveryPrime (X : CtxAtEveryPrime p) (M : ℕ → ModAtEveryPrime X) (k : ℕ → ℕ) : Prop :=
  ∀ j, (M j).IsFull ∧ (∃ z : PtAtEveryPrime (M j), z.Level) ∧ 1 ≤ k j ∧ (M j).IsModPowerKernel (k j) (M (j + 1)).V

theorem isLevelChain_antitone_atEveryPrime {X : CtxAtEveryPrime p} {M : ℕ → ModAtEveryPrime X} {k : ℕ → ℕ} (hM : isLevelChain₂AtEveryPrime p X M k) (j m : ℕ) :
    (M (j + m)).V ≤ (M j).V := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact fun v hv => ih (((hM (j + m)).2.2.2 v).1 hv).1

theorem isLevelChain_pow_dvd_ab_atEveryPrime (hE : ClosedGroupDataExist₂AtEveryPrime p) {X : CtxAtEveryPrime p} {M : ℕ → ModAtEveryPrime X} {k : ℕ → ℕ} (hM : isLevelChain₂AtEveryPrime p X M k)
    (m : ℕ) : ∀ j, ∀ v ∈ (M (j + m)).V, ∀ i, (p : ℤ_[p]) ^ m ∣ (M j).ab v i := by
  induction m with
  | zero => intro j v _ i; simp
  | succ m ih =>
    intro j v hv i
    have hv' : v ∈ (M (j + 1 + m)).V := by rwa [show j + 1 + m = j + (m + 1) by omega]
    choose a ha using ih (j + 1) v hv'
    obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := (exists_pair_foxDerivationMatrix₂_atEveryPrime (M (j + 1)))
    obtain ⟨w, hw, hwa⟩ := hP.2.2.2.1 a
    have hle : (M (j + 1)).V ≤ (M j).V := fun u hu => (((hM j).2.2.2 u).1 hu).1
    obtain ⟨π, hπ⟩ := ((hE.2.2.2 X).2.2 (M j)).2.2.2.1 (M (j + 1)) hle (hM (j + 1)).1
    have hvj : v ∈ (M (j + 1)).V := isLevelChain_antitone_atEveryPrime hM (j + 1) m hv'
    have e1 : (M (j + 1)).ab v = (p : ℤ_[p]) ^ m • (M (j + 1)).ab w := by
      funext i'
      rw [Pi.smul_apply, smul_eq_mul, hwa]
      exact ha i'
    have e2 : (M j).ab v = (p : ℤ_[p]) ^ m • (M j).ab w := by
      rw [hπ v hvj, e1, map_smul, ← hπ w hw]
    have hw1 : (p : ℤ_[p]) ∣ (M j).ab w i :=
      (dvd_pow_self _ (by have := (hM j).2.2.1; omega)).trans ((((hM j).2.2.2 w).1 hw).2 i)
    rw [e2, Pi.smul_apply, smul_eq_mul, pow_succ]
    exact mul_dvd_mul_left _ hw1

theorem isLevelChain_ab_eq_zero_of_mem_all_atEveryPrime (hE : ClosedGroupDataExist₂AtEveryPrime p) {X : CtxAtEveryPrime p} {M : ℕ → ModAtEveryPrime X} {k : ℕ → ℕ} (hM : isLevelChain₂AtEveryPrime p X M k)
    {y : X.F} (hy : ∀ j, y ∈ (M j).V) (j : ℕ) : (M j).ab y = 0 := by
  funext i
  exact padicInt_eq_zero_of_forall_pow_dvd _ fun m => isLevelChain_pow_dvd_ab_atEveryPrime hE hM m j y (hy (j + m)) i

theorem isLevelChain_hom_eq_zero_of_mem_all_atEveryPrime (hE : ClosedGroupDataExist₂AtEveryPrime p) (hS : NoUniversalUnramifiedNormAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ℕ → ModAtEveryPrime X} {k : ℕ → ℕ}
    (hM : isLevelChain₂AtEveryPrime p X M k) {y : X.F} (hy : ∀ j, y ∈ (M j).V) (j : ℕ) (l : X.F → ℤ_[p])
    (hl : IsHom p (M j).V l) : l y = 0 := by
  obtain ⟨z, hz⟩ := (hM j).2.1
  refine hS X (M j) z (hM j).1 hz y ?_ 0 (M j).V (fun v => by simp) l hl
  intro kk W hW
  have hyW : y ∈ W := (hW y).2 ⟨hy j, fun i => by rw [isLevelChain_ab_eq_zero_of_mem_all_atEveryPrime hE hM hy j]; exact dvd_zero _⟩
  refine ⟨hyW, fun φ hφ => ?_⟩
  have hsub : (M (j + kk)).V ≤ W := fun v hv => (hW v).2 ⟨isLevelChain_antitone_atEveryPrime hM j kk hv, isLevelChain_pow_dvd_ab_atEveryPrime hE hM kk j v hv⟩
  have h0 := ((hM (j + kk)).1 ⟨y, hy (j + kk)⟩).1 (isLevelChain_ab_eq_zero_of_mem_all_atEveryPrime hE hM hy (j + kk))
  exact h0 _ (restrict_mem_weightHom_of_le X.ρ hsub 1 φ hφ)

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Cof

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Cof
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
variable (p : ℕ) [Fact p.Prime]

theorem cofinalLevels_of_cuspStatement_atEveryPrime (hC : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.CuspStatementAtEveryPrime p) : Cof_Of_atEveryPrime p := by
  intro hE hS X M k hM W hW
  have hPP : ProP p X.F := X.hyp.1.2.2.1
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW W.one_mem
  set N0 : Subgroup X.F := K.toSubgroup with hN0
  have hN0o : IsOpen (N0 : Set X.F) := K.isOpen'
  haveI hN0n : N0.Normal := K.isNormal'
  obtain ⟨n, hn⟩ := hPP N0 hN0o hN0n
  haveI : N0.FiniteIndex := ⟨by rw [hn]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hQp : IsPGroup p (X.F ⧸ N0) := IsPGroup.of_card (n := n) (by rw [← hn]; rfl)
  let f : X.F →* X.F ⧸ N0 := QuotientGroup.mk' N0
  let Q : ℕ → Subgroup (X.F ⧸ N0) := fun j => (f.comp (M j).V.subtype).range
  have hQanti : ∀ j m, Q (j + m) ≤ Q j := by
    rintro j m _ ⟨v, rfl⟩
    exact ⟨⟨v.1, isLevelChain_antitone_atEveryPrime hM j m v.2⟩, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, ∀ j, Nat.card (Q L) ≤ Nat.card (Q j) := by
    obtain ⟨L, hL⟩ := Nat.sInf_mem (s := Set.range fun j => Nat.card (Q j)) ⟨_, 0, rfl⟩
    refine ⟨L, fun j => ?_⟩
    have hL' : Nat.card (Q L) = sInf (Set.range fun j => Nat.card (Q j)) := hL
    rw [hL']
    exact Nat.sInf_le ⟨j, rfl⟩
  have hQeq : ∀ m, Q (L + m) = Q L := fun m => Subgroup.eq_of_le_of_card_ge (hQanti L m) (hL _)
  by_cases hbot : Q L = ⊥
  · refine ⟨L, fun v hv => hK ?_⟩
    have h1 : f v ∈ Q L := ⟨⟨v, hv⟩, rfl⟩
    rw [hbot] at h1
    exact (QuotientGroup.eq_one_iff v).1 (Subgroup.mem_bot.1 h1)
  exfalso
  haveI : Nontrivial (Q L) := (Subgroup.nontrivial_iff_ne_bot _).2 hbot
  obtain ⟨q, χ, hχ⟩ := exists_hom_zmod_ne_one_of_pGroup p (hQp.to_subgroup (Q L))
  let g : (M L).V →* Multiplicative (ZMod (p ^ 1)) := χ.comp (f.comp (M L).V.subtype).rangeRestrict
  have hg : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨{v : (M L).V | (x : X.F)⁻¹ * v ∈ N0},
      hN0o.preimage ((continuous_const.mul continuous_id).comp continuous_subtype_val), ?_, ?_⟩
    · show (x : X.F)⁻¹ * x ∈ N0
      rw [inv_mul_cancel]; exact N0.one_mem
    · intro x' hx'
      show χ _ = χ _
      congr 1
      exact Subtype.ext (QuotientGroup.eq.2 hx').symm
  obtain ⟨⟨g0, n0, α, β, y0, hm, hc⟩, hcu⟩ := hC X (M L)
  obtain ⟨l, hl, hlmod⟩ := AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble.exists_padicInt_lift_of_isLocallyConstant p (hcu g0 n0 α β y0 hm hc).2.2.2.1 g hg
  haveI : CompactSpace (M L).V :=
    isCompact_iff_compactSpace.mp ((M L).V.isClosed_of_isOpen (exists_pair_foxDerivationMatrix₂_atEveryPrime (M L)).1).isCompact
  let t : ℕ → Set (M L).V := fun m => {v | (v : X.F) ∈ (M (L + m)).V ∧ g v ≠ 1}
  have htcl : ∀ m, IsClosed (t m) := fun m =>
    (((M (L + m)).V.isClosed_of_isOpen (exists_pair_foxDerivationMatrix₂_atEveryPrime (M (L + m))).1).preimage continuous_subtype_val).inter
      (hg.isOpen_fiber 1).isClosed_compl
  have htd : ∀ m, t (m + 1) ⊆ t m := fun m v hv => ⟨isLevelChain_antitone_atEveryPrime hM (L + m) 1 hv.1, hv.2⟩
  have htn : ∀ m, (t m).Nonempty := by
    intro m
    have hq : (q : X.F ⧸ N0) ∈ Q (L + m) := by rw [hQeq m]; exact q.2
    obtain ⟨w, hw⟩ := hq
    refine ⟨⟨w.1, isLevelChain_antitone_atEveryPrime hM L m w.2⟩, w.2, ?_⟩
    have : (f.comp (M L).V.subtype).rangeRestrict ⟨w.1, isLevelChain_antitone_atEveryPrime hM L m w.2⟩ = q := Subtype.ext hw
    show χ _ ≠ 1
    rw [this]; exact hχ
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    (htcl 0).isCompact htcl
  have hyall : ∀ j, (y : X.F) ∈ (M j).V := fun j => by
    have h1 := (Set.mem_iInter.1 hy j).1
    rw [Nat.add_comm] at h1
    exact isLevelChain_antitone_atEveryPrime hM j L h1
  have h0 := isLevelChain_hom_eq_zero_of_mem_all_atEveryPrime hE hS hM hyall L l hl
  apply (Set.mem_iInter.1 hy 0).2
  rw [← ofAdd_toAdd (g y), ← hlmod y, h0, map_zero, ofAdd_zero]

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Cof

end
