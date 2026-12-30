import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.UniversalNorms.CofinalityAndRank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.CofinalLevels
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelationStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityTheorem

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.UniversalNorms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cofinality_of_levels_atEveryPrime : CompleteCurveLocalTheorem₂.Q.Cof_Of_atEveryPrime p := fun h hS => TransportRankOne.Cof.cofinalLevels_of_cuspStatement_atEveryPrime p h.cu h.ex hS

theorem rankFormula_holds₄_atEveryPrime : TowerFormsPoints.RankFormulaAtEveryPrime p := by
  intro X M
  obtain ⟨g, hg⟩ : ∃ g, X.g = g + 1 := ⟨X.g - 1, by have := X.hyp.2.1.1; omega⟩
  show M.V.index * (2 * X.g - 2) + 1 + 2 * M.V.index = M.V.index * (2 * X.g + 0) + 1
  rw [hg, show 2 * (g + 1) - 2 = 2 * g by omega]
  ring
variable {p}

theorem hom_eq_form_ab_of_kills_ker_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (φ : M.V → ℂ_[p]) (hφ : isContinuousHomToCp p M.V φ)
    (h0 : ∀ v : M.V, M.ab v = 0 → φ v = 0) (s : Fin M.h → M.V) (hs : ∀ i, M.ab (s i) = Pi.single i 1)
    (v : M.V) : φ v = form (fun i => φ (s i)) (M.ab v) := by
  classical
  obtain ⟨hVo, -, act, c, up, U, hP, -, -⟩ := exists_pair_foxDerivationMatrix₂_atEveryPrime M
  have : CompactSpace M.V := isCompact_iff_compactSpace.mp (M.V.isClosed_of_isOpen hVo).isCompact
  have hab := hP.2.2.1
  have hc : Continuous fun v : M.V => M.ab v := continuous_pi fun k => (hab k).1.domRestrict
  have hm : ∀ u w : M.V, M.ab (u * w : M.V) = M.ab u + M.ab w := fun u w => OpenGroupFoxCalculus.abelianCoords_mul hab u.2 w.2
  have h1 : M.ab (1 : M.V) = 0 := OpenGroupFoxCalculus.abelianCoords_one hab
  let S : Set M.B := (fun v : M.V => M.ab v) '' {v | φ v = form (fun i => φ (s i)) (M.ab v)}
  have hS : IsClosed S :=
    (((isClosed_eq hφ.1 ((AbsoluteGrothendieck.TransportRankOne.Pair.continuous_form_right _).comp hc)).isCompact).image hc).isClosed
  have s0 : (0 : M.B) ∈ S := ⟨1, by simp only [Set.mem_ofPred_eq, h0 1 h1, h1]; simp [form], h1⟩
  have sa : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
    refine ⟨u * w, ?_, hm u w⟩
    rw [Set.mem_ofPred_eq] at hu hw ⊢
    rw [hφ.2, hm, AbsoluteGrothendieck.TransportRankOne.Pair.form_map_add, ← hu, ← hw]
  have s1 : ∀ i (a : ℤ_[p]), (Pi.single i a : M.B) ∈ S := fun i a => by
    refine PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => (Pi.single i a : M.B) ∈ S) a
      (hS.preimage (continuous_single i)) fun k => ?_
    induction k with
    | zero => simpa using s0
    | succ k ih =>
      rw [Nat.cast_succ, Pi.single_add]
      exact sa _ ih _ ⟨s i, by rw [Set.mem_ofPred_eq, hs, AbsoluteGrothendieck.W77.FormDecomposition.form_single_one₆], hs i⟩
  have s2 : M.ab v ∈ S := by
    rw [← Finset.univ_sum_single (M.ab v)]
    exact Finset.sum_induction _ (· ∈ S) (fun a b ha hb => sa a ha b hb) s0 fun i _ => s1 i _
  obtain ⟨u, hu, e⟩ := s2
  have e' : M.ab u = M.ab v := e
  have e1 := hm u (u⁻¹ * v)
  rw [mul_inv_cancel_left, e', left_eq_add] at e1
  have e2 := hφ.2 u (u⁻¹ * v)
  rw [mul_inv_cancel_left, h0 _ e1, add_zero] at e2
  rw [e2, ← e']
  exact hu

theorem not_exists_top_le_cyc₂_atEveryPrime (X : CtxAtEveryPrime p) : ¬ ∃ c : X.F, (⊤ : Subgroup X.F) ≤ Cyc c := by
  rintro ⟨c, hc⟩
  obtain ⟨l, m, hl, hm, e⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p X.hyp.2.1
  have cl : Continuous l := continuousOn_univ.1 hl.1
  have cm : Continuous m := continuousOn_univ.1 hm.1
  have key : ∀ (l : X.F → ℤ_[p]), IsHom p ⊤ l → ∀ k : ℤ, l (c ^ k) = k * l c := fun l hl k => by
    have := map_zpow (MonoidHom.mk' (fun x => Multiplicative.ofAdd (l x)) fun a b => by
      rw [hl.2 a trivial b trivial, ofAdd_add]) c k
    simpa using congrArg Multiplicative.toAdd this
  have k2 : ∀ x y : X.F, l x * m y - l y * m x = 0 := by
    have hcl : IsClosed {q : X.F × X.F | l q.1 * m q.2 - l q.2 * m q.1 = 0} := isClosed_eq (by fun_prop) continuous_const
    intro x y
    have : (x, y) ∈ closure ((Subgroup.zpowers c : Set X.F) ×ˢ (Subgroup.zpowers c : Set X.F)) := by
      rw [closure_prod_eq]
      exact ⟨hc trivial, hc trivial⟩
    refine closure_minimal (t := {q : X.F × X.F | l q.1 * m q.2 - l q.2 * m q.1 = 0}) ?_ hcl this
    rintro ⟨_, _⟩ ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    simp only [Set.mem_ofPred_eq, key l hl, key m hm]
    ring
  simp [AbsoluteGrothendieck.SecondMomentModules.om, k2] at e
variable (p)

theorem smallSubgroupCleanQuotientRankThree_holds₂_atEveryPrime : LevelTower.SmallSubgroupCleanQuotientRankGeThreeAtEveryPrime p := by
  intro X
  obtain ⟨U, ⟨-, hU⟩, φ, hφ, hi⟩ := DeterminantFactorization.weightOneHomClosed_holds₂_atEveryPrime p X.H0 X.F X.ρ X.g X.α X.β X.hyp.1 X.hyp.2.1 X.hyp.2.2 X.w01 ⊤
    isClosed_univ (not_exists_top_le_cyc₂_atEveryPrime X) {U | U.Normal ∧ IsOpen (U : Set X.F)} ⟨fun _ h => h, fun W hW => by
      obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW W.one_mem
      exact ⟨K.toSubgroup, ⟨K.isNormal', K.isOpen'⟩, hK⟩⟩ 3
  refine ⟨U, hU, ?_⟩
  rintro _ hV hle M rfl hM
  obtain ⟨-, -, act, c, up, U', hP, -, -⟩ := exists_pair_foxDerivationMatrix₂_atEveryPrime M
  choose s hs1 hs2 using fun i : Fin M.h => hP.2.2.2.1 (Pi.single i 1)
  have hw := fun i => AbsoluteGrothendieck.TransportRankOne.Cof.restrict_mem_weightHom_of_le X.ρ hle 1 (φ i) (hφ i).1
  have hf := fun i => hom_eq_form_ab_of_kills_ker_atEveryPrime M _ (hw i).choose_spec.2.2.1 (fun v hv => (hM v).1 hv _ (hw i))
    (fun k => ⟨s k, hs1 k⟩) hs2
  have hli : LinearIndependent ℂ_[p] fun (i : Fin 3) (k : Fin M.h) => φ i ⟨s k, hle (hs1 k)⟩ := by
    refine Fintype.linearIndependent_iff.2 fun r hr => congrFun (hi r fun u _ => ?_)
    have := M.V.quotient_finite_of_isOpen hV
    have : M.V.FiniteIndex := M.V.finiteIndex_of_finite_quotient
    obtain ⟨n, hn, -, hu⟩ := M.V.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero (u : X.F)
    have e1 : ∑ i, r i * φ i (u ^ n) = 0 := by
      have := AbsoluteGrothendieck.W77.FormDecomposition.form_sum_smul₄ r (fun i k => φ i ⟨s k, hle (hs1 k)⟩) (M.ab ((u : X.F) ^ n))
      rw [hr] at this
      rw [← show form (0 : Fin M.h → ℂ_[p]) (M.ab ((u : X.F) ^ n)) = 0 by simp [form], this]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (hf i ⟨_, hu⟩)
    have e2 : ∀ i, φ i (u ^ n) = n * φ i u := fun i => by
      have := map_pow (MonoidHom.mk' (fun x => Multiplicative.ofAdd (φ i x)) fun a b => by
        rw [(hφ i).1.choose_spec.2.2.1.2 a b, ofAdd_add]) u n
      simpa using congrArg Multiplicative.toAdd this
    simp only [e2, mul_left_comm _ (n : ℂ_[p]), ← Finset.mul_sum] at e1
    exact (mul_eq_zero.1 e1).resolve_left (Nat.cast_ne_zero.2 hn.ne')
  simpa using hli.fintype_card_le_finrank

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.UniversalNorms
