import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.AbelConverse.CuspRelations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants


namespace AbsoluteGrothendieck.LevelTower.AbelConverse
open AbsoluteGrothendieck.PointsSpecialisationsForms AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ab_indep_atEveryPrime : ∀ (X : CtxAtEveryPrime p) (M : L0.ModAtEveryPrime X), M.IsFull →
    ∀ (g' n' : ℕ) (α' β' : Fin g' → M.V) (y : Fin n' → M.V), MarkSys p α' β' y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y →
    ∀ s : Fin n' → ℤ_[p], ∑ e, s e • M.ab (y e : X.F) = 0 → ∀ e e', s e = s e' := by
  classical
  intro X M hFull g' n' α' β' y hMS hCO s hs e e'
  obtain ⟨hVo, -, act, -, -, -, hPairStatement, -⟩ := M.ex
  have : CompactSpace M.V := isCompact_iff_compactSpace.mp (M.V.isClosed_of_isOpen hVo).isCompact
  obtain ⟨H1, h1, ρ1, hρ, hM1, -, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup_atEveryPrime p X.H0 X.F X.ρ X.g X.n X.α X.β X.x X.hyp
    M.V g' n' α' β' y hVo hMS hCO
  choose E hEc hE1 hEσ using hM1.2.2
  obtain ⟨v, hv⟩ : ∃ v : M.V, v = (List.ofFn fun j => E j (Multiplicative.ofAdd (s j))).prod := ⟨_, rfl⟩
  have habv : M.ab (v : X.F) = 0 := by
    funext i
    obtain ⟨hcont, hadd⟩ := hPairStatement.2.2.1 i
    let l : M.V → ℤ_[p] := fun u => M.ab (u : X.F) i
    have hlc : Continuous l := hcont.comp_continuous continuous_subtype_val (fun u => u.2)
    have hla : ∀ a b : M.V, l (a * b) = l a + l b := fun a b => hadd _ a.2 _ b.2
    have h2 := additive_map_list_ofFn_prod l hla (map_one_eq_zero_of_map_mul_eq_add l hla) (fun j => E j (Multiplicative.ofAdd (s j)))
    have h3 : ∀ j, l (E j (Multiplicative.ofAdd (s j))) = s j * M.ab (y j : X.F) i := fun j => by
      rw [continuous_hom_comp_ofAdd_eq_mul hlc hla _ (hEc j), hE1]
    show l v = 0
    rw [hv, h2, Finset.sum_congr rfl fun j _ => h3 j]
    have := congrFun hs i
    simpa [Finset.sum_apply] using this
  have hp3 : 2 ≤ p := by
    have := X.hyp.1.1; have := (Fact.out : p.Prime).two_le; omega
  have hH1o : IsOpen (H1 : Set (padicInertiaSubgroup p)) := hM1.1.2.1
  have key : ∀ φ : M.V → ℂ_[p], isContinuousHomToCp p M.V φ → φ v = 0 := by
    intro φ hφ
    obtain ⟨H, hHo, hH0, -, hdec⟩ := X.hyp.1.2.2.2.2.2 M.V hVo
    obtain ⟨m, c, ψ, k, hψ, rfl⟩ := hdec φ hφ
    show ∑ i, c i * ψ i v = 0
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
    by_cases hz : ψ i = 0
    · simp [hz]
    rcases X.w01 M.V H (k i) (ψ i) hVo hHo hH0 hz (hψ i) with hk | hk
    · have hy : ∀ j, ψ i (y j) = 0 := by
        intro j
        refine AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.eq_zero_of_tateTwist_invariant_atEveryPrime hp3 (H ⊓ H1) (hHo.inter hH1o) (m := -1) (by norm_num) _ ?_
        intro u hu
        obtain ⟨huH, huH1⟩ := Subgroup.mem_inf.1 hu
        obtain ⟨t, ht⟩ := hEσ j ⟨u, huH1⟩
        have hmem : X.ρ ⟨u, hH0 huH⟩ (y j : X.F) ∈ M.V := by
          have h2 := (ρ1 ⟨u, huH1⟩ (y j)).2
          rw [hρ] at h2
          exact h2
        have he := (hψ i).2 ⟨u, hH0 huH⟩ huH (y j) hmem
        have heq : (⟨X.ρ ⟨u, hH0 huH⟩ (y j : X.F), hmem⟩ : M.V) = ρ1 ⟨u, huH1⟩ (y j) :=
          Subtype.ext (hρ ⟨u, huH1⟩ (y j)).symm
        rw [heq, ht, additive_map_conj _ (hψ i).1.2, continuous_hom_comp_ofAdd_eq_zc_mul (hψ i).1.1 (hψ i).1.2 _ (hEc j), hE1, hk,
          zpow_zero, Units.val_one, AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.rankOneBaseCp_iota, (GaussFieldAbelConverse.zc p).map_one, one_mul] at he
        have he' : u • ψ i (y j) = GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p u) * ψ i (y j) := he.symm
        rw [he', ← mul_assoc, ← (GaussFieldAbelConverse.zc p).map_mul, zpow_neg_one,
          show inertiaCyclotomicCharVal p u = ((inertiaCyclotomicChar p u : ℤ_[p]ˣ) : ℤ_[p]) from rfl, Units.inv_mul,
          (GaussFieldAbelConverse.zc p).map_one, one_mul]
      rw [hv, additive_map_list_ofFn_prod (ψ i) (hψ i).1.2 (map_one_eq_zero_of_map_mul_eq_add _ (hψ i).1.2)]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [continuous_hom_comp_ofAdd_eq_zc_mul (hψ i).1.1 (hψ i).1.2 _ (hEc j), hE1, hy j, mul_zero]
    · exact (hFull v).1 habv (ψ i) ⟨H, hHo, hH0, by rw [← hk]; exact hψ i⟩
  by_cases hee : e = e'
  · rw [hee]
  obtain ⟨l, hl, hlx⟩ := AbsoluteGrothendieck.DeterminantFactorization.De.exists_isHom_cusp_values_of_sum_eq_zero hMS (Pi.single e 1 - Pi.single e' 1)
    (by simp [Finset.sum_sub_distrib])
  obtain ⟨hlc, hla⟩ := AbsoluteGrothendieck.DeterminantFactorization.De.continuous_and_map_mul_of_isHom_top hl
  have hza : ∀ a b : M.V, GaussFieldAbelConverse.zc p (l (a * b)) = GaussFieldAbelConverse.zc p (l a) + GaussFieldAbelConverse.zc p (l b) := fun a b => by
    rw [hla, map_add]
  have h0 := key (fun u => GaussFieldAbelConverse.zc p (l u)) ⟨continuous_zc_genusZero.comp hlc, hza⟩
  have h2 : ∀ j, GaussFieldAbelConverse.zc p (l (E j (Multiplicative.ofAdd (s j)))) =
      GaussFieldAbelConverse.zc p (s j * (Pi.single e 1 - Pi.single e' 1 : Fin n' → ℤ_[p]) j) := fun j => by
    rw [continuous_hom_comp_ofAdd_eq_mul hlc hla _ (hEc j), hE1, hlx]
  rw [hv, additive_map_list_ofFn_prod (fun u => GaussFieldAbelConverse.zc p (l u)) hza
    (map_one_eq_zero_of_map_mul_eq_add (fun u => GaussFieldAbelConverse.zc p (l u)) hza), Finset.sum_congr rfl fun j _ => h2 j,
    ← map_sum, ← (GaussFieldAbelConverse.zc p).map_zero] at h0
  have h3 := zc_injective_genusZero h0
  simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply] at h3
  linear_combination h3

end

end AbsoluteGrothendieck.LevelTower.AbelConverse
