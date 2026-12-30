import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.ResiduePermutation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.WhittakerLevelInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

theorem mirabolicHecke_level_invariant (K : AdelicBasicFacts) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {i : ℕ} (hi : i ≤ J) {M' : (Ad k)ˣ} (hε : ‖pv u M'.val‖ < 1)
    {F : G k (J + 1) → ℂ} (hF : K1F u M' F) {κ : GL (Fin (J + 1)) (u.adicCompletion k)} (hκ : K1 u M' κ) (g : G k (J + 1)) :
    IwahoriHeckeOperator₇ u ϖ i F (g * finitePlaceEmbedding u κ) = IwahoriHeckeOperator₇ u ϖ i F g := by
  choose σ hσ using step K hϖ hi hε hF hκ
  have : Finite (𝓞 k ⧸ u.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ u.ne_bot
  have inj : Function.Injective σ := fun c₁ c₂ e =>
    rel_inj K.bas K.cmp K.q1 hϖ hε hκ (hσ c₁).2 (e ▸ (hσ c₂).2)
  have bij := Finite.injective_iff_bijective.1 inj
  rw [mirabolicHecke_eq_finsum K.cmp ϖ i F g, ← finsum_comp_equiv (Equiv.ofBijective σ bij)]
  unfold IwahoriHeckeOperator₇
  exact finsum_congr fun c => (hσ c).1 g

theorem orb_fin (K : AdelicBasicFacts) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {i : ℕ} (hi : i ≤ J) :
    (MulAction.orbit (KO u J) ((blockScalarDiagonal i ϖ : GL (Fin J) _) : _ ⧸ KO u J)).Finite := by
  obtain ⟨U, -, hU⟩ := K.cos k u J i ϖ hϖ hi
  rw [← hU.image_eq]
  refine Set.Finite.image _ ?_
  refine Set.Finite.subset (Set.finite_iUnion fun I : Finset (Fin J) => ((U I).finite_toSet.image fun x => (I, x))) ?_
  rintro ⟨I, x⟩ hx
  exact Set.mem_iUnion.2 ⟨I, x, hx.2, rfl⟩

theorem main : AdelicBasicFactsHold → MirabolicHeckeKeepsCongruenceFixed := by
  intro K k _ _ u J ϖ M' i F hϖ hi hε hF
  have hinv := fun {κ} (hκ : K1 u M' κ) g => mirabolicHecke_level_invariant K hϖ hi hε hF hκ g
  refine ⟨⟨fun x hx hq y => hinv ⟨hx, fun b => ?_⟩ y, fun y g hy => ?_⟩, ?_⟩
  · rw [Matrix.sub_apply, hq (Fin.last J) b (by simp) (Fin.le_last b), Matrix.one_apply, sub_self, norm_zero]
    exact norm_nonneg _
  · have e : y = finitePlaceEmbedding u (gv u y) := by
      refine (K.cmp k _).ext _ _ ?_ fun w => ?_
      · rw [((K.cmp k _).jF u _).1]
        exact Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
      · by_cases hw : w = u
        · subst hw; rw [((K.cmp k _).jF w _).2.1]
        · rw [((K.cmp k _).jF u _).2.2 w hw]; exact hy.2.1 w hw
    rw [e]
    exact hinv ⟨(hy.2.2 u).1, fun b => (hy.2.2 u).2 _ b⟩ g
  · have : Finite (𝓞 k ⧸ u.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ u.ne_bot
    have := Fintype.ofFinite (Fin J → 𝓞 k ⧸ u.asIdeal)
    have hfin := orb_fin K hϖ hi
    have e : IwahoriHeckeOperator₇ u ϖ i F = ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ h ∈ hfin.toFinset, fun g => F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col J (lf u c) * up J.le_succ h.out)) := by
      funext g
      unfold IwahoriHeckeOperator₇
      rw [finsum_eq_sum_of_fintype, Finset.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_apply]
    rw [e]
    refine Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun h _ => Submodule.subset_span ⟨_, ⟨((K.cmp k _).jF u _).1, fun w hw => ?_⟩, rfl⟩
    exact ((K.cmp k _).jF u _).2.2 w (by simpa using hw)

end GeneralLinearForms.Proofs₂.WhittakerLevelInvariance
