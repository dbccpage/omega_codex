import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LeafModuleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Stability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CosetComponents
import Mathlib.RingTheory.MvPowerSeries.Rename

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf Filter Topology
noncomputable section
open AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m m' h : ℕ}
  (e : Fin (m + 1) ↪ Fin (m' + 1))

theorem ex_prod {X : Type} [CommMonoid X] (F : Fin (m' + 1) → ℕ → X) (hF : ∀ i, F i 0 = 1)
    (I : Fin (m + 1) →₀ ℕ) : ∏ i, F i (Finsupp.embDomain e I i) = ∏ i, F (e i) (I i) :=
  (Fintype.prod_of_injective e e.injective _ _
    (fun i hi => by rw [Finsupp.embDomain_of_notMem_range _ _ _ hi, hF])
    (fun i => by rw [Finsupp.embDomain_apply_self])).symm

theorem ex_cases (I : Fin (m' + 1) →₀ ℕ) : (∃ J, I = Finsupp.embDomain e J) ∨
    ((∃ i, i ∉ Set.range e ∧ I i ≠ 0) ∧ ∀ f : PS m CC, coeff I (rename e f) = 0) := by
  by_cases hI : I ∈ Set.range (Finsupp.mapDomain e : (Fin (m + 1) →₀ ℕ) → _)
  · obtain ⟨J, rfl⟩ := hI
    exact Or.inl ⟨J, (Finsupp.embDomain_eq_mapDomain _ _).symm⟩
  · refine Or.inr ⟨?_, fun f => coeff_rename_eq_zero _ f hI⟩
    rw [Finsupp.mem_range_mapDomain_iff _ e.injective] at hI
    push Not at hI
    exact hI

theorem ex_kill_ex (y : Fin (m' + 1) → CC) : killCompl e (ex y : PS m' CC) = ex fun i => y (e i) := by
  ext I
  rw [coeff_killCompl, coeff_expSeries, coeff_expSeries]
  exact ex_prod e (fun i n => y i ^ n / (n.factorial : CC)) (by simp) I

theorem rename_exp (y : Fin (m' + 1) → CC) (hy : ∀ i, i ∉ Set.range e → y i = 0) :
    rename e (ex (fun i => y (e i)) : PS m CC) = ex y := by
  ext I
  rcases ex_cases (CC := CC) e I with ⟨J, rfl⟩ | ⟨⟨i, hi, hI⟩, h0⟩
  · rw [coeff_embDomain_rename, ← ex_kill_ex, coeff_killCompl]
  · rw [h0, coeff_expSeries]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hy i hi, zero_pow hI, zero_div])).symm

theorem rename_seriesEuler (w : Fin (m' + 1) → ℤ) (f : PS m CC) :
    rename e (WeightedEulerOperator (fun i => w (e i)) f) = WeightedEulerOperator w (rename e f) := by
  ext I
  rcases ex_cases (CC := CC) e I with ⟨J, rfl⟩ | ⟨-, h0⟩
  · rw [coeff_embDomain_rename, coeff_seriesEuler, coeff_seriesEuler, coeff_embDomain_rename]
    congr 2
    exact Fintype.sum_of_injective e e.injective _ _
      (fun i hi => by rw [Finsupp.embDomain_of_notMem_range _ _ _ hi]; simp)
      (fun i => by rw [Finsupp.embDomain_apply_self])
  · rw [h0, coeff_seriesEuler, h0, mul_zero]

theorem rename_leafRestriction (io : ℂ_[p] →+* CC) (β : Fin (m' + 1) → (Fin h → ℤ_[p]) → CC)
    (hβ : ∀ i, i ∉ Set.range e → β i = 0) (f : GaussPointSenTheory.Stmt.padicComplexPowerSeries p h) :
    rename e (onL io (fun i => β (e i)) f) = onL io β f := by
  rw [rename_eq_subst, onL, subst_comp_subst_apply (onL_hs _) (HasSubst.X_comp _), onL]
  congr 1
  funext l
  rw [← rename_eq_subst, map_sub, map_one,
    rename_exp e (fun i => β i (Pi.single l 1)) fun i hi => by rw [hβ i hi]; rfl]

theorem ex_kill_Le {r : Fin (m' + 1) → ℝ} {g : PS m' CC} {K : ℝ} (hg : HasGaussNormLe r g K) :
    HasGaussNormLe (fun i => r (e i)) (killCompl e g) K := by
  have h1 : ∀ I : Fin (m + 1) →₀ ℕ, ∏ i, r (e i) ^ I i = ∏ i, r i ^ Finsupp.embDomain e I i := fun I =>
    (ex_prod e (fun i n => r i ^ n) (by simp) I).symm
  refine ⟨?_, fun I => ?_⟩
  · refine (hg.1.comp (Finsupp.embDomain_injective e).tendsto_cofinite).congr fun I => ?_
    simp only [Function.comp_apply, finsupp_prod_pow_eq_prod, coeff_killCompl, h1]
  · rw [coeff_killCompl, h1]; exact hg.2 _

theorem le_rename {r : Fin (m' + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) {g : PS m CC} {K : ℝ}
    (hg : HasGaussNormLe (fun i => r (e i)) g K) : HasGaussNormLe r (rename e g) K := by
  have h1 : ∀ I : Fin (m + 1) →₀ ℕ, ∏ i, r (e i) ^ I i = ∏ i, r i ^ Finsupp.embDomain e I i := fun I =>
    (ex_prod e (fun i n => r i ^ n) (by simp) I).symm
  refine ⟨?_, fun I => ?_⟩
  · have h2 := hg.1
    simp only [IsRestricted, finsupp_prod_pow_eq_prod, Metric.tendsto_nhds, Filter.eventually_cofinite] at h2 ⊢
    intro ε hε
    refine ((h2 ε hε).image (Finsupp.embDomain e)).subset fun I hI => ?_
    rcases ex_cases (CC := CC) e I with ⟨J, rfl⟩ | ⟨-, h0⟩
    · refine ⟨J, ?_, rfl⟩
      simpa only [Set.mem_setOf_eq, coeff_embDomain_rename, h1] using hI
    · exact absurd (by simpa [h0] using hε) hI
  · rcases ex_cases (CC := CC) e I with ⟨J, rfl⟩ | ⟨-, h0⟩
    · rw [coeff_embDomain_rename, ← h1]; exact hg.2 _
    · rw [h0, norm_zero, zero_mul]; exact Le_nonneg (fun i => hr _) hg

variable [IsUltrametricDist CC] [CharZero CC] {β : Fin (m' + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m' + 1) → ℝ}

theorem holomorphicBound_killCompl (hr : ∀ i, 0 ≤ r i) {g : PS m' CC} {K : ℝ} (hg : HLe β r g K) :
    HLe (fun i => β (e i)) (fun i => r (e i)) (killCompl e g) K := by
  obtain ⟨T, u, rfl, hu⟩ := hg
  rw [map_sum]
  refine HLe_sum (fun i => hr _) _ _ fun a ha => ?_
  rw [map_mul, ex_kill_ex]
  exact HLe_ex (fun i => a (e i)) (ex_kill_Le e (hu a ha))

theorem hle_rename (hβ : ∀ i, i ∉ Set.range e → β i = 0) (hr : ∀ i, 0 ≤ r i) {g : PS m CC} {K : ℝ}
    (hg : HLe (fun i => β (e i)) (fun i => r (e i)) g K) : HLe β r (rename e g) K := by
  obtain ⟨T, u, rfl, hu⟩ := hg
  rw [map_sum]
  refine HLe_sum hr _ _ fun a ha => ?_
  have h1 := rename_exp e (fun i => β i (Function.extend e a 0 i)) fun i hi => by rw [hβ i hi]; rfl
  simp only [e.injective.extend_apply] at h1
  rw [map_mul, h1]
  exact HLe_ex _ (le_rename e hr (hu a ha))

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
