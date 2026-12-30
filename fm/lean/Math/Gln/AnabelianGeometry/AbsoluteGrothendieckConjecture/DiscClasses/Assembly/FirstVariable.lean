import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Assembly.Representatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafRestriction

namespace AbsoluteGrothendieck.DiscClassDeformation.Top
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.GaussPointSenTheory.Stmt
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h : ℕ}

def firstVarEmbedding : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
def killSecondVar : PS 1 CC →ₐ[CC] PS 0 CC := MvPowerSeries.killCompl firstVarEmbedding

theorem embDomain_firstVarEmbedding_zero (I : Fin 1 →₀ ℕ) : Finsupp.embDomain firstVarEmbedding I 0 = I 0 := Finsupp.embDomain_apply_self firstVarEmbedding I 0
theorem embDomain_firstVarEmbedding_one (I : Fin 1 →₀ ℕ) : Finsupp.embDomain firstVarEmbedding I 1 = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨i, hi⟩; exact absurd (show (0 : Fin 2) = 1 from hi) (by decide))
theorem coeff_restrictFirst (g : PS 1 CC) (I : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff I (killSecondVar g) = MvPowerSeries.coeff (Finsupp.embDomain firstVarEmbedding I) g := rfl

theorem restrictFirst_ex (y : Fin 2 → CC) : killSecondVar (ex y : PS 1 CC) = ex fun _ => y 0 := by
  ext I
  rw [coeff_restrictFirst, OpenSubgroupModule.GaussPointLeaf.coeff_expSeries, OpenSubgroupModule.GaussPointLeaf.coeff_expSeries, Fin.prod_univ_two, embDomain_firstVarEmbedding_zero, embDomain_firstVarEmbedding_one]
  simp

theorem restrictFirst_euler (b : ℤ) (g : PS 1 CC) : killSecondVar (WeightedEulerOperator ![1, b] g) = WeightedEulerOperator ![1] (killSecondVar g) := by
  ext I
  rw [coeff_restrictFirst, OpenSubgroupModule.GaussPointLeaf.coeff_seriesEuler, OpenSubgroupModule.GaussPointLeaf.coeff_seriesEuler, Fin.sum_univ_two, embDomain_firstVarEmbedding_zero, embDomain_firstVarEmbedding_one, coeff_restrictFirst]
  simp

theorem Le_restrictFirst {r : Fin 2 → ℝ} {g : PS 1 CC} {K : ℝ} (hg : HasGaussNormLe r g K) : HasGaussNormLe ![r 0] (killSecondVar g) K := by
  have e : ∀ I : Fin 1 →₀ ℕ, ∏ i, (![r 0] : Fin 1 → ℝ) i ^ I i = ∏ i, r i ^ Finsupp.embDomain firstVarEmbedding I i := fun I => by
    rw [Fin.prod_univ_two, embDomain_firstVarEmbedding_zero, embDomain_firstVarEmbedding_one]
    simp
  refine ⟨?_, fun I => by rw [coeff_restrictFirst, e]; exact hg.2 _⟩
  have h1 := hg.1
  unfold MvPowerSeries.IsRestricted at h1 ⊢
  have h2 := h1.comp (Finsupp.embDomain_injective firstVarEmbedding).tendsto_cofinite
  refine h2.congr fun I => ?_
  rw [Function.comp_apply, OpenSubgroupModule.CoboundaryClassNorm.finsupp_prod_pow_eq_prod, OpenSubgroupModule.CoboundaryClassNorm.finsupp_prod_pow_eq_prod, e, coeff_restrictFirst]

theorem HLe_restrictFirst [IsUltrametricDist CC] {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ} (hr : 0 ≤ r 0)
    {g : PS 1 CC} {K : ℝ} (hg : HLe β r g K) : HLe ![β 0] ![r 0] (killSecondVar g) K := by
  classical
  obtain ⟨T, v, rfl, hv⟩ := hg
  rw [map_sum]
  induction T using Finset.induction_on with
  | empty => simpa using OpenSubgroupModule.CoboundaryClassNorm.HLe_zero
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, map_mul, restrictFirst_ex]
    have h1 := OpenSubgroupModule.CoboundaryClassNorm.HLe_ex (β := ![β 0]) (fun _ => a 0) (Le_restrictFirst (hv a (Finset.mem_insert_self _ _)))
    have h2 := ih fun b hb => hv b (Finset.mem_insert_of_mem hb)
    have h3 := OpenSubgroupModule.CoboundaryClassNorm.HLe_add (fun i => by fin_cases i; exact hr) h1 h2
    rw [max_self] at h3
    have e : (fun i : Fin 1 => (![β 0] : Fin 1 → (Fin h → ℤ_[p]) → CC) i (a 0)) = fun _ => β 0 (a 0) := by
      funext i; fin_cases i; rfl
    rwa [e] at h3

theorem onL_eq_restrictFirst_onL (io : ℂ_[p] →+* CC) (β : Fin 2 → (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) :
    onL io ![β 0] f = killSecondVar (onL io β f) := by
  ext I
  unfold onL
  rw [coeff_restrictFirst, MvPowerSeries.coeff_subst (OpenSubgroupModule.GaussPointLeaf.onL_hs β),
    MvPowerSeries.coeff_subst (OpenSubgroupModule.GaussPointLeaf.onL_hs ![β 0])]
  refine finsum_congr fun d => ?_
  rw [← coeff_restrictFirst, map_finsuppProd killSecondVar]
  congr 2
  refine Finsupp.prod_congr fun l _ => ?_
  rw [map_pow, map_sub, map_one, restrictFirst_ex]
  congr 3
  funext i; fin_cases i; rfl

end
end AbsoluteGrothendieck.DiscClassDeformation.Top
