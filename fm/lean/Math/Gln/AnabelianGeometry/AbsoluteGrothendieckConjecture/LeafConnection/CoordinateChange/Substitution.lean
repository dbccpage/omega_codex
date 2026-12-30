import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.Specialisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.GaussNormReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem hasSubst_X_mvPowerSeries (i : Fin (m + 1)) : PowerSeries.HasSubst (X i : PS m CC) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by simp)

theorem inVariable_map_mul (i : Fin (m + 1)) (f g : PowerSeries CC) : (inV i (f * g) : PS m CC) = inV i f * inV i g :=
  PowerSeries.subst_mul (hasSubst_X_mvPowerSeries i) f g

theorem inV_C (i : Fin (m + 1)) (c : CC) : (inV i (PowerSeries.C c) : PS m CC) = C c :=
  PowerSeries.subst_C c

theorem inV_X (i : Fin (m + 1)) : (inV i (PowerSeries.X : PowerSeries CC) : PS m CC) = X i :=
  PowerSeries.subst_X (hasSubst_X_mvPowerSeries i)

theorem inVariable_one (i : Fin (m + 1)) : (inV i (1 : PowerSeries CC) : PS m CC) = 1 := by
  rw [← map_one (PowerSeries.C (R := CC)), inV_C, map_one]

theorem sb_sb_eq_sb_subst {u l : Fin (m + 1) → PowerSeries CC} (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (hl : ∀ i, PowerSeries.constantCoeff (l i) = 0) (f : PS m CC) :
    sb u (sb l f) = sb (fun i => PowerSeries.subst (u i) (l i)) f := by
  rw [coordSubst_eq_subst, coordSubst_eq_subst, coordSubst_eq_subst, subst_comp_subst_apply (nu_hasSubst hl) (nu_hasSubst hu)]
  congr 1
  funext i
  exact coordSubst_inVariable hu i (l i)

theorem twist_eq_coordSubst_map (γ : CC →+* CC) (c : Fin (m + 1) → CC) (f : PS m CC) :
    tw γ c f = sb (fun i => PowerSeries.C (c i) * PowerSeries.X) (MvPowerSeries.map γ f) := by
  have e : tw γ c f = rescale c (MvPowerSeries.map γ f) := by
    ext I
    rw [coeff_seriesTwist, coeff_rescale, Finsupp.prod_fintype _ _ (fun i => pow_zero _), coeff_map]
  rw [e, rescale_eq_subst, coordSubst_eq_subst]
  congr 1
  funext i
  simp only [nuZ, inVariable_map_mul, inV_C, inV_X, Pi.smul_apply', smul_eq_C_mul]

theorem map_inV (γ : CC →+* CC) (i : Fin (m + 1)) (g : PowerSeries CC) :
    MvPowerSeries.map γ (inV i g : PS m CC) = inV i (PowerSeries.map γ g) := by
  ext I
  rw [coeff_map, coeff_inVariable₂, coeff_inVariable₂]
  split_ifs <;> simp

theorem map_sb_eq_sb_map (γ : CC →+* CC) {l : Fin (m + 1) → PowerSeries CC}
    (hl : ∀ i, PowerSeries.constantCoeff (l i) = 0) (f : PS m CC) :
    MvPowerSeries.map γ (sb l f) = sb (fun i => PowerSeries.map γ (l i)) (MvPowerSeries.map γ f) := by
  rw [coordSubst_eq_subst, coordSubst_eq_subst, map_subst (nu_hasSubst hl)]
  congr 1
  funext i
  exact map_inV γ i (l i)

theorem constantCoeff_map_eq_zero (γ : CC →+* CC) {g : PowerSeries CC} (h : PowerSeries.constantCoeff g = 0) :
    PowerSeries.constantCoeff (PowerSeries.map γ g) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, h, map_zero]

theorem subst_C_mul_X₂ (c : CC) {g : PowerSeries CC} (h : PowerSeries.constantCoeff g = 0) :
    PowerSeries.subst g (PowerSeries.C c * PowerSeries.X) = PowerSeries.C c * g := by
  have hg := PowerSeries.HasSubst.of_constantCoeff_zero' h
  rw [PowerSeries.subst_mul hg, PowerSeries.subst_C, PowerSeries.subst_X hg]
  rfl

theorem coordSubst_twist (γ : CC →+* CC) (c : Fin (m + 1) → CC) {u l : Fin (m + 1) → PowerSeries CC}
    (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0) (hl : ∀ i, PowerSeries.constantCoeff (l i) = 0)
    (e : ∀ i, PowerSeries.subst (u i) (PowerSeries.map γ (l i)) = PowerSeries.C (c i) * l i) (f : PS m CC) :
    sb l (tw γ c f) = sb u (MvPowerSeries.map γ (sb l f)) := by
  rw [twist_eq_coordSubst_map, map_sb_eq_sb_map γ hl, sb_sb_eq_sb_subst hl (fun i => by simp), sb_sb_eq_sb_subst hu fun i => constantCoeff_map_eq_zero γ (hl i)]
  congr 1
  funext i
  rw [e, subst_C_mul_X₂ _ (hl i)]

theorem sp_sb_comm (a : Fin m → ℕ∞) {l : Fin (m + 1) → PowerSeries CC}
    (hl : ∀ i, PowerSeries.constantCoeff (l i) = 0) (f : PS m CC) : sp a (sb l f) = sb l (sp a f) := by
  rw [specialize_eq_twist, specialize_eq_twist, coordSubst_twist (RingHom.id CC) (specializationFactors a) (u := fun i => PowerSeries.C (specializationFactors a i) * PowerSeries.X)
    (fun i => by simp) hl, twist_eq_coordSubst_map]
  intro i
  have h : (specializationFactors a i : CC) = 0 ∨ (specializationFactors a i : CC) = 1 := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [specializationFactors]
    · simp only [specializationFactors, Fin.cons_succ]; split_ifs <;> simp
  rw [PowerSeries.map_id]
  rcases h with h | h <;> rw [h]
  · simp only [map_zero, zero_mul, id]
    exact PowerSeries.subst_zero_of_constantCoeff_zero (hl i)
  · simp only [map_one, one_mul, id]
    exact PowerSeries.X_subst _

theorem pderiv_inV (i j : Fin (m + 1)) (g : PowerSeries CC) :
    pderiv (R := CC) i (inV j g : PS m CC) = if j = i then inV j (PowerSeries.derivative (R := CC) g) else 0 := by
  have h := SenFunctionGaussPoints.U.SubstChainRule.pderiv_subst_eq_sum (hasSubst_X_mvPowerSeries (CC := CC) j).const g i
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  refine h.trans ?_
  split_ifs with e
  · subst e
    rw [pderiv_X_self, mul_one]
    rfl
  · rw [pderiv_X_of_ne e, mul_zero]

theorem pderiv_sb_chain_rule {l : Fin (m + 1) → PowerSeries CC} (hl : ∀ i, PowerSeries.constantCoeff (l i) = 0)
    (i : Fin (m + 1)) (f : PS m CC) :
    pderiv (R := CC) i (sb l f) = sb l (pderiv (R := CC) i f) * inV i (PowerSeries.derivative (R := CC) (l i)) := by
  rw [coordSubst_eq_subst, SenFunctionGaussPoints.U.SubstChainRule.pderiv_subst_eq_sum (nu_hasSubst hl), Finset.sum_eq_single i]
  · rw [nuZ, pderiv_inV, if_pos rfl]
    rfl
  · intro j _ hj
    rw [nuZ, pderiv_inV, if_neg hj, mul_zero]
  · simp

theorem euler_sb_newCoords {l dd : Fin (m + 1) → PowerSeries CC} (hl : ∀ i, PowerSeries.constantCoeff (l i) = 0)
    (hd : ∀ i, dd i * PowerSeries.derivative (R := CC) (l i) = 1) (w : Fin (m + 1) → ℤ) (f : PS m CC) :
    ∑ i, inV i (PowerSeries.C (w i : CC) * l i * dd i) * pderiv (R := CC) i (sb l f) = sb l (WeightedEulerOperator w f) := by
  rw [euler_eq_sum_pderiv, ← coordSubstHom_apply hl (∑ _, _), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (inV i (dd i) : PS m CC) * inV i (PowerSeries.derivative (R := CC) (l i)) = 1 := by
    rw [← inVariable_map_mul, hd, inVariable_one]
  rw [coordSubstHom_apply, coordSubst_mul hl, coordSubst_mul hl, coordSubst_C, coordSubst_X hl, pderiv_sb_chain_rule hl, inVariable_map_mul, inVariable_map_mul, inV_C]
  linear_combination (C (w i : CC) * inV i (l i) * sb l (pderiv (R := CC) i f)) * e

theorem polyradiusGaussNorm_le_of_Le [IsUltrametricDist CC] {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) {g : PS m CC} {K : ℝ}
    (h : HasGaussNormLe r g K) : polyradiusGaussNorm r g ≤ K :=
  polyradiusGaussNorm_le_of_forall_le (Le_nonneg hr h) fun t => by rw [finsupp_prod_pow_eq_prod]; exact h.2 t

theorem Le_of_polyradiusGaussNorm_le [IsUltrametricDist CC] {r : Fin (m + 1) → ℝ} {g : PS m CC} {K : ℝ} (h : IsRestricted r g)
    (hK : polyradiusGaussNorm r g ≤ K) : HasGaussNormLe r g K :=
  ⟨h, fun t => by rw [← finsupp_prod_pow_eq_prod]; exact (norm_coeff_mul_le_polyradiusGaussNorm h t).trans hK⟩

theorem prod_pow_finsupp_single₂ (r : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (n : ℕ) :
    ∏ j, r j ^ (Finsupp.single i n : Fin (m + 1) →₀ ℕ) j = r i ^ n := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [Finsupp.single_eq_of_ne hj, pow_zero]
  · simp

theorem coeff_single_inVariable (i : Fin (m + 1)) (n : ℕ) (g : PowerSeries CC) :
    coeff (Finsupp.single i n) (inV i g : PS m CC) = PowerSeries.coeff n g := by
  rw [coeff_inVariable₂]
  simp

theorem boundedOnClosedDisc_of_Le_inVariable {r : Fin (m + 1) → ℝ} {i : Fin (m + 1)} {g : PowerSeries CC} {K : ℝ}
    (h : HasGaussNormLe r (inV i g) K) : BoundedOnClosedDisc (r i) g K := by
  refine ⟨?_, fun n => ?_⟩
  · have h1 := h.1.comp (Finsupp.single_injective i).tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp, finsupp_prod_pow_eq_prod, prod_pow_finsupp_single₂, coeff_single_inVariable]
  · simpa only [prod_pow_finsupp_single₂, coeff_single_inVariable] using h.2 (Finsupp.single i n)

theorem Le_inVariable_of_boundedOnClosedDisc {r : Fin (m + 1) → ℝ} {i : Fin (m + 1)} {g : PowerSeries CC} {K : ℝ}
    (h : BoundedOnClosedDisc (r i) g K) : HasGaussNormLe r (inV i g) K := by
  have hK : 0 ≤ K := le_trans (by simp) (h.2 0)
  have key : ∀ I : Fin (m + 1) →₀ ℕ, (∃ n, I = Finsupp.single i n) ∨ coeff I (inV i g : PS m CC) = 0 := fun I => by
    by_cases e : I = Finsupp.single i (I i)
    · exact Or.inl ⟨_, e⟩
    · right; rw [coeff_inVariable₂, if_neg e]
  refine ⟨?_, fun I => ?_⟩
  · have h1 := h.1
    rw [← Nat.cofinite_eq_atTop] at h1
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h2 := Metric.tendsto_nhds.1 h1 ε hε
    rw [eventually_cofinite] at h2 ⊢
    refine (h2.image (Finsupp.single i)).subset fun I hI => ?_
    rcases key I with ⟨n, rfl⟩ | e
    · refine ⟨n, ?_, rfl⟩
      simpa only [Set.mem_setOf_eq, finsupp_prod_pow_eq_prod, prod_pow_finsupp_single₂, coeff_single_inVariable] using hI
    · exact absurd (by simpa [e] using hε) hI
  · rcases key I with ⟨n, rfl⟩ | e
    · simpa only [prod_pow_finsupp_single₂, coeff_single_inVariable] using h.2 n
    · simpa [e] using hK

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
