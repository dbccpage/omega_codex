import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.SeriesSubstitution.UltrametricSums

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}

theorem inV_single (i : Fin (m + 1)) (g : PowerSeries CC) (n : ℕ) :
    coeff (Finsupp.single i n) (inV i g : PS m CC) = PowerSeries.coeff n g := by
  rw [inV_coeff, if_pos (by simp)]
  simp

theorem inV_cc (i : Fin (m + 1)) (g : PowerSeries CC) :
    constantCoeff (inV i g : PS m CC) = PowerSeries.constantCoeff g := by
  have h := inV_single i g 0
  rwa [Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at h

theorem hasSubst_oneVariableSeries (u : Fin (m + 1) → PowerSeries CC) (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0) :
    HasSubst (fun i => (inV i (u i) : PS m CC)) :=
  hasSubst_of_constantCoeff_zero fun i => by rw [inV_cc, hu]

omit [IsUltrametricDist CC] in
theorem oneVariableSeries_pow (i : Fin (m + 1)) (g : PowerSeries CC) (k : ℕ) :
    (inV i g : PS m CC) ^ k = inV i (g ^ k) :=
  (PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)) g k).symm

theorem coeff_prod_oneVariableSeries (w : Fin (m + 1) → PowerSeries CC) (J : Fin (m + 1) →₀ ℕ) :
    coeff J (∏ i, (inV i (w i) : PS m CC)) = ∏ i, PowerSeries.coeff (J i) (w i) := by
  classical
  rw [coeff_prod]
  obtain ⟨l0, hl0⟩ : ∃ l0 : Fin (m + 1) →₀ (Fin (m + 1) →₀ ℕ), ∀ i, l0 i = Finsupp.single i (J i) :=
    ⟨Finsupp.equivFunOnFinite.symm fun i => Finsupp.single i (J i), fun i => rfl⟩
  have hmem : l0 ∈ Finset.finsuppAntidiag Finset.univ J := by
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    exact (Finset.sum_congr rfl fun i _ => hl0 i).trans (Finsupp.univ_sum_single J)
  rw [Finset.sum_eq_single_of_mem l0 hmem]
  · exact Finset.prod_congr rfl fun i _ => by rw [hl0, inV_single]
  · intro l hl hne
    have hl1 : ∑ i, l i = J := (Finset.mem_finsuppAntidiag.1 hl).1
    by_contra hz
    have h : ∀ i, l i = Finsupp.single i (l i i) := fun i => by
      by_contra hi
      exact hz (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [inV_coeff, if_neg hi]))
    refine hne (Finsupp.ext fun i => ?_)
    have h2 : J i = l i i := by
      rw [← hl1, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_single i (fun j _ hj => ?_) fun hi => absurd (Finset.mem_univ i) hi
      rw [h j, Finsupp.single_apply, if_neg hj]
    rw [hl0, h2]
    exact h i

theorem coeff_finsupp_prod_oneVariableSeries_pow (u : Fin (m + 1) → PowerSeries CC) (I J : Fin (m + 1) →₀ ℕ) :
    coeff J (I.prod fun s e => (inV s (u s) : PS m CC) ^ e) = ∏ i, PowerSeries.coeff (J i) (u i ^ I i) := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), ← coeff_prod_oneVariableSeries]
  simp only [oneVariableSeries_pow]

theorem coeff_sb_eq_finsum (u : Fin (m + 1) → PowerSeries CC) (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (f : PS m CC) (J : Fin (m + 1) →₀ ℕ) :
    coeff J (sb u f) = ∑ᶠ I : Fin (m + 1) →₀ ℕ, coeff I f * ∏ i, PowerSeries.coeff (J i) (u i ^ I i) := by
  unfold sb
  rw [coeff_subst (hasSubst_oneVariableSeries u hu)]
  exact finsum_congr fun I => by rw [smul_eq_mul, coeff_finsupp_prod_oneVariableSeries_pow]

theorem finite_support_coeff_mul_prod_coeff_pow (u : Fin (m + 1) → PowerSeries CC) (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (f : PS m CC) (J : Fin (m + 1) →₀ ℕ) :
    (Function.support fun I : Fin (m + 1) →₀ ℕ =>
      coeff I f * ∏ i, PowerSeries.coeff (J i) (u i ^ I i)).Finite := by
  have h := coeff_subst_finite (hasSubst_oneVariableSeries u hu) f J
  simp only [smul_eq_mul, coeff_finsupp_prod_oneVariableSeries_pow] at h
  exact h

theorem kill_sb_comm (u : Fin (m + 1) → PowerSeries CC) (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (S : Fin (m + 1) → Prop) (f : PS m CC) : kill S (sb u f) = sb u (kill S f) := by
  classical
  ext J
  rw [kill_coeff, coeff_sb_eq_finsum u hu, coeff_sb_eq_finsum u hu]
  split_ifs with hJ
  · refine finsum_congr fun I => ?_
    rw [kill_coeff]
    split_ifs with hI
    · rfl
    · push Not at hI
      obtain ⟨j, hj, hI⟩ := hI
      rw [zero_mul, Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
      rw [hJ j hj, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hu, zero_pow hI]
  · refine (finsum_eq_zero_of_forall_eq_zero fun I => ?_).symm
    rw [kill_coeff]
    split_ifs with hI
    · push Not at hJ
      obtain ⟨j, hj, hJ⟩ := hJ
      rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
      rw [hI j hj, pow_zero, PowerSeries.coeff_one, if_neg hJ]
    · rw [zero_mul]

def oneVariableSubstRingHom (u : Fin (m + 1) → PowerSeries CC) (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0) :
    PS m CC →+* PS m CC := (substAlgHom (R := CC) (hasSubst_oneVariableSeries u hu)).toRingHom

theorem sb_hom_apply_eq_sb (u : Fin (m + 1) → PowerSeries CC) (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (f : PS m CC) : oneVariableSubstRingHom u hu f = sb u f := substAlgHom_apply (hasSubst_oneVariableSeries u hu) f

theorem sb_inV_eq_inV_subst (u : Fin (m + 1) → PowerSeries CC) (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (i : Fin (m + 1)) (g : PowerSeries CC) : sb u (inV i g) = inV i (PowerSeries.subst (u i) g) := by
  have hX : PowerSeries.HasSubst (X i : PS m CC) := PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have h1 : sb u (inV i g) = PowerSeries.subst (inV i (u i) : PS m CC) g := by
    unfold sb
    rw [show (inV i g : PS m CC) = subst (fun _ : Unit => (X i : PS m CC)) g from rfl,
      subst_comp_subst_apply hX.const (hasSubst_oneVariableSeries u hu), subst_X (hasSubst_oneVariableSeries u hu)]
    rfl
  rw [h1]
  exact (PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' (hu i)) hX g).symm

end
end AbsoluteGrothendieck.DifferentialModuleFamily
