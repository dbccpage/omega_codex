import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.LogExp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerLemma

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

def scaledLinearSeries (n : ℕ) (i : Fin S.g) : S.PS :=
  ∑ k, C (((p : Cp) ^ n)⁻¹ * multLeafLinMatrix S hgh i k) * X k

theorem scaledLinearSeries_const (n : ℕ) (i : Fin S.g) : constantCoeff (scaledLinearSeries S hgh n i) = 0 := by
  simp [scaledLinearSeries]

theorem hasSubst_ell (n : ℕ) (i : Fin S.g) :
    HasSubst (fun _ : Fin 1 => scaledLinearSeries S hgh n i) :=
  hasSubst_of_constantCoeff_zero fun _ => scaledLinearSeries_const S hgh n i

def expScaledLinearSubOne (n : ℕ) (i : Fin S.g) : S.PS :=
  subst (fun _ : Fin 1 => scaledLinearSeries S hgh n i) (expDivSubOne (1 : Cp))

theorem expScaledLinearSubOne_const (n : ℕ) (i : Fin S.g) : constantCoeff (expScaledLinearSubOne S hgh n i) = 0 := by
  rw [expScaledLinearSubOne, constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_ell S hgh n i)
    (fun _ => scaledLinearSeries_const S hgh n i), expDivSubOne_const]

theorem hasSubst_phi (n : ℕ) : HasSubst (expScaledLinearSubOne S hgh n) :=
  hasSubst_of_constantCoeff_zero (expScaledLinearSubOne_const S hgh n)

theorem expScaledLinearSubOne_log (n : ℕ) (i : Fin S.g) :
    subst (expScaledLinearSubOne S hgh n) (logOnePlusVar S i) = scaledLinearSeries S hgh n i := by
  have hL : (mulFormalLog (Cp := Cp)) = logOneAddSeries := rfl
  rw [logOnePlusVar, subst_comp_subst_apply (hasSubst_Xi S i) (hasSubst_phi S hgh n)]
  simp only [subst_X (hasSubst_phi S hgh n)]
  rw [expScaledLinearSubOne, ← subst_comp_subst_apply (hasSubst_v (1 : Cp))
    (hasSubst_ell S hgh n i)]
  have h := scaledLog_subst_expDivSubOne (1 : Cp) one_ne_zero
  rw [map_one, one_mul] at h
  rw [hL, h, subst_X (hasSubst_ell S hgh n i)]

theorem expScaledLinearSubOne_sig (hM : IsUnit (multLeafLinMatrix S hgh).det) (n : ℕ) (j : Fin S.g) :
    subst (expScaledLinearSubOne S hgh n) (scaledLogFamily S hgh n j) = X j := by
  have hNM : multLeafLinMatrixInv S hgh * multLeafLinMatrix S hgh = 1 := Matrix.nonsing_inv_mul _ hM
  have hp : ((p : Cp) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [scaledLogFamily, multLeafLogCoord, ← coe_substAlgHom (hasSubst_phi S hgh n), map_mul, map_sum]
  simp_rw [map_mul, coe_substAlgHom, subst_C, expScaledLinearSubOne_log, scaledLinearSeries, Finset.mul_sum,
    ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum]
  have : ∀ k, ∑ i, (p : Cp) ^ n * multLeafLinMatrixInv S hgh j i * (((p : Cp) ^ n)⁻¹ * multLeafLinMatrix S hgh i k) =
      (multLeafLinMatrixInv S hgh * multLeafLinMatrix S hgh) j k := by
    intro k
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  simp_rw [this, hNM, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem scaledLogFamily_left_inv (hM : IsUnit (multLeafLinMatrix S hgh).det) (n : ℕ) (f : S.PS) :
    subst (expScaledLinearSubOne S hgh n) (subst (scaledLogFamily S hgh n) f) = f := by
  rw [subst_comp_subst_apply (hasSubst_scaledLogFamily S hgh n) (hasSubst_phi S hgh n)]
  simp_rw [expScaledLinearSubOne_sig S hgh hM n]
  rw [subst_self]
  rfl

theorem restrictionInjective_of_linearFormMatrixIsUnit (hM : linearFormMatrixIsUnit S hgh) : restrictionInjective S hgh := by
  intro hd hN n hT x hx hk0
  by_contra hx0
  have hcl : IsClosed ((⊤ : Subfield Cp) : Set Cp) := by simp
  obtain ⟨y, _, f, _, hf0, hxy⟩ :=
    AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.Kum_thm S hN ⊤ hcl le_top n hT x hx hx0
  have h1 := congrArg (ainfExpMapScaled S hgh n) hxy
  rw [ainfExpMapScaled_mul, hk0, zero_mul, ainfExpMapScaled_mono, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero,
    AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero, ← coe_substAlgHom (hasSubst_scaledLogFamily S hgh n),
    map_one, mul_one, coe_substAlgHom] at h1
  apply hf0
  have h2 := congrArg (subst (expScaledLinearSubOne S hgh n)) h1
  rw [scaledLogFamily_left_inv S hgh (hM hd), ← coe_substAlgHom (hasSubst_phi S hgh n),
    map_zero] at h2
  exact h2.symm

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
