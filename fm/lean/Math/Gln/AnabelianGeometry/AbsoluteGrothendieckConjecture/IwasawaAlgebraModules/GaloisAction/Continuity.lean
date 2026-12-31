import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LatticeActionMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Examples.Coboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.AffineRepresentation

namespace AbsoluteGrothendieck.IwasawaAlgebraModules.JetGaloisAction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
  AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)}

theorem rep_mat (hA : IsChi p act) (σ : padicInertiaSubgroup p) (i j : Fin h) :
    latticeActionMatrixEntry p act σ i j = if i = j then inertiaCyclotomicCharVal p σ else 0 := by
  have e : act σ (Pi.single i 1) j =
      ((inertiaCyclotomicCharVal p σ : ℤ_[p]) : ℚ_[p]) * (Pi.single i (1 : ℚ_[p]) : padicRationalSpace p h) j := hA σ _ j
  have hx : ‖act σ (Pi.single i 1) j‖ ≤ 1 := by
    rw [e, norm_mul]
    exact mul_le_one₀ (inertiaCyclotomicCharVal p σ).2 (norm_nonneg _) (norm_single_one_le_one i j)
  have e2 : latticeActionMatrixEntry p act σ i j = ⟨act σ (Pi.single i 1) j, hx⟩ := dif_pos hx
  rw [e2]
  apply Subtype.ext
  show act σ (Pi.single i 1) j = ((if i = j then inertiaCyclotomicCharVal p σ else 0 : ℤ_[p]) : ℚ_[p])
  rw [e]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, Pi.single_eq_of_ne (Ne.symm hij)]; simp

theorem rep_mat_diag (hA : IsChi p act) (σ : padicInertiaSubgroup p) :
    (latticeActionMatrixEntry p act σ : Matrix (Fin h) (Fin h) ℤ_[p]) = Matrix.diagonal fun _ => inertiaCyclotomicCharVal p σ := by
  ext i j
  rw [rep_mat hA, Matrix.diagonal_apply]

theorem galoisSubstSeries_eq_binomialPow_sub_one (hA : IsChi p act) (σ : padicInertiaSubgroup p) (i : Fin h) :
    galoisSubstSeries p (latticeActionMatrixEntry p act) σ i = onePlusXPadicPow p i (inertiaCyclotomicCharVal p σ) - 1 := by
  unfold galoisSubstSeries
  congr 1
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [rep_mat hA, if_neg (Ne.symm hj), binomialPower_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), rep_mat hA, if_pos rfl]

def rep_hom (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p) :
    padicIntMvPowerSeries p h →ₐ[ℤ_[p]] padicIntMvPowerSeries p h :=
  substAlgHom (R := ℤ_[p]) (galoisSubstSeries_hasSubst (latticeActionMatrixEntry p act) σ)

theorem rep_hom_apply (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) : rep_hom act σ f = latticeActionSubst p act σ f := by
  rw [galoisSubst_eq]
  exact (congrFun (galoisSubst_ringHom (latticeActionMatrixEntry p act) σ) f).symm

theorem rep_sub_smul (σ : padicInertiaSubgroup p) (c : ℤ_[p]) (f : padicIntMvPowerSeries p h) :
    latticeActionSubst p act σ (c • f) = c • latticeActionSubst p act σ f := by
  rw [← rep_hom_apply, ← rep_hom_apply, map_smul]

theorem rep_sub_X (hA : IsChi p act) (σ : padicInertiaSubgroup p) (i : Fin h) :
    latticeActionSubst p act σ (X i) = onePlusXPadicPow p i (inertiaCyclotomicCharVal p σ) - 1 := by
  rw [← galoisSubstSeries_eq_binomialPow_sub_one hA]
  exact subst_X (R := ℤ_[p]) (galoisSubstSeries_hasSubst (latticeActionMatrixEntry p act) σ) i

theorem galoisSubst_binomialPow (hA : IsChi p act) (σ : padicInertiaSubgroup p) (i : Fin h) (c : ℤ_[p]) :
    latticeActionSubst p act σ (onePlusXPadicPow p i c) = onePlusXPadicPow p i (c * inertiaCyclotomicCharVal p σ) := by
  refine (galoisSubst_binomialPower p (latticeActionMatrixEntry p act) σ i c).trans ?_
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [rep_mat hA, if_neg (Ne.symm hj), mul_zero,
    binomialPower_zero]) (fun hi => absurd (Finset.mem_univ i) hi), rep_mat hA, if_pos rfl]

theorem rep_sub_mul (hA : IsChi p act) (σ τ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    latticeActionSubst p act (σ * τ) f = latticeActionSubst p act σ (latticeActionSubst p act τ f) := by
  rw [galoisSubst_eq, galoisSubst_eq, galoisSubst_eq]
  apply galoisSubst_mul
  rw [rep_mat_diag hA, rep_mat_diag hA, rep_mat_diag hA, Matrix.diagonal_mul_diagonal,
    AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂.log_chi_mul, mul_comm]

theorem rep_sub_near (hA : IsChi p act) (k : ℕ) (σ : padicInertiaSubgroup p)
    (hσ : (p : ℤ_[p]) ^ k ∣ inertiaCyclotomicCharVal p σ - 1) (f : padicIntMvPowerSeries p h) :
    latticeActionSubst p act σ f - f ∈ padicSeriesMaximalIdeal p h ^ k := by
  have key := AbsoluteGrothendieck.AbelRelationTateTwists.AbIn.map_sub_self_mem_maximalIdeal_pow (rep_hom act σ).toRingHom k
    (fun c => by
      change rep_hom act σ (C c) = C c
      rw [show (C c : padicIntMvPowerSeries p h) = algebraMap ℤ_[p] (padicIntMvPowerSeries p h) c from rfl, AlgHom.commutes])
    (fun i => by
      change rep_hom act σ (X i) ∈ _
      rw [rep_hom_apply, rep_sub_X hA, ← galoisSubstSeries_eq_binomialPow_sub_one hA]
      exact mem_maximalIdeal_of_constantCoeff_eq_zero p (galoisSubstSeries_const _ σ i))
    (fun i => by
      change rep_hom act σ (X i) - X i ∈ _
      rw [rep_hom_apply, rep_sub_X hA, sub_sub, ← AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.padicBinomialPow_one]
      exact binomialPower_sub_mem_pow_of_dvd_sub p i k hσ) f
  rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rep_hom_apply] at key

theorem rep_sub_nhds (hA : IsChi p act) (k : ℕ) (f : padicIntMvPowerSeries p h) :
    ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), latticeActionSubst p act σ f - f ∈ padicSeriesMaximalIdeal p h ^ k :=
  (AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂.log_chi_near p k).mono fun σ hσ => rep_sub_near hA k σ hσ f

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.JetGaloisAction
