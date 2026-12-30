import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.EquivariantMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariance AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h h' R R' : ℕ} {act : OpenInertiaAction p h} {act' : OpenInertiaAction p h'}
  {N : Matrix (Fin h) (Fin h) ℂ_[p]} {N' : Matrix (Fin h') (Fin h') ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {U' : padicInertiaSubgroup p → Matrix (Fin R') (Fin R') (padicIntMvPowerSeries p h')}
  {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)} {T' : Matrix (Fin R') (Fin R') (padicComplexPowerSeries p h')}

theorem equivariant_matrix_comm_sen (hS : SenAtEveryPrime p act N U T) (hS' : SenAtEveryPrime p act' N' U' T') {σ0 : padicAbsGaloisGroup p} {κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p}
    {M : Fin h → Fin h' → ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)} (hC : IsConjugationBy p σ0 κ) (hI : IntertwinesAlong₂ p act act' κ M H)
    (hPsh : ∀ f, twistedSubstitutionCp p σ0 M (LogarithmicVectorField p N f) = LogarithmicVectorField p N' (twistedSubstitutionCp p σ0 M f)) (n : ℕ)
    (Φ : Matrix (Fin R') (Fin R) (padicComplexPowerSeries p h')) (hΦ : ∀ i j, Φ i j ∈ tateAlgebraEqualRadius ℂ_[p] h' (torsionPointRadius p n))
    (hEq : ∀ τ ∈ H, Φ * ((U τ).map (AbsoluteGrothendieck.SenSplittingMarkedGroup.psh p M)).map (MvPowerSeries.map (rankOneBaseCp p).ι) =
      cocycleOverPadicComplex p U' (κ τ) * Φ.map (semilinearSeriesAction₂ p act' (κ τ))) :
    Φ.map (LogarithmicVectorField p N') + T' * Φ = Φ * T.map (twistedSubstitutionCp p σ0 M) := by
  have hrad : torsionPointRadius p n ∈ admissibleNormRadii ℂ_[p] p := AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ n
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hrad
  have hP := hS.2.2.2.2.2 n
  have hP' := hS'.2.2.2.2.2 n
  set r := torsionPointRadius p n with hr
  have hEm' : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h' r, LogarithmicVectorField p N' f ∈ tateAlgebraEqualRadius ℂ_[p] h' r := fun f hf => eulerDerivation_mem_tateAlgebra N' hr0 hr1 hf
  have hEa' := eulerDerivation_add N'
  have hEmul' := eulerDerivation_mul N'
  set E := LogarithmicVectorField p N with hEdef
  set E' := LogarithmicVectorField p N' with hE'def
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ_[p], ‖cc‖ = r := hrad.2.2
  have hth : ∀ f, f ∈ tateAlgebraEqualRadius ℂ_[p] h r → twistedSubstitutionCp p σ0 M f ∈ tateAlgebraEqualRadius ℂ_[p] h' r :=
    fun f hf => (th_gauss σ0 M hr0 hr1 hf).1
  refine sub_eq_zero.mp (matrix_eq_zero_of_approximating_family hr0 _ (fun i j => ?_)
    (fun u => ∃ v, (∃ w, hasSenDerivativeAtRadius p act r act.G U v w) ∧ u = semilinearPushforwardVec σ0 M v) ?_ ?_)
  · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
    exact Subring.sub_mem _ (Subring.add_mem _ (hEm' _ (hΦ i j)) (Subring.sum_mem _ fun k _ =>
      Subring.mul_mem _ (hS'.2.2.1 _ hrad i k) (hΦ k j))) (Subring.sum_mem _ fun k _ =>
      Subring.mul_mem _ (hΦ i k) (hth _ (hS.2.2.1 _ hrad k j)))
  · rintro _ ⟨v, ⟨w, hd⟩, rfl⟩
    refine ⟨(vec_gauss σ0 M hr0 hr1 hd.1).1, ?_⟩
    have h1 := hP.1 v w hd
    have h2 := hP'.1 _ _ (senDifferentiable_transport hS.1.2.1 hS'.1.2.1 hC hI hr0 hr1 hcc act'.G_open Φ hΦ hEq hd)
    have h3 : ∀ i, E' (Φ.mulVec (semilinearPushforwardVec σ0 M v) i) = (Φ.map E').mulVec (semilinearPushforwardVec σ0 M v) i +
        Φ.mulVec (fun j => E' (semilinearPushforwardVec σ0 M v j)) i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [show E' (∑ k, Φ i k * semilinearPushforwardVec σ0 M v k) = (AddMonoidHom.mk' E' hEa') (∑ k, Φ i k * semilinearPushforwardVec σ0 M v k)
        from rfl, map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hEmul' _ _
    have h3' : (fun j => E' (semilinearPushforwardVec σ0 M v j)) = semilinearPushforwardVec σ0 M (fun j => E (v j)) :=
      funext fun j => (hPsh (v j)).symm
    have h4 : semilinearPushforwardVec σ0 M w = semilinearPushforwardVec σ0 M (fun j => E (v j)) +
        (T.map (twistedSubstitutionCp p σ0 M)).mulVec (semilinearPushforwardVec σ0 M v) := by
      rw [h1]
      funext i
      simp only [semilinearPushforwardVec, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [← semilinearPushforwardRingHom_apply, map_add, map_sum]
      simp only [map_mul, semilinearPushforwardRingHom_apply]
      rfl
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    funext i
    have h5 : Φ.mulVec (semilinearPushforwardVec σ0 M w) i = E' (Φ.mulVec (semilinearPushforwardVec σ0 M v) i) +
        T'.mulVec (Φ.mulVec (semilinearPushforwardVec σ0 M v)) i := congrFun h2 i
    rw [h3, h3', h4, Matrix.mulVec_add, Pi.add_apply] at h5
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
    linear_combination -h5
  · intro j ε hε
    have hej : ∀ i, (Pi.single j 1 : Fin R → padicComplexPowerSeries p h) i ∈ tateAlgebraEqualRadius ℂ_[p] _ r := by
      intro i
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same]; exact Subring.one_mem _
      · rw [Pi.single_eq_of_ne hij]; exact Subring.zero_mem _
    obtain ⟨k, a, u, hu, hlt⟩ := hP.2 _ hej ε hε
    refine ⟨k, fun l => σ0 • a l, fun l => semilinearPushforwardVec σ0 M (u l), fun l => ⟨u l, hu l, rfl⟩,
      lt_of_le_of_lt ?_ hlt⟩
    have e1 : (fun i => (Pi.single j 1 : Fin R → padicComplexPowerSeries p h') i -
        ∑ l, C (σ0 • a l) * semilinearPushforwardVec σ0 M (u l) i) =
        semilinearPushforwardVec σ0 M (fun i => (Pi.single j 1 : Fin R → padicComplexPowerSeries p h) i - ∑ l, C (a l) * u l i) := by
      funext i
      simp only [semilinearPushforwardVec]
      rw [← semilinearPushforwardRingHom_apply, map_sub, map_sum]
      congr 1
      · by_cases hij : i = j
        · subst hij; rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
        · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, map_zero]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, semilinearPushforwardRingHom_apply, semilinearPushforwardRingHom_apply, semilinear_pushforward_C]
    rw [e1]
    exact (vec_gauss σ0 M hr0 hr1 (fun i => Subring.sub_mem _ (hej i) (Subring.sum_mem _ fun l _ =>
      Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _) ((hu l).elim fun w hw => hw.1 i)))).2

end

end AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
