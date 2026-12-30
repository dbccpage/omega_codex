import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.DifferentiabilityTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.Density
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.RadiiAndCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction
namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariance
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem senCommutes_of_derivationBaseChangeCompat (hE : DerivationBaseChangeCompat p) : SenCommutesTwistedEquivariantMap p := by
  intro hp d e d' e' act act' c up c' up' hHT hHT' σ0 κ M H hC hI R R' H0 H1 H0' H1' U U' T0 T0'
    n1 n1' c1 c1' hS hS' n Φ hΦ hEq th' u' hL'
  obtain ⟨th0, u0, hL⟩ := hS.2.2.2.2.1
  have hrad : torsionPointRadius p n ∈ admissibleNormRadii ℂ_[p] p := AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ n
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hrad
  set r := torsionPointRadius p n with hr
  set E := senDerivation₂ p d e c th0 with hEdef
  set E' := senDerivation₂ p d' e' c' th' with hE'def
  have hP := (hS.2.2.2.2.2 th0 u0 hL).2 n
  have hP' := (hS'.2.2.2.2.2 th' u' hL').2 n
  have hEm' := (log_derivation_E_bounded_derivation hHT' hL' hr0 hr1).1
  have hEa' : ∀ f f', E' (f + f') = E' f + E' f' := senOperatorE_map_add
  have hEmul' : ∀ f f', E' (f * f') = E' f * f' + f * E' f' := senOperatorE_mul
  have hPsh := hE hp d e d' e' act act' c up c' up' hHT hHT' σ0 κ M H hC hI th0 u0 th' u' hL hL'
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ_[p], ‖cc‖ = r := hrad.2.2
  have hth : ∀ f, f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r → twistedSubstitutionCp p σ0 M f ∈ tateAlgebraEqualRadius ℂ_[p] (d' + 1 + e') r :=
    fun f hf => (th_gauss σ0 M hr0 hr1 hf).1
  refine sub_eq_zero.mp (matrix_eq_zero_of_approximating_family hr0 _ (fun i j => ?_)
    (fun u => ∃ v, (∃ w, hasSenDerivativeAtRadius p act r H1 U v w) ∧ u = semilinearPushforwardVec σ0 M v) ?_ ?_)
  · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
    exact Subring.sub_mem _ (Subring.add_mem _ (hEm' _ (hΦ i j)) (Subring.sum_mem _ fun k _ =>
      Subring.mul_mem _ (hS'.2.2.1 _ hrad i k) (hΦ k j))) (Subring.sum_mem _ fun k _ =>
      Subring.mul_mem _ (hΦ i k) (hth _ (hS.2.2.1 _ hrad k j)))
  · rintro _ ⟨v, ⟨w, hd⟩, rfl⟩
    refine ⟨(vec_gauss σ0 M hr0 hr1 hd.1).1, ?_⟩
    have h1 := hP.1 v w hd
    have h2 := hP'.1 _ _ (senDifferentiable_transport hHT.1 hHT'.1 hC hI hr0 hr1 hcc hS'.1 Φ hΦ hEq hd)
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
        (T0.map (twistedSubstitutionCp p σ0 M)).mulVec (semilinearPushforwardVec σ0 M v) := by
      rw [h1]
      funext i
      simp only [semilinearPushforwardVec, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [← semilinearPushforwardRingHom_apply, map_add, map_sum]
      simp only [map_mul, semilinearPushforwardRingHom_apply]
      rfl
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    funext i
    have h5 : Φ.mulVec (semilinearPushforwardVec σ0 M w) i = E' (Φ.mulVec (semilinearPushforwardVec σ0 M v) i) +
        T0'.mulVec (Φ.mulVec (semilinearPushforwardVec σ0 M v)) i := congrFun h2 i
    rw [h3, h3', h4, Matrix.mulVec_add, Pi.add_apply] at h5
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
    linear_combination -h5
  · intro j ε hε
    have hej : ∀ i, (Pi.single j 1 : Fin R → padicComplexPowerSeries p (d + 1 + e)) i ∈ tateAlgebraEqualRadius ℂ_[p] _ r := by
      intro i
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same]; exact Subring.one_mem _
      · rw [Pi.single_eq_of_ne hij]; exact Subring.zero_mem _
    obtain ⟨k, a, u, hu, hlt⟩ := hP.2 _ hej ε hε
    refine ⟨k, fun l => σ0 • a l, fun l => semilinearPushforwardVec σ0 M (u l), fun l => ⟨u l, hu l, rfl⟩,
      lt_of_le_of_lt ?_ hlt⟩
    have e1 : (fun i => (Pi.single j 1 : Fin R → padicComplexPowerSeries p (d' + 1 + e')) i -
        ∑ l, C (σ0 • a l) * semilinearPushforwardVec σ0 M (u l) i) =
        semilinearPushforwardVec σ0 M (fun i => (Pi.single j 1 : Fin R → padicComplexPowerSeries p (d + 1 + e)) i - ∑ l, C (a l) * u l i) := by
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
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
