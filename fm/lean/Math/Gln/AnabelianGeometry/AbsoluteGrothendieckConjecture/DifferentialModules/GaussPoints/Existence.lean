import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.CompletedFractionField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.Basic

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}

def faceSeriesSubring (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] (S : Fin (m + 1) → Prop)
    (ρ : Fin (m + 1) → ℝ) : Subring (PS m CC) :=
  polyradiusTateAlgebra CC (m + 1) ρ ⊓ RingHom.eqLocus (kill S) (RingHom.id _)

theorem exists_field_nonempty_gaussPoint (S : Fin (m + 1) → Prop) (ρ : Fin (m + 1) → ℝ) (hpos : ∀ i, 0 < ρ i) :
    ∃ (Ψ : Type) (_ : NontriviallyNormedField Ψ) (_ : IsUltrametricDist Ψ) (_ : CompleteSpace Ψ)
      (_ : NormedAlgebra CC Ψ), Nonempty (FaceGaussPointField (CC := CC) Ψ S ρ) := by
  classical
  haveI : Fact (∀ i, 0 < ρ i) := ⟨hpos⟩
  let φ : faceSeriesSubring CC S ρ →+* PadicPeriodAnalysis.CharacteristicPolynomial.tateGaussField CC (m + 1) ρ :=
    (algebraMap (polyradiusTateAlgebra CC (m + 1) ρ) _).comp (Subring.inclusion inf_le_left)
  have hφ : ∀ r, ‖φ r‖ = polyradiusGaussNorm ρ (r : PS m CC) := fun r => PadicPeriodAnalysis.CharacteristicPolynomial.norm_algebraMap_tateGaussField_eq_gaussNorm ρ _
  let c : CC →+* faceSeriesSubring CC S ρ := RingHom.codRestrict MvPowerSeries.C _ fun a => (Fc_C a : isRestrictedFaceSeries S ρ _)
  obtain ⟨Ψ, i1, i2, i3, i4, ψ, h1, h2, h3⟩ := exists_completed_fraction_field φ c fun a => (hφ _).trans (polyradiusGaussNorm_C ρ a)
  let j : PS m CC → Ψ := fun a => if h : isRestrictedFaceSeries S ρ a then ψ ⟨a, h⟩ else 0
  have hj : ∀ a (h : isRestrictedFaceSeries S ρ a), j a = ψ ⟨a, h⟩ := fun a h => dif_pos h
  let J : faceSeriesIsometricEmbedding CC S ρ Ψ :=
    { j := j
      add := fun a b ha hb => by
        rw [hj _ (Fc_add₂ ha hb), hj _ ha, hj _ hb, ← map_add]; rfl
      mul := fun a b ha hb => by
        rw [hj _ (Fc_mul₂ ha hb), hj _ ha, hj _ hb, ← map_mul]; rfl
      C := fun a => by rw [hj _ (Fc_C a)]; exact h2 a
      norm := fun a ha => by rw [hj _ ha, h1, hφ] }
  refine ⟨Ψ, i1, i2, i3, i4, ⟨J.gaussPointOfDenseQuotients hpos fun z ε hε => ?_⟩⟩
  obtain ⟨a, b, hb, h⟩ := h3 z ε hε
  refine ⟨a, b, a.2, b.2, fun e => hb (Subtype.ext e), ?_⟩
  change ‖z - j a / j b‖ < ε
  rw [hj _ a.2, hj _ b.2]
  exact h

omit [IsUltrametricDist CC] in
theorem kill_true_eq_C_constantCoeff (f : PS m CC) :
    kill (fun _ => True) f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by
  classical
  ext I
  rw [kill_coeff, MvPowerSeries.coeff_C]
  by_cases h : I = 0
  · subst h; simp
  · rw [if_neg h, if_neg]
    exact fun h' => h (Finsupp.ext fun i => h' i trivial)

theorem nonempty_gaussPoint : Nonempty (FaceGaussPointField (CC := CC) (m := m) CC (fun _ => True) fun _ => 1) := by
  let J : faceSeriesIsometricEmbedding CC (fun _ : Fin (m + 1) => True) (fun _ => 1) CC :=
    { j := MvPowerSeries.constantCoeff
      add := fun a b _ _ => map_add _ a b
      mul := fun a b _ _ => map_mul _ a b
      C := fun a => by simp
      norm := fun a ha => by
        conv_rhs => rw [← ha.2, kill_true_eq_C_constantCoeff, polyradiusGaussNorm_C] }
  refine ⟨J.gaussPointOfDenseQuotients (fun _ => one_pos) fun z ε hε => ⟨MvPowerSeries.C z, 1, Fc_C z, Fc_one₂, one_ne_zero, ?_⟩⟩
  simpa [J] using hε

theorem gaussPointsExist_holds (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] (m : ℕ) : GaussPointsExist CC m :=
  ⟨exists_field_nonempty_gaussPoint, nonempty_gaussPoint⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
