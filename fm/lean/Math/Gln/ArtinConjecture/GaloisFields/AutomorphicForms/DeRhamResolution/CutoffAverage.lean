import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamResolution.CutoffSum
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Duality
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.DeRhamResolutionAverage
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

section acyc
variable {B : Base} {D : Datum B} (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D)) (χ : RamanujanSelberg.G D.K D.N → ℝ)
  (hsum : ∀ x, ∃ s : Finset (GL (Fin D.N) D.K), (∀ γ ∉ s, χ ((rationalPointsToAdelic D γ)⁻¹ * x) = 0) ∧
      ∑ γ ∈ s, χ ((rationalPointsToAdelic D γ)⁻¹ * x) = 1)

theorem altOf_mem (hsm : IsSmoothAtInfinity₂ D j (fun x => (χ x : ℂ)))
    (hU : ∀ u ∈ U, ∀ h x, IsFinPartA D u h → χ (x * h) = χ x)
    (hK : ∀ κ, InUnitaryCompactSubgroup D κ → ∀ h, IsInfK D j κ h → ∀ x, χ (x * h) = χ x)
    (hloc : ∀ x (Y₀ : RealLieAlgebraCoordinates D j), ∃ s : Finset (GL (Fin D.N) D.K),
      ∀ᶠ Y in nhds Y₀, ∀ γ ∉ s, χ ((rationalPointsToAdelic D γ)⁻¹ * (x * ex D j Y)) = 0)
    {n : ℕ} (F : GL (Fin D.N) D.K → Om D j ρi U n) :
    altOf χ hsum (fun γ => (F γ : Alt D V n)) ∈ Om D j ρi U n := by
  refine ⟨fun X hX => ?_, fun X ℓ x => ?_, fun X u hu h x hh => ?_, fun κ hk h hh X x => ?_⟩
  · funext x
    simp [altOf_apply, tot, (F _).2.1 X hX]
  · rw [contDiff_iff_contDiffAt]
    intro Y₀
    obtain ⟨s, hs⟩ := hloc x Y₀
    have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : RealLieAlgebraCoordinates D j => ∑ γ ∈ s,
        (χ ((rationalPointsToAdelic D γ)⁻¹ * (x * ex D j Y)) : ℂ) * ℓ (((F γ : Om D j ρi U n) : Alt D V n) X (x * ex D j Y))) := by
      refine ContDiff.sum fun γ _ => ContDiff.mul ?_ ((F γ).2.2.1 X ℓ x)
      simpa [mul_assoc] using hsm ((rationalPointsToAdelic D γ)⁻¹ * x)
    refine hc.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hs] with Y hY
    rw [altOf_apply, tot_eq χ hsum _ _ s hY, map_sum]
    simp
  · rw [altOf_apply, altOf_apply, tot_eq χ hsum (x * h) _ (sx χ hsum x) (fun γ hγ => by
      rw [← mul_assoc, hU u hu h _ hh]; exact cutoff_translate_eq_zero_of_not_mem_sx χ hsum x γ hγ)]
    unfold tot
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← mul_assoc, hU u hu h _ hh, (F γ).2.2.2.1 X u hu h x hh]
  · rw [altOf_apply, altOf_apply, tot_eq χ hsum (x * h) _ (sx χ hsum x) (fun γ hγ => by
      rw [← mul_assoc, hK κ hk h hh]; exact cutoff_translate_eq_zero_of_not_mem_sx χ hsum x γ hγ), map_sum]
    unfold tot
    refine Finset.sum_congr rfl fun γ _ => ?_
    dsimp only
    rw [map_smul, (F γ).2.2.2.2 κ hk h hh X x, ← mul_assoc, hK κ hk h hh]


def cutoffAverageForm (hsm : IsSmoothAtInfinity₂ D j (fun x => (χ x : ℂ)))
    (hU : ∀ u ∈ U, ∀ h x, IsFinPartA D u h → χ (x * h) = χ x)
    (hK : ∀ κ, InUnitaryCompactSubgroup D κ → ∀ h, IsInfK D j κ h → ∀ x, χ (x * h) = χ x)
    (hloc : ∀ x (Y₀ : RealLieAlgebraCoordinates D j), ∃ s : Finset (GL (Fin D.N) D.K),
      ∀ᶠ Y in nhds Y₀, ∀ γ ∉ s, χ ((rationalPointsToAdelic D γ)⁻¹ * (x * ex D j Y)) = 0) (n : ℕ) :
    (GL (Fin D.N) D.K → Om D j ρi U n) →+ Om D j ρi U n where
  toFun F := ⟨altOf χ hsum (fun γ => (F γ : Alt D V n)), altOf_mem j ρi U χ hsum hsm hU hK hloc F⟩
  map_zero' := Subtype.ext (by ext X x; simp [altOf_apply, tot])
  map_add' F G := Subtype.ext (by ext X x; simp [altOf_apply, tot, Finset.sum_add_distrib, smul_add])

theorem differentialFormsRep_apply {n : ℕ} (γ : GL (Fin D.N) D.K) (ω : Om D j ρi U n) (X : Fin n → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    ((DifferentialFormsRep D j ρi U n γ ω : Om D j ρi U n) : Alt D V n) X x = (ω : Alt D V n) X ((rationalPointsToAdelic D γ)⁻¹ * x) := rfl

theorem cutoffAverageForm_equiv (hsm : IsSmoothAtInfinity₂ D j (fun x => (χ x : ℂ)))
    (hU : ∀ u ∈ U, ∀ h x, IsFinPartA D u h → χ (x * h) = χ x)
    (hK : ∀ κ, InUnitaryCompactSubgroup D κ → ∀ h, IsInfK D j κ h → ∀ x, χ (x * h) = χ x)
    (hloc : ∀ x (Y₀ : RealLieAlgebraCoordinates D j), ∃ s : Finset (GL (Fin D.N) D.K),
      ∀ᶠ Y in nhds Y₀, ∀ γ ∉ s, χ ((rationalPointsToAdelic D γ)⁻¹ * (x * ex D j Y)) = 0) (n : ℕ)
    (F : GL (Fin D.N) D.K → Om D j ρi U n) (γ₀ : GL (Fin D.N) D.K) :
    cutoffAverageForm j ρi U χ hsum hsm hU hK hloc n (fun γ => DifferentialFormsRep D j ρi U n γ₀ (F (γ₀⁻¹ * γ))) =
      DifferentialFormsRep D j ρi U n γ₀ (cutoffAverageForm j ρi U χ hsum hsm hU hK hloc n F) := by
  apply Subtype.ext
  ext X x
  show tot χ hsum x (fun γ => ((DifferentialFormsRep D j ρi U n γ₀ (F (γ₀⁻¹ * γ)) : Om D j ρi U n) : Alt D V n) X x) =
    tot χ hsum ((rationalPointsToAdelic D γ₀)⁻¹ * x) (fun δ => (F δ : Alt D V n) X ((rationalPointsToAdelic D γ₀)⁻¹ * x))
  simp only [differentialFormsRep_apply]
  rw [tot_eq χ hsum x _ ((sx χ hsum ((rationalPointsToAdelic D γ₀)⁻¹ * x)).map (Equiv.mulLeft γ₀).toEmbedding) ?_]
  · unfold tot
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun δ _ => ?_
    simp [Equiv.mulLeft, map_mul, mul_assoc]
  · intro γ hγ
    have hn : γ₀⁻¹ * γ ∉ sx χ hsum ((rationalPointsToAdelic D γ₀)⁻¹ * x) := fun hm =>
      hγ (Finset.mem_map.2 ⟨_, hm, by simp [Equiv.mulLeft]⟩)
    have h0 := cutoff_translate_eq_zero_of_not_mem_sx χ hsum _ _ hn
    have e : (rationalPointsToAdelic D (γ₀⁻¹ * γ))⁻¹ * ((rationalPointsToAdelic D γ₀)⁻¹ * x) = (rationalPointsToAdelic D γ)⁻¹ * x := by
      simp [map_mul, mul_assoc]
    rwa [e] at h0

theorem cutoffAverageForm_const (hsm : IsSmoothAtInfinity₂ D j (fun x => (χ x : ℂ)))
    (hU : ∀ u ∈ U, ∀ h x, IsFinPartA D u h → χ (x * h) = χ x)
    (hK : ∀ κ, InUnitaryCompactSubgroup D κ → ∀ h, IsInfK D j κ h → ∀ x, χ (x * h) = χ x)
    (hloc : ∀ x (Y₀ : RealLieAlgebraCoordinates D j), ∃ s : Finset (GL (Fin D.N) D.K),
      ∀ᶠ Y in nhds Y₀, ∀ γ ∉ s, χ ((rationalPointsToAdelic D γ)⁻¹ * (x * ex D j Y)) = 0) (n : ℕ) (v : Om D j ρi U n) :
    cutoffAverageForm j ρi U χ hsum hsm hU hK hloc n (fun _ => v) = v := by
  apply Subtype.ext
  ext X x
  show tot χ hsum x (fun _ => (v : Alt D V n) X x) = (v : Alt D V n) X x
  unfold tot
  rw [← Finset.sum_smul, sum_cutoff_translates_eq_one, one_smul]

end acyc
end ArtinGaloisProofs.DeRhamResolutionAverage
