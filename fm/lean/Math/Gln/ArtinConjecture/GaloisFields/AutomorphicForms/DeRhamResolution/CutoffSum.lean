import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ChevalleyEilenbergDifferential
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.DeRhamResolutionAverage
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem sum_congr_supp {ι E : Type} [AddCommMonoid E] (f : ι → E) (s t : Finset ι)
    (hs : ∀ i ∉ s, f i = 0) (ht : ∀ i ∉ t, f i = 0) : ∑ i ∈ s, f i = ∑ i ∈ t, f i :=
  (Finset.sum_subset Finset.subset_union_left (fun i _ hi => hs i hi)).trans
    (Finset.sum_subset Finset.subset_union_right (fun i _ hi => ht i hi)).symm

section cut
variable {B : Base} {D : Datum B} (j : DworkFamily.St.Qb →+* ℂ) (χ : RamanujanSelberg.G D.K D.N → ℝ)
  (hsum : ∀ x, ∃ s : Finset (GL (Fin D.N) D.K), (∀ γ ∉ s, χ ((rationalPointsToAdelic D γ)⁻¹ * x) = 0) ∧
      ∑ γ ∈ s, χ ((rationalPointsToAdelic D γ)⁻¹ * x) = 1)

def sx (x : RamanujanSelberg.G D.K D.N) : Finset (GL (Fin D.N) D.K) := Classical.choose (hsum x)

theorem cutoff_translate_eq_zero_of_not_mem_sx (x : RamanujanSelberg.G D.K D.N) : ∀ γ ∉ sx χ hsum x, χ ((rationalPointsToAdelic D γ)⁻¹ * x) = 0 :=
  (Classical.choose_spec (hsum x)).1

theorem sum_cutoff_translates_eq_one (x : RamanujanSelberg.G D.K D.N) : ∑ γ ∈ sx χ hsum x, (χ ((rationalPointsToAdelic D γ)⁻¹ * x) : ℂ) = 1 := by
  have := congrArg (fun r : ℝ => (r : ℂ)) (Classical.choose_spec (hsum x)).2
  push_cast at this
  exact this

def tot {E : Type} [AddCommGroup E] [Module ℂ E] (x : RamanujanSelberg.G D.K D.N) (f : GL (Fin D.N) D.K → E) : E :=
  ∑ γ ∈ sx χ hsum x, (χ ((rationalPointsToAdelic D γ)⁻¹ * x) : ℂ) • f γ

theorem tot_eq {E : Type} [AddCommGroup E] [Module ℂ E] (x : RamanujanSelberg.G D.K D.N) (f : GL (Fin D.N) D.K → E)
    (t : Finset (GL (Fin D.N) D.K)) (ht : ∀ γ ∉ t, χ ((rationalPointsToAdelic D γ)⁻¹ * x) = 0) :
    tot χ hsum x f = ∑ γ ∈ t, (χ ((rationalPointsToAdelic D γ)⁻¹ * x) : ℂ) • f γ :=
  sum_congr_supp _ _ _ (fun γ h => by simp [cutoff_translate_eq_zero_of_not_mem_sx χ hsum x γ h]) (fun γ h => by simp [ht γ h])

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def avL : (GL (Fin D.N) D.K → (RamanujanSelberg.G D.K D.N → V)) →ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V) where
  toFun g x := tot χ hsum x (fun γ => g γ x)
  map_add' g g' := by funext x; simp [tot, Finset.sum_add_distrib, smul_add]
  map_smul' c g := by funext x; simp [tot, Finset.smul_sum, smul_comm c]

def altOf {n : ℕ} (F : GL (Fin D.N) D.K → Alt D V n) : Alt D V n :=
  (avL χ hsum).compAlternatingMap (AlternatingMap.pi F)

theorem altOf_apply {n : ℕ} (F : GL (Fin D.N) D.K → Alt D V n) (X : Fin n → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    altOf χ hsum F X x = tot χ hsum x (fun γ => F γ X x) := rfl

end cut
end ArtinGaloisProofs.DeRhamResolutionAverage
