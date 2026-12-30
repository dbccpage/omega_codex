import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamExactness.StarShapedPoincare
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamExactness.Exponential
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem poincareLemmaOfUntwisting_holds : ArtinGalois.HarmonicFormComparison.PoincareLemmaOfUntwisting := by
  intro hUt hB hUp
  unfold ArtinGalois.HarmonicFormComparison.DeRhamPoincareLemma
  intro B D j wt V _ _ σ ρi hw he U Uw S hl d hd n v hv
  obtain ⟨l, e, hl1, hl2⟩ := hw
  have hw' : ArtinGalois.RCt.IsWt wt σ := ⟨l, e, hl1, hl2⟩
  have hT : ExT D j U := hUp D j U (hB D j)
  have hωm : (v : Alt D V (n + 1)) ∈ Om D j ρi U (n + 1) := v.2
  obtain ⟨hiff, hce⟩ := hUt D j wt σ ρi hw' he U (n + 1) (v : Alt D V (n + 1))
  have htw := hiff.1 hωm
  have hcl : ∀ X ℓ x, diagonalChevalleyEilenbergValue D j (triv D V) (n + 1) (tw D j ρi (n + 1) (v : Alt D V (n + 1))) X ℓ x = 0 := by
    intro X ℓ x
    rw [hce hωm X ℓ x, ← hd (n + 1) v X x, hv]
    simp
  obtain ⟨β', hβ', hβc⟩ := ArtinGaloisProofs.DeRhamExactness.poincare_lemma_vector_valued D j e U hT n _ htw hcl
  let gi : RamanujanSelberg.G D.K D.N → ((D.K →+* ℂ) → GL (Fin D.N) ℂ) := fun x ι => twistedInfiniteCoordinate D j ι x
  let tI : (RamanujanSelberg.G D.K D.N → V) →ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V) :=
    { toFun := fun f x => ρi (gi x)⁻¹ (f x)
      map_add' := fun f g => by funext x; simp
      map_smul' := fun c f => by funext x; simp }
  let βi : Alt D V n := tI.compAlternatingMap β'
  have inv1 : ∀ x (w : V), ρi (gi x) (ρi (gi x)⁻¹ w) = w := fun x w => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have inv2 : ∀ x (w : V), ρi (gi x)⁻¹ (ρi (gi x) w) = w := fun x w => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have htwi : tw D j ρi n βi = β' := by
    ext X x
    exact inv1 x _
  have hβi : βi ∈ Om D j ρi U n := by
    have := (hUt D j wt σ ρi hw' he U n βi).1
    rw [this, htwi]; exact hβ'
  refine ⟨⟨βi, hβi⟩, ?_⟩
  apply Subtype.ext
  ext X x
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero, hd n ⟨βi, hβi⟩ X x ℓ]
  have h2 := (hUt D j wt σ ρi hw' he U n βi).2 hβi X (ℓ ∘ₗ ρi (gi x)⁻¹) x
  rw [htwi, hβc] at h2
  have h3 : (ℓ ∘ₗ ρi (gi x)⁻¹) ∘ₗ ρi (fun ι => twistedInfiniteCoordinate D j ι x) = ℓ := by
    ext w; exact congrArg ℓ (inv2 x w)
  rw [h3] at h2
  rw [← h2]
  show ℓ (ρi (gi x)⁻¹ (ρi (gi x) (v.1 X x))) = ℓ (v.1 X x)
  rw [inv2]

theorem poincareSymmetricSpaceChartStarShaped_holds : ArtinGalois.HarmonicFormComparison.PoincareSymmetricSpaceChartStarShaped := ArtinGaloisProofs.DeRhamExactness.poincareSymmetricSpaceChartStarShaped_holds

theorem exUp_holds : ArtinGalois.HarmonicFormComparison.ExUp := ArtinGaloisProofs.DeRhamExactness.exUp_of fun D j Y => ArtinGaloisProofs.DeRhamExactness.ex_fin1 D j Y

end ArtinGalois.HarmonicFormComparison
