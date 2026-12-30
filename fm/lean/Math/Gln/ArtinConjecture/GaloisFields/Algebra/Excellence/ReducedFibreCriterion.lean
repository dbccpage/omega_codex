import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.ReducedLocalDomain
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.Statement
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly

theorem normalOfFlatValuation_holds : ArtinGalois.ReciprocityTheoremAssembly.NormalOfFlatValuation := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.NormalOfFlatValuation
  intro T A _ _ _ _ _ _ _ _ _ _ δ hδ hint hred
  let K := FractionRing A
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hδreg : algebraMap T A δ ∈ nonZeroDivisors A := by
    have hr : IsSMulRegular A δ := Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hδ)
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    apply hr
    show δ • z = δ • (0 : A)
    rw [smul_zero, Algebra.smul_def, mul_comm, hz]
  have hdK : algebraMap A K (algebraMap T A δ) = algebraMap T K δ := (IsScalarTower.algebraMap_apply T A K δ).symm
  have hu : IsUnit (algebraMap T K δ) := by
    rw [← hdK]; exact IsLocalization.map_units K (⟨_, hδreg⟩ : nonZeroDivisors A)
  have hclosed : ∀ x : K, IsIntegral A x → x ∈ (algebraMap A K).range := by
    intro x hx
    obtain ⟨a, ha⟩ := hint x hx
    have hpow : ∀ j : ℕ, algebraMap T A δ ^ j ∣ a ^ (j + 1) := by
      intro j
      obtain ⟨b, hb⟩ := hint (x ^ (j + 1)) (hx.pow _)
      refine ⟨b, hinj ?_⟩
      rw [map_pow, ha, map_mul, map_pow, hb, hdK]
      ring
    obtain ⟨c, hc⟩ := ArtinGaloisProofs.HeightOneValuativeCriterion.core (B := A)
      (fun P hP h1 y s m hs hm => by
        have := hP
        exact ArtinGaloisProofs.CompletedLocalRingDomain.homologyReduction_of P (hred P hP h1) y s m hs hm) hδ a hpow
    refine ⟨c, hu.mul_left_cancel ?_⟩
    rw [← ha, hc, map_mul, hdK]
  have hdom : IsDomain A := ArtinGaloisProofs.CompletedLocalRingDomain.isDomain_of hclosed
  refine ⟨hdom, ?_⟩
  rw [isIntegrallyClosed_iff K]
  intro x hx
  exact RingHom.mem_range.1 (hclosed x hx)

end ArtinGalois.ReciprocityTheoremAssembly
