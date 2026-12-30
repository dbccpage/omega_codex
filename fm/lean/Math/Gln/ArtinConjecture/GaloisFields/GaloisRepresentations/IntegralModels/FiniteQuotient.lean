import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.KisinCrystallineRing.FiniteImage
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.IntegralModelContinuity
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem fin_ker (fd : FiniteDimensional ℚ_[p] E) {A : Type} [CommRing A] [Algebra E A] [FiniteDimensional E A]
    {R : CompleteNoetherianLocalAlgebra E} (f : R.R →+* A) (hf : ∀ o : OE E, f (algebraMap (OE E) R.R o) = algebraMap E A ⟨o, o.2.1⟩) :
    Module.Finite (OE E) (R.R ⧸ RingHom.ker f) := by
  classical
  obtain ⟨C, d, v, -, zC, FR, -, -⟩ := ArtinGaloisProofs.KisinCrystallineQuotient.fin_img fd f hf
  obtain ⟨-, -, hOn, -⟩ := LocalLiftingRing.oEx p E fd
  let _ : Algebra (OE E) A := ((algebraMap E A).comp (ArtinGaloisProofs.KisinCrystallineQuotient.oE E)).toAlgebra
  let fa : R.R →ₐ[OE E] A := { f with commutes' := hf }
  let N : Submodule (OE E) A := Submodule.span (OE E) (Set.range v)
  have : IsNoetherian (OE E) N := isNoetherian_of_fg_of_noetherian N (Submodule.fg_span (Set.finite_range v))
  let L : (R.R ⧸ RingHom.ker fa) →ₗ[OE E] A := (Ideal.kerLiftAlg fa).toLinearMap
  have hL : ∀ x, L x ∈ N := by
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z, hz⟩ := zC _ (FR r)
    change f r ∈ N
    rw [hz]
    refine Submodule.sum_mem _ fun i _ => ?_
    have e : algebraMap E A (ArtinGaloisProofs.KisinCrystallineQuotient.zE E (z i)) * v i = ArtinGaloisProofs.KisinCrystallineQuotient.zO E (z i) • v i := by
      rw [Algebra.smul_def]; change _ = algebraMap E A (ArtinGaloisProofs.KisinCrystallineQuotient.oE E _) * _; rw [ArtinGaloisProofs.KisinCrystallineQuotient.oE_zO_eq_zE]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hinj : Function.Injective (L.codRestrict N hL) := fun a b h =>
    Ideal.kerLiftAlg_injective fa (congrArg Subtype.val h)
  exact Module.Finite.of_injective (L.codRestrict N hL) hinj

end ArtinGaloisProofs.IntegralModelContinuity
