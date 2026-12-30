import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypes.AlternatingMapVanishing
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.KTypeCochainVanishing
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.PositiveRootIndex
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def DualToCoefficientFunction (v : RamanujanSelberg.G D.K D.N → V) : Module.Dual ℂ V →ₗ[ℂ] (RamanujanSelberg.G D.K D.N → ℂ) :=
  LinearMap.pi (fun x => Module.Dual.eval ℂ V (v x))

theorem matrixCoefficientMap_apply (v : RamanujanSelberg.G D.K D.N → V) (ℓ : Module.Dual ℂ V) : DualToCoefficientFunction D v ℓ = fun x => ℓ (v x) := rfl

def MM {i : ℕ} (ω : ComplexLieAlgebraCoordinates D [⋀^Fin i]→ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V)) : Submodule ℂ (RamanujanSelberg.G D.K D.N → ℂ) :=
  ⨆ X : Fin i → ComplexLieAlgebraCoordinates D, LinearMap.range (DualToCoefficientFunction D (ω X))

theorem dual_apply_mem_coefficientSpan {i : ℕ} (ω : ComplexLieAlgebraCoordinates D [⋀^Fin i]→ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V)) (X : Fin i → ComplexLieAlgebraCoordinates D)
    (ℓ : Module.Dual ℂ V) : (fun x => ℓ (ω X x)) ∈ MM D ω :=
  Submodule.mem_iSup_of_mem X ⟨ℓ, rfl⟩

theorem finiteDimensional_MM {i : ℕ} (ω : ComplexLieAlgebraCoordinates D [⋀^Fin i]→ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V)) [FiniteDimensional ℂ V] :
    FiniteDimensional ℂ (MM D ω) := by
  set b := Module.finBasis ℂ (ComplexLieAlgebraCoordinates D)
  have hle : MM D ω ≤ ⨆ r : Fin i → Fin (Module.finrank ℂ (ComplexLieAlgebraCoordinates D)),
      LinearMap.range (DualToCoefficientFunction D (ω (fun m => b (r m)))) := by
    apply iSup_le
    intro X
    rintro _ ⟨ℓ, rfl⟩
    have hX : ω X = ∑ r : Fin i → Fin (Module.finrank ℂ (ComplexLieAlgebraCoordinates D)),
        (∏ m, b.repr (X m) (r m)) • ω (fun m => b (r m)) := by
      have e1 : X = fun m => ∑ c, b.repr (X m) c • b c := funext fun m => (b.sum_repr (X m)).symm
      have e2 := ω.toMultilinearMap.map_sum (fun m c => b.repr (X m) c • b c)
      simp only [AlternatingMap.coe_multilinearMap] at e2
      rw [e1, e2]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have e3 := ω.toMultilinearMap.map_smul_univ (fun m => b.repr (X m) (r m)) (fun m => b (r m))
      simp only [AlternatingMap.coe_multilinearMap] at e3
      rw [e3]
      congr 2
      funext m
      rw [← e1]
    have hL : DualToCoefficientFunction D (ω X) ℓ = ∑ r : Fin i → Fin (Module.finrank ℂ (ComplexLieAlgebraCoordinates D)),
        (∏ m, b.repr (X m) (r m)) • DualToCoefficientFunction D (ω (fun m => b (r m))) ℓ := by
      rw [hX]; funext x; simp [matrixCoefficientMap_apply, Finset.sum_apply]
    rw [hL]
    apply Submodule.sum_mem
    intro r _
    apply Submodule.smul_mem
    exact Submodule.mem_iSup_of_mem r ⟨ℓ, rfl⟩
  have := Submodule.finiteDimensional_iSup (fun r : Fin i → Fin (Module.finrank ℂ (ComplexLieAlgebraCoordinates D)) =>
    LinearMap.range (DualToCoefficientFunction D (ω (fun m => b (r m)))))
  exact Submodule.finiteDimensional_of_le hle

theorem rho_inv (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (w : V) : ρi k⁻¹ (ρi k w) = w := by
  show (ρi k⁻¹ * ρi k) w = w
  rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem isKFiniteLevelSubspace_MM (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (φ : RamanujanSelberg.G D.K D.N → ℂ) {i : ℕ} (ω : ComplexLieAlgebraCoordinates D [⋀^Fin i]→ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V))
    (hω : ω ∈ Coch D j ρi U φ i) [FiniteDimensional ℂ V] : IsKFiniteLevelSubspace D j U φ (MM D ω) := by
  refine ⟨iSup_le fun X => ?_, finiteDimensional_MM D ω, fun F hF => ?_, fun F hF k h hk hh => ?_⟩
  · rintro _ ⟨ℓ, rfl⟩
    exact hω.2.1 X ℓ
  · refine Submodule.iSup_induction (fun X => LinearMap.range (DualToCoefficientFunction D (ω X)))
      (motive := fun F => ∀ u ∈ U, ∀ h x, IsFinPartA D u h → F (x * h) = F x) hF ?_ ?_ ?_
    · intro X F hF
      obtain ⟨ℓ, rfl⟩ := hF
      intro u hu h x hh
      show ℓ (ω X (x * h)) = ℓ (ω X x)
      rw [hω.2.2.1 X u hu h x hh]
    · intro u hu h x hh; rfl
    · intro F G hF hG u hu h x hh; simp only [Pi.add_apply, hF u hu h x hh, hG u hu h x hh]
  · refine Submodule.iSup_induction (fun X => LinearMap.range (DualToCoefficientFunction D (ω X)))
      (motive := fun F => (fun x => F (x * h)) ∈ MM D ω) hF ?_ ?_ ?_
    · intro X F hF
      obtain ⟨ℓ, rfl⟩ := hF
      have e : (fun x => DualToCoefficientFunction D (ω X) ℓ (x * h)) = fun x => (ℓ ∘ₗ ρi k⁻¹) (ω (fun m => ad D k (X m)) x) := by
        funext x
        rw [LinearMap.comp_apply, hω.2.2.2 k hk h hh X x, rho_inv]
        rfl
      rw [e]
      exact dual_apply_mem_coefficientSpan D ω _ _
    · exact (MM D ω).zero_mem
    · intro F G hF hG; exact (MM D ω).add_mem hF hG

end ArtinGaloisProofs.KTypeCochainVanishing
