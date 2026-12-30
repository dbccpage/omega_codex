import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.SmoothVectors
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

namespace ArtinGaloisProofs.HarmonicSpanFinite
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def co (V : Type) [AddCommGroup V] [Module ℂ V] :
    Module.Dual ℂ V →ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V) →ₗ[ℂ] (RamanujanSelberg.G D.K D.N → ℂ) :=
  LinearMap.mk₂ ℂ (fun ℓ p x => ℓ (p x)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun ℓ p q => by funext x; simp) (fun c ℓ p => by funext x; simp)

def sp {V : Type} [AddCommGroup V] [Module ℂ V] {i : ℕ} (ω : Alt D V i) :
    Submodule ℂ (RamanujanSelberg.G D.K D.N → ℂ) :=
  Submodule.span ℂ (Set.range fun q : (Fin i → ComplexLieAlgebraCoordinates D) × Module.Dual ℂ V => fun x => q.2 (ω q.1 x))

theorem finiteDimensional_sp {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {i : ℕ}
    (ω : Alt D V i) : FiniteDimensional ℂ (sp D ω) := by
  let L := exteriorPower.alternatingMapLinearEquiv ω
  have h : sp D ω ≤ Submodule.map₂ (co D V) ⊤ (LinearMap.range L) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨X, ℓ⟩, rfl⟩
    have hx : ω X ∈ LinearMap.range L :=
      ⟨exteriorPower.ιMulti ℂ i X, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti ω X⟩
    exact Submodule.apply_mem_map₂ _ (Submodule.mem_top : ℓ ∈ ⊤) hx
  have hL : (LinearMap.range L).FG := Module.Finite.iff_fg.1 inferInstance
  have hT : (⊤ : Submodule ℂ (Module.Dual ℂ V)).FG := Module.Finite.fg_top
  have : Module.Finite ℂ (Submodule.map₂ (co D V) ⊤ (LinearMap.range L)) :=
    Module.Finite.iff_fg.2 (hT.map₂ _ hL)
  exact Submodule.finiteDimensional_of_le h

theorem isKFiniteLevelSubspace_sp {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (φ : RamanujanSelberg.G D.K D.N → ℂ) {i : ℕ} (ω : Alt D V i) (hω : ω ∈ Coch D j ρi U φ i) :
    IsKFiniteLevelSubspace D j U φ (sp D ω) := by
  obtain ⟨-, hSp, hU, hK⟩ := hω
  refine ⟨?_, finiteDimensional_sp D ω, ?_, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨X, ℓ⟩, rfl⟩
    exact hSp X ℓ
  · intro F hF u hu h x hh
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨⟨X, ℓ⟩, rfl⟩
      exact congrArg ℓ (hU X u hu h x hh)
    · simp
    · intro a b _ _ ha hb; simp [ha, hb]
    · intro c a _ ha; simp [ha]
  · intro F hF k h hk hh
    let R : (RamanujanSelberg.G D.K D.N → ℂ) →ₗ[ℂ] (RamanujanSelberg.G D.K D.N → ℂ) := LinearMap.funLeft ℂ ℂ (fun x => x * h)
    suffices hle : sp D ω ≤ (sp D ω).comap R from hle hF
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨X, ℓ⟩, rfl⟩
    refine Submodule.subset_span ⟨(fun m => ad D k (X m), ℓ ∘ₗ ρi k⁻¹), ?_⟩
    funext x
    show ℓ (ρi k⁻¹ (ω (fun m => ad D k (X m)) x)) = ℓ (ω X (x * h))
    rw [hK k hk h hh X x, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end ArtinGaloisProofs.HarmonicSpanFinite

theorem ArtinGalois.HarmonicFormComparison.harmonicSmoothOfKFinite_holds : ArtinGalois.HarmonicFormComparison.HarmonicSmoothOfKFinite := by
  unfold ArtinGalois.HarmonicFormComparison.HarmonicSmoothOfKFinite
  intro hKt hDec hP B D j wt V _ _ σ ρi hwt hext U Uw S f A hn hLev hSph hReg hSat hGE i _ ω hω
  have : FiniteDimensional ℂ V := (hDec D j wt σ ρi hwt hext).1
  refine ⟨hω.1, fun X ℓ => ?_, hω.2.2.1, hω.2.2.2⟩
  exact hKt hP D j wt σ ρi hwt hext U Uw S f A hn hLev hSph hReg hSat hGE _
    (ArtinGaloisProofs.HarmonicSpanFinite.isKFiniteLevelSubspace_sp D j ρi U _ ω hω) _ (Submodule.subset_span ⟨(X, ℓ), rfl⟩)
