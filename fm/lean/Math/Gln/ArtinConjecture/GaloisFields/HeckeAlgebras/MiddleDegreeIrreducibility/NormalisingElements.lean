import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MiddleDegreeIrreducibility.EigenspacesAsKernels
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MiddleDegreeIrreducibility.SphericalVector
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProductLevel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Irreducibility
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TensorFactorIrreducibility
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open ArtinGalois ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems

theorem diagGL {R : Type} [Field R] {m : ℕ} (d : Fin m → R) (hd : ∀ a, d a ≠ 0) :
    ∃ g : GL (Fin m) R, g.val = Matrix.diagonal d :=
  ⟨⟨Matrix.diagonal d, Matrix.diagonal fun a => (d a)⁻¹, by simp [hd], by simp [hd]⟩, rfl⟩

theorem orbit_single {G : Type} [Group G] (U : Subgroup G) (u : G) (h : ∀ v ∈ U, u⁻¹ * v * u ∈ U) :
    MulAction.orbit U (u : G ⧸ U) = {(u : G ⧸ U)} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
  rintro q ⟨⟨v, hv⟩, rfl⟩
  refine ((QuotientGroup.eq (s := U)).2 ?_).symm
  show u⁻¹ * (v * u) ∈ U
  rw [← mul_assoc]
  exact h v hv

variable {B : Base} {D : Datum B}

theorem isRightTranslation_of_isHecke {U : Subgroup (FiniteAdelicGL₁₁ D)} {M : Type} [AddCommGroup M] [Module ℂ M]
    {σ : Representation ℂ (GL (Fin D.N) D.K) M} {u : FiniteAdelicGL₁₁ D} {φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)}
    (hn : ∀ v ∈ U, u⁻¹ * v * u ∈ U) (hφ : IsDoubleCosetHeckeOperator₃ D U σ u φ) : IsRightTranslation D U σ u φ := by
  intro F g
  rw [hφ F g, orbit_single U u hn, finsum_mem_singleton]
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U u
  rw [hk, ← mul_assoc, F.2 k k.2 (g * u)]

theorem localHeckeOperator_eq_apply_of_normalizes {x : LocalCorrespondence.LF} {m : ℕ} {σ : LocalCorrespondence.Irr x m} {U : Subgroup (GL (Fin m) x.K)} {g : GL (Fin m) x.K}
    {T : Fix σ U →ₗ[ℂ] Fix σ U} (hn : ∀ v ∈ U, g⁻¹ * v * g ∈ U) (hT : ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ U g T) (v : Fix σ U) :
    (T v : σ.V) = σ.π g v := by
  rw [hT v, orbit_single U g hn, finsum_mem_singleton]
  exact (ArtinGaloisProofs.LocalIrreducibility.F_mk σ U v.2 g)

theorem eig_smul {K V : Type} [Field K] [AddCommGroup V] [Module K V] (T : Module.End K V) (l a : K) :
    T.maxGenEigenspace a ≤ (l • T).maxGenEigenspace (l * a) := by
  intro x hx
  rw [Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  rw [mul_smul, ← smul_sub, smul_pow, LinearMap.smul_apply, hk, smul_zero]

theorem unit_le {V : Type} [AddCommGroup V] [Module (Ql B.p) V] (T : Module.End (Ql B.p) V) :
    unitPart T ≤ ⨆ a ∈ {a : Ql B.p | ‖a‖ = 1}, T.maxGenEigenspace a :=
  iSup_le fun a => le_biSup (fun b => T.maxGenEigenspace b) (show a.1 ∈ {a : Ql B.p | ‖a‖ = 1} from a.2)

theorem nil_le {V : Type} [AddCommGroup V] [Module (Ql B.p) V] (T : Module.End (Ql B.p) V) :
    nilPart T ≤ ⨆ a ∈ {a : Ql B.p | ‖a‖ < 1}, T.maxGenEigenspace a :=
  iSup_le fun a => le_biSup (fun b => T.maxGenEigenspace b) (show a.1 ∈ {a : Ql B.p | ‖a‖ < 1} from a.2)

theorem unit_smul_le {V : Type} [AddCommGroup V] [Module (Ql B.p) V] (T : Module.End (Ql B.p) V) (l : Ql B.p) :
    unitPart T ≤ ⨆ a ∈ {a : Ql B.p | ‖a‖ = ‖l‖}, (l • T).maxGenEigenspace a :=
  iSup_le fun a => le_trans (eig_smul T l a.1)
    (le_biSup (fun b => (l • T).maxGenEigenspace b) (show l * a.1 ∈ {a : Ql B.p | ‖a‖ = ‖l‖} by simp [a.2]))

end ArtinGaloisProofs.TensorFactorIrreducibility
