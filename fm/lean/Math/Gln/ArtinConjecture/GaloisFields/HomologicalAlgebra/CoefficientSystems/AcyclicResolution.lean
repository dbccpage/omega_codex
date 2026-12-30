import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ClassMap
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CoefficientSystems.ResolutionMorphisms
set_option autoImplicit false
open CategoryTheory groupCohomology
noncomputable section
namespace ArtinGaloisProofs.AcyclicResolution
open LocallySymmetricDeRham.KernelRepresentationShift

def IsAcyclicResolution {Γ : Type} [Group Γ] (M : Rep.{0} ℂ Γ) (R : LocallySymmetricDeRham.RepComplex ℂ Γ) (e : M ⟶ R.X 0) : Prop :=
  Function.Injective e.hom ∧ (∀ v, (R.d 0).hom v = 0 ↔ v ∈ Set.range e.hom) ∧
    (∀ k v, (R.d (k + 1)).hom v = 0 → v ∈ Set.range (R.d k).hom) ∧ ∀ k, LocallySymmetricDeRham.Acyc (R.X k)

def mkQ {Γ : Type} [Group Γ] (M : Rep.{0} ℂ Γ) (R : LocallySymmetricDeRham.RepComplex ℂ Γ) (e : M ⟶ R.X 0) (h : IsAcyclicResolution M R e) : AcyclicResolution₂ ℂ Γ :=
  { M := M, X := R.X, d := R.d, e := e, sq := R.sq, inj := h.1, ex0 := h.2.1, ex := h.2.2.1,
    ac := fun k j x => h.2.2.2 k j x }

def AcyclicResolutionClassMap (Γ : Type) [Group Γ] (M : Rep.{0} ℂ Γ) (R : LocallySymmetricDeRham.RepComplex ℂ Γ) (e : M ⟶ R.X 0) (k : ℕ) :
    R.X k → groupCohomology M k :=
  fun v => by classical exact if h : IsAcyclicResolution M R e then AcyclicResolution₂.cl k (mkQ M R e h) v else 0

theorem cohomologyClass_eq_resolution_cl {Γ : Type} [Group Γ] (M : Rep.{0} ℂ Γ) (R : LocallySymmetricDeRham.RepComplex ℂ Γ) (e : M ⟶ R.X 0) (h : IsAcyclicResolution M R e)
    (k : ℕ) (v : R.X k) : AcyclicResolutionClassMap Γ M R e k v = AcyclicResolution₂.cl k (mkQ M R e h) v := by
  unfold AcyclicResolutionClassMap
  exact dif_pos h

end ArtinGaloisProofs.AcyclicResolution

open ArtinGaloisProofs.AcyclicResolution LocallySymmetricDeRham.KernelRepresentationShift in
theorem ArtinGalois.HarmonicFormComparison.resN_holds : ArtinGalois.HarmonicFormComparison.NaturalClassMapExists := by
  unfold ArtinGalois.HarmonicFormComparison.NaturalClassMapExists
  refine ⟨AcyclicResolutionClassMap, ?_, ?_⟩
  · intro Γ _ M R e hi h0 hex hac
    have h : IsAcyclicResolution M R e := ⟨hi, h0, hex, hac⟩
    refine ⟨fun k x => ?_, fun k v v' t a b c d => ?_, fun v a b c => ?_, fun k v a b => ?_⟩
    · obtain ⟨v, hv, hx⟩ := cl_surj k (mkQ M R e h) x
      exact ⟨v, hv.1, hv.2, (cohomologyClass_eq_resolution_cl M R e h k v).trans hx⟩
    · rw [cohomologyClass_eq_resolution_cl M R e h, cohomologyClass_eq_resolution_cl M R e h, cohomologyClass_eq_resolution_cl M R e h]
      exact cl_lin k (mkQ M R e h) v v' t ⟨a, b⟩ ⟨c, d⟩
    · rw [cohomologyClass_eq_resolution_cl M R e h] at c
      exact cl_zero (mkQ M R e h) v ⟨a, b⟩ c
    · rw [cohomologyClass_eq_resolution_cl M R e h]
      exact cl_ker k (mkQ M R e h) v ⟨a, b⟩
  · intro Γ Γ' _ _ α M M' ψ R R' e e' F hi h0 hex hac hi' h0' hex' hac' hF hd he k v hv hdv
    have h : IsAcyclicResolution M R e := ⟨hi, h0, hex, hac⟩
    have h' : IsAcyclicResolution M' R' e' := ⟨hi', h0', hex', hac'⟩
    let G : ResolutionHomAlong α (mkQ M R e h) (mkQ M' R' e' h') :=
      { fM := ψ
        f := fun k => Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (F k) (fun g w => hF k g w))
        comm := fun k w => hd k w
        comm_e := fun m => he m }
    rw [cohomologyClass_eq_resolution_cl M R e h, cohomologyClass_eq_resolution_cl M' R' e' h']
    exact resolution_cl_naturality k (mkQ M R e h) (mkQ M' R' e' h') G v ⟨hv, hdv⟩
