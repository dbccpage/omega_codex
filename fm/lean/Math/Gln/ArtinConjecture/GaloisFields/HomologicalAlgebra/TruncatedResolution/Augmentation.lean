import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.TruncatedResolution.Projective
set_option autoImplicit false
open scoped Matrix
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinGaloisProofs.HomComplexMatrixModel
open IntegralDuality IntegralDuality.FreeResolutionFromExactness
variable {Γ : Type} [Group Γ] (Fr : FiniteFreeGroupRingResolution Γ PUnit) (nn : ℕ)

theorem truncatedComplex_d (j : ℕ) : (truncatedComplex Fr nn).d (j + 1) j = dT Fr nn j := by simp [truncatedComplex]

def pt : vRep Γ PUnit ⟶ Rep.trivial ℤ Γ ℤ :=
  Rep.ofHom ⟨Finsupp.lapply PUnit.unit, fun g => LinearMap.ext fun y => by
    show (Finsupp.mapDomain (fun x : PUnit => g • x) y) PUnit.unit = y PUnit.unit
    have h : (fun x : PUnit => g • x) = id := funext fun _ => Subsingleton.elim _ _
    rw [h, Finsupp.mapDomain_id]⟩

def truncatedAugmentation : TruncatedResolutionTerm Fr nn 0 ⟶ Rep.trivial ℤ Γ ℤ := iT Fr nn 0 ≫ resolutionAugmentation Fr ≫ pt

theorem truncatedAugmentation_apply (x : TruncatedResolutionTerm Fr nn 0) :
    (truncatedAugmentation Fr nn).hom x = ((resolutionAugmentation Fr).hom (x : Fin (Fr.m 0) →₀ MonoidAlgebra ℤ Γ)) PUnit.unit := rfl

theorem dT_comp_epsT_eq_zero : dT Fr nn 0 ≫ truncatedAugmentation Fr nn = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun y => ?_))
  change ((resolutionAugmentation Fr).hom ((dF Fr 0).hom (y : Fin (Fr.m 1) →₀ MonoidAlgebra ℤ Γ))) PUnit.unit = 0
  rw [resolutionAugmentation_differential]; rfl

variable (hex : ∃ Y : Matrix (Fin (Fr.m nn)) (Fin (Fr.m (nn + 1))) (MonoidAlgebra ℤ Γ), Fr.d nn * Y * Fr.d nn = Fr.d nn)
include hex

theorem exists_truncatedDifferential_eq_of_boundary (k : ℕ) (x : TruncatedResolutionTerm Fr nn k) (z : Fin (Fr.m (k + 1)) → MonoidAlgebra ℤ Γ)
    (hz : ⇑(x : Fin (Fr.m k) →₀ MonoidAlgebra ℤ Γ) = z ᵥ* Fr.d k) : ∃ y : TruncatedResolutionTerm Fr nn (k + 1), (dT Fr nn k).hom y = x := by
  rcases lt_trichotomy (k + 1) nn with h | h | h
  · refine ⟨⟨Finsupp.equivFunOnFinite.symm z, mem_lt Fr nn h _⟩, Subtype.ext (DFunLike.coe_injective ?_)⟩
    rw [truncatedDifferential_apply, resolution_differential_eq_vecMul, hz]; rfl
  · subst h
    refine ⟨⟨Finsupp.equivFunOnFinite.symm (z ᵥ* TruncationIdempotent Fr (k + 1) (k + 1)), ?_⟩, Subtype.ext (DFunLike.coe_injective ?_)⟩
    · rw [mem_truncationTerm_iff, Finsupp.coe_equivFunOnFinite_symm, Matrix.vecMul_vecMul, Em_idem Fr (k + 1) hex]
    · rw [truncatedDifferential_apply, resolution_differential_eq_vecMul, hz, Finsupp.coe_equivFunOnFinite_symm, Matrix.vecMul_vecMul, pass Fr (k + 1) _ (d_mul_d Fr k)]
  · have hx0 : (x : Fin (Fr.m k) →₀ MonoidAlgebra ℤ Γ) = 0 := by
      rcases Nat.lt_or_ge nn k with h' | h'
      · exact mem_gt Fr nn h' _ x.2
      · have hk : k = nn := by omega
        subst hk
        have hm := (mem_truncationTerm_iff Fr k k _).1 x.2
        rw [hz, kill Fr k hex] at hm
        apply DFunLike.coe_injective
        rw [hz, ← hm]; rfl
    refine ⟨0, Subtype.ext ?_⟩
    rw [map_zero, hx0]; rfl

theorem exT (n : ℕ) (x : TruncatedResolutionTerm Fr nn (n + 1)) (hx : (dT Fr nn n).hom x = 0) :
    ∃ y : TruncatedResolutionTerm Fr nn (n + 2), (dT Fr nn (n + 1)).hom y = x := by
  have h1 : ⇑(x : Fin (Fr.m (n + 1)) →₀ MonoidAlgebra ℤ Γ) ᵥ* Fr.d n = 0 := by
    have := congrArg (fun w : TruncatedResolutionTerm Fr nn n => ⇑(w : Fin (Fr.m n) →₀ MonoidAlgebra ℤ Γ)) hx
    change ⇑((dF Fr n).hom (x : Fin (Fr.m (n + 1)) →₀ MonoidAlgebra ℤ Γ)) = ⇑(0 : Fin (Fr.m n) →₀ MonoidAlgebra ℤ Γ) at this
    rwa [resolution_differential_eq_vecMul, Finsupp.coe_zero] at this
  obtain ⟨z, hz⟩ := (Fr.ex n _).1 h1
  exact exists_truncatedDifferential_eq_of_boundary Fr nn hex (n + 1) x z hz

theorem truncatedComplex_exact_at_zero (x : TruncatedResolutionTerm Fr nn 0) (hx : (truncatedAugmentation Fr nn).hom x = 0) : ∃ y : TruncatedResolutionTerm Fr nn 1, (dT Fr nn 0).hom y = x := by
  have h1 : ∑ i, permutationGroupRingAction ((x : Fin (Fr.m 0) →₀ MonoidAlgebra ℤ Γ) i) (Fr.e i) = 0 := by
    rw [← resolutionAugmentation_apply]
    ext u
    exact hx
  obtain ⟨z, hz⟩ := (Fr.ex0 _).1 h1
  exact exists_truncatedDifferential_eq_of_boundary Fr nn hex 0 x z hz

theorem truncatedAugmentation_surjective : Function.Surjective (truncatedAugmentation Fr nn).hom := by
  intro t
  obtain ⟨x0, hx0⟩ := resolutionAugmentation_surjective Fr (Finsupp.single PUnit.unit t)
  rcases Nat.eq_zero_or_pos nn with h | h
  · subst h
    refine ⟨⟨Finsupp.equivFunOnFinite.symm (⇑x0 ᵥ* TruncationIdempotent Fr 0 0), ?_⟩, ?_⟩
    · rw [mem_truncationTerm_iff, Finsupp.coe_equivFunOnFinite_symm, Matrix.vecMul_vecMul, Em_idem Fr 0 hex]
    have e1 : Finsupp.equivFunOnFinite.symm (⇑x0 ᵥ* TruncationIdempotent Fr 0 0) =
        x0 - Finsupp.equivFunOnFinite.symm ((⇑x0 ᵥ* DifferentialInnerInverse Fr 0) ᵥ* Fr.d 0) := by
      apply DFunLike.coe_injective
      rw [Finsupp.coe_sub, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm, Em_eq,
        Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_vecMul]
    have e2 : (resolutionAugmentation Fr).hom (Finsupp.equivFunOnFinite.symm ((⇑x0 ᵥ* DifferentialInnerInverse Fr 0) ᵥ* Fr.d 0)) = 0 := by
      rw [resolutionAugmentation_apply]
      exact (Fr.ex0 _).2 ⟨_, rfl⟩
    change ((resolutionAugmentation Fr).hom (Finsupp.equivFunOnFinite.symm (⇑x0 ᵥ* TruncationIdempotent Fr 0 0))) PUnit.unit = t
    have e3 := (resolutionAugmentation Fr).hom.toLinearMap.map_sub x0 (Finsupp.equivFunOnFinite.symm ((⇑x0 ᵥ* DifferentialInnerInverse Fr 0) ᵥ* Fr.d 0))
    change (resolutionAugmentation Fr).hom (x0 - _) = (resolutionAugmentation Fr).hom x0 - (resolutionAugmentation Fr).hom _ at e3
    rw [e1, e3, e2, sub_zero, hx0]
    simp
  · refine ⟨⟨x0, mem_lt Fr nn h _⟩, ?_⟩
    change ((resolutionAugmentation Fr).hom x0) PUnit.unit = t
    rw [hx0]; simp

def resT : ProjectiveResolution (Rep.trivial ℤ Γ ℤ) where
  complex := truncatedComplex Fr nn
  projective k := projective_truncationTerm Fr nn hex k
  π := ((truncatedComplex Fr nn).toSingle₀Equiv _).symm ⟨truncatedAugmentation Fr nn, by
    rw [truncatedComplex_d Fr nn 0]; exact dT_comp_epsT_eq_zero Fr nn⟩
  quasiIso := KerImHomotopyInvariance.qIso_of (K := truncatedComplex Fr nn) (truncatedAugmentation Fr nn) _
    (fun x hx => by rw [truncatedComplex_d Fr nn 0]; exact truncatedComplex_exact_at_zero Fr nn hex x hx)
    (truncatedAugmentation_surjective Fr nn hex)
    (fun n x hx => by
      rw [truncatedComplex_d Fr nn n] at hx
      rw [truncatedComplex_d Fr nn (n + 1)]
      exact exT Fr nn hex n x hx)

end ArtinGaloisProofs.HomComplexMatrixModel
