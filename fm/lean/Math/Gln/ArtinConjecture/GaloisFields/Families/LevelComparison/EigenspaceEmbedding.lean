import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.TwistedAction
set_option autoImplicit false
open CategoryTheory NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenspaceEmbedding
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}
  {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {Mp : Type} [AddCommGroup Mp] [Module (Ql B.p) Mp] {σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp}
  {k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)}

def phiLin (c : Coef B) (k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)) (g : FiniteAdelicGL₁₁ D) : LatticeScalarExtension W0 (c := c) →ₗ[Ql B.p] Mp :=
  k.symm.toLinearMap ∘ₗ ((WeylModulePadicRepresentation (WFb W0) (pPart D g)).restrict fun _ h => basic_coefficient_rep_mem_subspace _ h) ∘ₗ (jE c W0).toLinearMap

theorem k_phiLin (g : FiniteAdelicGL₁₁ D) (x : LatticeScalarExtension W0 (c := c)) :
    ((k (phiLin c k g x) : WeylModuleTensorSpan (WFb W0)) : AmbientWeightTensorSpace (WFb W0)) = WeylModulePadicRepresentation (WFb W0) (pPart D g) (latticeBaseChangeMap W0 x) := by
  simp [phiLin]

theorem k_ext {a b : Mp} (h : ((k a : WeylModuleTensorSpan (WFb W0)) : AmbientWeightTensorSpace (WFb W0)) = ((k b : WeylModuleTensorSpan (WFb W0)) : AmbientWeightTensorSpace (WFb W0))) : a = b :=
  k.injective (Subtype.ext h)

theorem phi_shift (ht : IsNebentypusTwistedAction W0 f cc) (x : Fu D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc)
    (g : FiniteAdelicGL₁₁ D) : phiLin c k (g * u) (x.1 (g * u)) = (((invNebentypusAtPoint f u)⁻¹ : (Ql B.p)ˣ) : Ql B.p) • phiLin c k g (x.1 g) := by
  apply k_ext (k := k)
  rw [k_phiLin, map_smul, Submodule.coe_smul, k_phiLin, x.2 ⟨u, hu⟩ g, latticeBaseChangeMap_twistedAction ht, map_smul, ← Module.End.mul_apply,
    ← map_mul, ← pPart_mul]
  rw [show ((⟨u, hu⟩ : LevelSubgroup D n cc)⁻¹).1 = u⁻¹ from rfl, mul_inv_cancel_right]
  exact invNebentypusAtPoint_inv_smul ht (basic_coefficient_rep_mem_subspace _ (latticeBaseChangeMap_mem _)) hu

theorem eigenspace_embedding_mem_functions (hl : IsAdmissibleComparisonLevel W0 f cc U' Uw) (x : Fu D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) :
    (fun g => phiLin c k g (x.1 g)) ∈ LevelInvariantFunctions₂ D (R := Ql B.p) (M := Mp) U' := by
  intro u hu g
  show phiLin c k (g * u) (x.1 (g * u)) = phiLin c k g (x.1 g)
  rw [phi_shift hl.2.2.2.2 x (hl.2.2.1 hu) g]
  apply k_ext (k := k)
  rw [map_smul, Submodule.coe_smul]
  generalize hb : ((k (phiLin c k g (x.1 g)) : WeylModuleTensorSpan (WFb W0)) : AmbientWeightTensorSpace (WFb W0)) = b
  have hbm : b ∈ WeylModuleTensorSpan (WFb W0) := hb ▸ Subtype.property _
  rw [← invNebentypusAtPoint_inv_smul hl.2.2.2.2 hbm (hl.2.2.1 hu)]
  exact invNebentypusAtPoint_smul_eq_self hl hbm (inv_mem hu)

def phi (hl : IsAdmissibleComparisonLevel W0 f cc U' Uw) (hk : IsPadicCoefficientModule W0 σp k) :
    FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σp) :=
  Rep.ofHom ⟨{ toFun := fun x => ⟨fun g => phiLin c k g (x.1 g), eigenspace_embedding_mem_functions hl x⟩
               map_add' := fun x y => Subtype.ext (funext fun g => map_add _ _ _)
               map_smul' := fun r x => Subtype.ext (funext fun g => (phiLin c k g).map_smul r (x.1 g)) },
    fun γ => LinearMap.ext fun x => Subtype.ext (funext fun g => by
      show phiLin c k g (x.1 ((iK D γ)⁻¹ * g)) = σp γ (phiLin c k ((iK D γ)⁻¹ * g) (x.1 ((iK D γ)⁻¹ * g)))
      apply k_ext (k := k)
      rw [hk, k_phiLin, k_phiLin]
      show _ = WeylModulePadicRepresentation (WFb W0) (diagonalPadicEmbedding D γ) _
      rw [← Module.End.mul_apply, ← map_mul, ← pPart_diagonalEmbedding, ← pPart_mul, mul_inv_cancel_left])⟩

theorem phi_isPhi (hl : IsAdmissibleComparisonLevel W0 f cc U' Uw) (hk : IsPadicCoefficientModule W0 σp k) : IsPhi W0 f cc U' σp k (phi hl hk) :=
  fun x g => k_phiLin (k := k) g (x.1 g)

theorem phiLin_inj (g : FiniteAdelicGL₁₁ D) : Function.Injective (phiLin c k g) := by
  intro a b h
  have e := congrArg (fun m => ((k m : WeylModuleTensorSpan (WFb W0)) : AmbientWeightTensorSpace (WFb W0))) h
  simp only [k_phiLin] at e
  have := congrArg (WeylModulePadicRepresentation (WFb W0) (pPart D g)⁻¹) e
  simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this
  exact latticeBaseChangeMap_injective₂ this

theorem main : ArtinGalois.Fam.PhiModA := by
  unfold ArtinGalois.Fam.PhiModA
  intro B D c W0 n χ f _ cc U' Uw hl Mp _ _ σp k hk
  refine ⟨phi hl hk, phi_isPhi hl hk, fun x y h => Subtype.ext (funext fun g => phiLin_inj (k := k) g ?_), fun F => ⟨?_, ?_⟩⟩
  · exact congrFun (congrArg Subtype.val h) g
  · rintro ⟨x, rfl⟩ u hu g
    exact phi_shift hl.2.2.2.2 x hu g
  · intro hF
    have ht := hl.2.2.2.2
    let inv : FiniteAdelicGL₁₁ D → LatticeScalarExtension W0 (c := c) := fun g =>
      (jE c W0).symm ⟨WeylModulePadicRepresentation (WFb W0) (pPart D g)⁻¹ (k (F.1 g) : WeylModuleTensorSpan (WFb W0)), basic_coefficient_rep_mem_subspace _ (k (F.1 g)).2⟩
    have hj : ∀ g, latticeBaseChangeMap W0 (inv g) = WeylModulePadicRepresentation (WFb W0) (pPart D g)⁻¹ (k (F.1 g) : WeylModuleTensorSpan (WFb W0)) := fun g => by
      rw [← coe_latticeBaseChangeEquiv, LinearEquiv.apply_symm_apply]
    refine ⟨⟨inv, fun u g => latticeBaseChangeMap_injective₂ ?_⟩, Subtype.ext (funext fun g => k_ext (k := k) ?_)⟩
    · rw [latticeBaseChangeMap_twistedAction ht, hj, hj, hF u.1 u.2 g, map_smul, Submodule.coe_smul, map_smul, ← Module.End.mul_apply,
        ← map_mul, pPart_mul, _root_.mul_inv_rev, ← pPart_inv]
      exact (invNebentypusAtPoint_inv_smul ht (basic_coefficient_rep_mem_subspace _ (k _).2) u.2).symm
    · refine (phi_isPhi hl hk _ g).trans ?_
      show WeylModulePadicRepresentation (WFb W0) (pPart D g) (latticeBaseChangeMap W0 (inv g)) = _
      rw [hj, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

end ArtinGaloisProofs.EigenspaceEmbedding

theorem ArtinGalois.Fam.phiModA_holds : ArtinGalois.Fam.PhiModA := ArtinGaloisProofs.EigenspaceEmbedding.main
