import Gln.ArtinConjecture.GaloisFields.Families.CohomologyLattice.TorsionCoefficients
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyLattice.CoefficientLattice
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.TwistedAction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CohomologyLatticeFinite
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGalois.Fam.Intg

variable {B : Base} {D : Datum B} (W0 : BasicWeightData D)

def RestrictedCoefficientModule : Type := ↥((WeylModuleTensorSpan (WFb W0)).restrictScalars (Zbp B))

instance mvGroup : AddCommGroup (RestrictedCoefficientModule W0) := Submodule.addCommGroup ((WeylModuleTensorSpan (WFb W0)).restrictScalars (Zbp B))
instance mvModule : Module (Zbp B) (RestrictedCoefficientModule W0) := Submodule.module ((WeylModuleTensorSpan (WFb W0)).restrictScalars (Zbp B))

def restrictedModuleInclusion : RestrictedCoefficientModule W0 →ₗ[Zbp B] AmbientWeightTensorSpace (WFb W0) := ((WeylModuleTensorSpan (WFb W0)).restrictScalars (Zbp B)).subtype

instance isTorsionFree_coefficientModule : Module.IsTorsionFree (Zbp B) (RestrictedCoefficientModule W0) :=
  (Subtype.val_injective : Function.Injective (restrictedModuleInclusion W0)).moduleIsTorsionFree _ fun _ _ => rfl

def actRep : Representation (Zbp B) (PadicGeneralLinearProduct D) (RestrictedCoefficientModule W0) where
  toFun h := ((WeylModulePadicRepresentation (WFb W0) h).restrictScalars (Zbp B)).restrict fun x hx => ArtinGaloisProofs.CoefficientRepMembership.coefficient_rep_mem_subspace (WFb W0) h x hx
  map_one' := LinearMap.ext fun x => Subtype.ext (by
    show WeylModulePadicRepresentation (WFb W0) 1 x.1 = x.1
    rw [map_one]; rfl)
  map_mul' h h' := LinearMap.ext fun x => Subtype.ext (by
    show WeylModulePadicRepresentation (WFb W0) (h * h') x.1 = WeylModulePadicRepresentation (WFb W0) h (WeylModulePadicRepresentation (WFb W0) h' x.1)
    rw [map_mul]; rfl)

def pPartHom : FiniteAdelicGL₁₁ D →* PadicGeneralLinearProduct D := MonoidHom.mk' (pPart D) fun _ _ => funext fun _ => map_mul _ _ _

def act : Representation (Zbp B) (FiniteAdelicGL₁₁ D) (RestrictedCoefficientModule W0) := (actRep W0).comp pPartHom

def Lsub : Submodule (Zbp B) (RestrictedCoefficientModule W0) := (WeylModuleLattice (Zbp B) (WFb W0)).comap (restrictedModuleInclusion W0)

def vm (x : BasicWeightComplexSpace W0) : RestrictedCoefficientModule W0 := ⟨vv W0 x, x.2⟩
def mv (y : RestrictedCoefficientModule W0) : BasicWeightComplexSpace W0 := ⟨y.1, y.2⟩

theorem restrictScalars_coe_left_inverse (x : BasicWeightComplexSpace W0) : mv W0 (vm W0 x) = x := rfl
theorem vm_mv_cancel (y : RestrictedCoefficientModule W0) : vm W0 (mv W0 y) = y := rfl

theorem Vlam_le_restrictScalars_VS : WeylModuleLattice (Zbp B) (WFb W0) ≤ (WeylModuleTensorSpan (WFb W0)).restrictScalars (Zbp B) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, hf, rfl⟩
  exact Submodule.subset_span ⟨f, fun i =>
    (Submodule.span_le (p := ((WFb W0 i.tau).S).restrictScalars (Zbp B))).2 (fun y hy => hy.1) (hf i), rfl⟩

instance lsub_fin : Module.Finite (Zbp B) (Lsub W0) := by
  refine Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_injective (restrictedModuleInclusion W0) Subtype.val_injective ?_)
  rw [Lsub, Submodule.map_comap_eq, show LinearMap.range (restrictedModuleInclusion W0) = _ from Submodule.range_subtype _, inf_eq_right.2 (Vlam_le_restrictScalars_VS W0)]
  exact coefficient_lattice_fg W0

theorem quot_tors (m : RestrictedCoefficientModule W0 ⧸ Lsub W0) : ∃ a : Zbp B, a ≠ 0 ∧ a • m = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  obtain ⟨a, ha, h⟩ := exists_smul_mem_Vlam_of_mem_VS W0 y.2
  exact ⟨a, ha, by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact h⟩

theorem restrictScalars_rational_action_eq_act (γ : GL (Fin D.N) D.K) (x : BasicWeightComplexSpace W0) : vm W0 (complexWeightRep W0 γ x) = act W0 (iK D γ) (vm W0 x) := by
  refine Subtype.ext ?_
  show weylModuleRationalRepresentation D (WFb W0) γ (vv W0 x) = WeylModulePadicRepresentation (WFb W0) (pPart D (iK D γ)) (vv W0 x)
  rw [ArtinGaloisProofs.EigenspaceEmbedding.pPart_diagonalEmbedding]
  rfl

variable (U : Subgroup (FiniteAdelicGL₁₁ D)) (hU : ∀ u ∈ U, IsIntegralAboveP (pPart D u))

include hU in
theorem lsub_stab (u : U) (x : RestrictedCoefficientModule W0) (hx : x ∈ Lsub W0) : act W0 u x ∈ Lsub W0 :=
  ArtinGaloisProofs.LatticeIntegralStability.VRep_mem_Vlam_of_isIntegralAboveP (hU u u.2) hx

def rhoL : Representation (Zbp B) U (Lsub W0) where
  toFun u := (act W0 (u : FiniteAdelicGL₁₁ D)).restrict fun x hx => lsub_stab W0 U hU u x hx
  map_one' := LinearMap.ext fun x => Subtype.ext (by
    show act W0 1 x.1 = x.1
    rw [map_one]; rfl)
  map_mul' u v := LinearMap.ext fun x => Subtype.ext (by
    show act W0 ((u : FiniteAdelicGL₁₁ D) * v) x.1 = act W0 u (act W0 v x.1)
    rw [map_mul]; rfl)

def latticeQuotientRepresentation : Representation (Zbp B) U (RestrictedCoefficientModule W0 ⧸ Lsub W0) where
  toFun u := (Lsub W0).mapQ (Lsub W0) (act W0 (u : FiniteAdelicGL₁₁ D)) fun x hx => lsub_stab W0 U hU u x hx
  map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun x => congrArg (Submodule.Quotient.mk (p := Lsub W0)) (by
    show act W0 1 x = x
    rw [map_one]; rfl))
  map_mul' u v := Submodule.linearMap_qext _ (LinearMap.ext fun x => congrArg (Submodule.Quotient.mk (p := Lsub W0)) (by
    show act W0 ((u : FiniteAdelicGL₁₁ D) * v) x = act W0 u (act W0 v x)
    rw [map_mul]; rfl))

theorem act_act (g h : FiniteAdelicGL₁₁ D) (x : RestrictedCoefficientModule W0) : act W0 g (act W0 h x) = act W0 (g * h) x := by
  rw [map_mul]; rfl

def LatticeToTwisted : Fu D U (rhoL W0 U hU) →+ LevelInvariantFunctions₂ D (R := ℂ) (M := BasicWeightComplexSpace W0) U where
  toFun f := ⟨fun g => mv W0 (act W0 g (f.1 g : RestrictedCoefficientModule W0)), fun u hu g => congrArg (mv W0) (by
    have h := f.2 ⟨u, hu⟩ g
    rw [show f.1 (g * u) = rhoL W0 U hU (⟨u, hu⟩ : U)⁻¹ (f.1 g) from h]
    show act W0 (g * u) (act W0 u⁻¹ (f.1 g : RestrictedCoefficientModule W0)) = _
    rw [act_act, mul_inv_cancel_right])⟩
  map_zero' := Subtype.ext (funext fun g => Subtype.ext (by
    show restrictedModuleInclusion W0 (act W0 g (0 : RestrictedCoefficientModule W0)) = 0
    rw [map_zero]; rfl))
  map_add' f f' := Subtype.ext (funext fun g => congrArg (mv W0) (map_add (act W0 g) _ _))

def TwistedToTorsion : LevelInvariantFunctions₂ D (R := ℂ) (M := BasicWeightComplexSpace W0) U →+ Fu D U (latticeQuotientRepresentation W0 U hU) where
  toFun F := ⟨fun g => Submodule.Quotient.mk (act W0 g⁻¹ (vm W0 (F.1 g))), fun u g => by
    show Submodule.Quotient.mk (act W0 (g * (u : FiniteAdelicGL₁₁ D))⁻¹ (vm W0 (F.1 (g * u)))) =
      Submodule.Quotient.mk (act W0 ((u⁻¹ : U) : FiniteAdelicGL₁₁ D) (act W0 g⁻¹ (vm W0 (F.1 g))))
    rw [F.2 u u.2 g, act_act, Subgroup.coe_inv, mul_inv_rev]⟩
  map_zero' := Subtype.ext (funext fun g => (congrArg Submodule.Quotient.mk (map_zero (act W0 g⁻¹))).trans rfl)
  map_add' F F' := Subtype.ext (funext fun g =>
    (congrArg Submodule.Quotient.mk (map_add (act W0 g⁻¹) _ _)).trans rfl)

theorem QL_injective : Function.Injective (LatticeToTwisted W0 U hU) := by
  intro f f' h
  refine Subtype.ext (funext fun g => Subtype.ext ?_)
  have e : act W0 g (f.1 g : RestrictedCoefficientModule W0) = act W0 g (f'.1 g) := congrArg (fun F : LevelInvariantFunctions₂ D (R := ℂ) (M := BasicWeightComplexSpace W0) U => vm W0 (F.1 g)) h
  have e' := congrArg (act W0 g⁻¹) e
  rw [act_act, act_act, inv_mul_cancel, map_one] at e'
  exact e'

theorem inLat_QL (f : Fu D U (rhoL W0 U hU)) : InLat W0 (LatticeToTwisted W0 U hU f).1 := by
  intro g
  have h : act W0 g⁻¹ (act W0 g (f.1 g : RestrictedCoefficientModule W0)) = (f.1 g : RestrictedCoefficientModule W0) := by
    rw [act_act, inv_mul_cancel, map_one]; rfl
  have h' : act W0 g⁻¹ (act W0 g (f.1 g : RestrictedCoefficientModule W0)) ∈ Lsub W0 := by rw [h]; exact (f.1 g).2
  exact h'

theorem QL_surjective_onto_lattice (F : LevelInvariantFunctions₂ D (R := ℂ) (M := BasicWeightComplexSpace W0) U) (hF : InLat W0 F.1) : ∃ f, LatticeToTwisted W0 U hU f = F := by
  refine ⟨⟨fun g => ⟨act W0 g⁻¹ (vm W0 (F.1 g)), hF g⟩, fun u g => Subtype.ext ?_⟩, ?_⟩
  · show act W0 (g * (u : FiniteAdelicGL₁₁ D))⁻¹ (vm W0 (F.1 (g * u))) = act W0 ((u⁻¹ : U) : FiniteAdelicGL₁₁ D) (act W0 g⁻¹ (vm W0 (F.1 g)))
    rw [F.2 u u.2 g, act_act, Subgroup.coe_inv, mul_inv_rev]
  · refine Subtype.ext (funext fun g => ?_)
    show mv W0 (act W0 g (act W0 g⁻¹ (vm W0 (F.1 g)))) = F.1 g
    rw [act_act, mul_inv_cancel, map_one]
    rfl

theorem QL_equivariant (γ : GL (Fin D.N) D.K) (f : Fu D U (rhoL W0 U hU)) :
    LatticeToTwisted W0 U hU (EquivariantFunctionsRep D U (rhoL W0 U hU) γ f) = DiagonalInvariantFunctionsRep D U (complexWeightRep W0) γ (LatticeToTwisted W0 U hU f) := by
  refine Subtype.ext (funext fun g => ?_)
  show mv W0 (act W0 g (f.1 ((iK D γ)⁻¹ * g) : RestrictedCoefficientModule W0)) =
    mv W0 (vm W0 (complexWeightRep W0 γ (mv W0 (act W0 ((iK D γ)⁻¹ * g) (f.1 ((iK D γ)⁻¹ * g) : RestrictedCoefficientModule W0)))))
  rw [restrictScalars_rational_action_eq_act, vm_mv_cancel, act_act, mul_inv_cancel_left]

theorem QL_map_smul (a : Zbp B) (f : Fu D U (rhoL W0 U hU)) :
    LatticeToTwisted W0 U hU (a • f) = (B.iC (a : Ql B.p) : ℂ) • LatticeToTwisted W0 U hU f := by
  refine Subtype.ext (funext fun g => Subtype.ext ?_)
  show restrictedModuleInclusion W0 (act W0 g (a • (f.1 g : RestrictedCoefficientModule W0))) = B.iC.symm (B.iC (a : Ql B.p)) • restrictedModuleInclusion W0 (act W0 g (f.1 g : RestrictedCoefficientModule W0))
  rw [RingEquiv.symm_apply_apply, map_smul]
  rfl

theorem PT_equiv (γ : GL (Fin D.N) D.K) (F : LevelInvariantFunctions₂ D (R := ℂ) (M := BasicWeightComplexSpace W0) U) :
    TwistedToTorsion W0 U hU (DiagonalInvariantFunctionsRep D U (complexWeightRep W0) γ F) = EquivariantFunctionsRep D U (latticeQuotientRepresentation W0 U hU) γ (TwistedToTorsion W0 U hU F) := by
  refine Subtype.ext (funext fun g => ?_)
  show Submodule.Quotient.mk (act W0 g⁻¹ (vm W0 (complexWeightRep W0 γ (F.1 ((iK D γ)⁻¹ * g))))) =
    Submodule.Quotient.mk (act W0 ((iK D γ)⁻¹ * g)⁻¹ (vm W0 (F.1 ((iK D γ)⁻¹ * g))))
  rw [restrictScalars_rational_action_eq_act, act_act, mul_inv_rev, inv_inv]

theorem PT_smul (a : Zbp B) (F : LevelInvariantFunctions₂ D (R := ℂ) (M := BasicWeightComplexSpace W0) U) :
    TwistedToTorsion W0 U hU ((B.iC (a : Ql B.p) : ℂ) • F) = a • TwistedToTorsion W0 U hU F := by
  refine Subtype.ext (funext fun g => ?_)
  show Submodule.Quotient.mk (act W0 g⁻¹ (vm W0 ((B.iC (a : Ql B.p) : ℂ) • F.1 g))) =
    a • (Submodule.Quotient.mk (act W0 g⁻¹ (vm W0 (F.1 g))) : RestrictedCoefficientModule W0 ⧸ Lsub W0)
  rw [← Submodule.Quotient.mk_smul, ← map_smul (act W0 g⁻¹)]
  refine congrArg (fun y => Submodule.Quotient.mk (act W0 g⁻¹ y)) (Subtype.ext ?_)
  show B.iC.symm (B.iC (a : Ql B.p)) • vv W0 (F.1 g) = (a : Ql B.p) • vv W0 (F.1 g)
  rw [RingEquiv.symm_apply_apply]

theorem PT_surj : Function.Surjective (TwistedToTorsion W0 U hU) := by
  intro f
  let r : FiniteAdelicGL₁₁ D → FiniteAdelicGL₁₁ D := fun g => (QuotientGroup.mk g : FiniteAdelicGL₁₁ D ⧸ U).out
  refine ⟨⟨fun g => mv W0 (act W0 (r g) (Quotient.out (f.1 (r g)))), fun u hu g => ?_⟩, Subtype.ext (funext fun g => ?_)⟩
  · have : r (g * u) = r g := congrArg Quotient.out (QuotientGroup.eq.2 (by simpa using U.inv_mem hu))
    simp only [this]
  · show Submodule.Quotient.mk (act W0 g⁻¹ (act W0 (r g) (Quotient.out (f.1 (r g))))) = f.1 g
    have hm : g⁻¹ * r g ∈ U := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk g : FiniteAdelicGL₁₁ D ⧸ U)).symm
    rw [act_act]
    show latticeQuotientRepresentation W0 U hU ⟨_, hm⟩ (Submodule.Quotient.mk (Quotient.out (f.1 (r g)))) = f.1 g
    rw [show (Submodule.Quotient.mk (Quotient.out (f.1 (r g))) : RestrictedCoefficientModule W0 ⧸ Lsub W0) = f.1 (r g) from Quotient.out_eq _]
    have h := f.2 ⟨_, hm⟩ g
    rw [show g * ((⟨_, hm⟩ : U) : FiniteAdelicGL₁₁ D) = r g from mul_inv_cancel_left g (r g)] at h
    rw [h, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

theorem PT_zero {F : LevelInvariantFunctions₂ D (R := ℂ) (M := BasicWeightComplexSpace W0) U} (h : TwistedToTorsion W0 U hU F = 0) : InLat W0 F.1 := fun g => by
  have h' : (Submodule.Quotient.mk (act W0 g⁻¹ (vm W0 (F.1 g))) : RestrictedCoefficientModule W0 ⧸ Lsub W0) = 0 :=
    congrArg (fun f : Fu D U (latticeQuotientRepresentation W0 U hU) => f.1 g) h
  exact ((Submodule.Quotient.mk_eq_zero (Lsub W0)).1 h' :)

end ArtinGaloisProofs.CohomologyLatticeFinite
