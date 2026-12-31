import Gln.ArtinConjecture.GaloisFields.Families.ControlTheorem.TwistHeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.HighestWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ControlPPartTwist
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B}

theorem pPart_mul (g h : FiniteAdelicGL₁₁ D) : pPart D (g * h) = pPart D g * pPart D h :=
  funext fun w => map_mul (atW D w.1) g h

theorem pPart_one' : pPart D (1 : FiniteAdelicGL₁₁ D) = 1 :=
  funext fun w => map_one (atW D w.1)

theorem rep_tprod_eq_tprod_tensorPowerDetRep {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (x : PadicGeneralLinearProduct D) (f : (i : Fac D) → TensorPowerDetModel (Ql B.p) D.N (W i.tau).m) :
    WeylModulePadicRepresentation W x (PiTensorProduct.tprod (Ql B.p) f) =
      PiTensorProduct.tprod (Ql B.p) fun i => tensorPowerDetRep (Ql B.p) D.N (W i.tau).m (W i.tau).k (embeddingFactorHom D i x) (f i) := by
  simp [WeylModulePadicRepresentation, WeylData.ξ, PiTensorProduct.mapMonoidHom, PiTensorProduct.map_tprod]

theorem tensorSpan_stable {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (x : PadicGeneralLinearProduct D) : ∀ v ∈ PureTensorSpan₂ W, WeylModulePadicRepresentation W x v ∈ PureTensorSpan₂ W := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, hf, rfl⟩ := hy
    rw [rep_tprod_eq_tprod_tensorPowerDetRep]
    exact Submodule.subset_span ⟨_, fun i => (W i.tau).stab _ _ (hf i), rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy

def aS {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (g : FiniteAdelicGL₁₁ D) : PureTensorSpan₂ W →ₗ[Ql B.p] PureTensorSpan₂ W :=
  (WeylModulePadicRepresentation W (pPart D g)).restrict (tensorSpan_stable W (pPart D g))

theorem aS_apply {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (g : FiniteAdelicGL₁₁ D) (v : PureTensorSpan₂ W) :
    ((aS W g v : PureTensorSpan₂ W) : AmbientWeightTensorSpace W) = WeylModulePadicRepresentation W (pPart D g) (v : AmbientWeightTensorSpace W) := rfl

def latticeBaseChangeEquiv (c : Coef B) {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {Lt : Submodule c.O (AmbientWeightTensorSpace W)} (hF : FullO2 c Lt) :
    TensorProduct c.O (Ql B.p) Lt ≃ₗ[Ql B.p] PureTensorSpan₂ W :=
  (LinearEquiv.ofInjective (LinearMap.liftBaseChange (Ql B.p) Lt.subtype) hF.1).trans (LinearEquiv.ofEq _ _ hF.2)

theorem latticeBaseChangeEquiv_apply (c : Coef B) {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {Lt : Submodule c.O (AmbientWeightTensorSpace W)} (hF : FullO2 c Lt)
    (m : TensorProduct c.O (Ql B.p) Lt) :
    ((latticeBaseChangeEquiv c hF m : PureTensorSpan₂ W) : AmbientWeightTensorSpace W) = LinearMap.liftBaseChange (Ql B.p) Lt.subtype m := rfl

theorem tw_of (c : Coef B) {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {Lt : Submodule c.O (AmbientWeightTensorSpace W)} (U' : Subgroup (FiniteAdelicGL₁₁ D))
    (hF : FullO2 c Lt) (hA : TwIsAct Lt (Ql B.p) (fun u : U' => pPart D u.1) (fun _ => 1)) :
    TwistIntertwiner (M := TensorProduct c.O (Ql B.p) Lt) (V := PureTensorSpan₂ W) D U' (algebraicCoeffRepPadic D c U' Lt) (aS W) (latticeBaseChangeEquiv c hF) where
  one := LinearMap.ext fun v => Subtype.ext (by rw [aS_apply, pPart_one', map_one]; rfl)
  mul g h := LinearMap.ext fun v => Subtype.ext (by
    rw [LinearMap.comp_apply, aS_apply, aS_apply, aS_apply, pPart_mul, map_mul]; rfl)
  u u m := by
    apply Subtype.ext
    rw [aS_apply, latticeBaseChangeEquiv_apply, latticeBaseChangeEquiv_apply]
    have e : algebraicCoeffRepPadic D c U' Lt u = twAct Lt (Ql B.p) (fun u : U' => pPart D u.1) (fun _ => 1) u := by
      simp only [algebraicCoeffRepPadic, twRep, dif_pos (show _ ∧ _ from ⟨hA.2.1, hA.2.2⟩)]
      rfl
    rw [e, twAct, dif_pos (hA.1 u)]
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul q l =>
      simp [LinearMap.liftBaseChange_tmul, LinearMap.baseChange_tmul]
      rfl
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
end ArtinGaloisProofs.ControlPPartTwist
