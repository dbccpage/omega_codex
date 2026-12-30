import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.SemilinearTensorTwist
open DworkFamily.St (Ql)

def Tw {L : Type} [Field L] (_s : L →+* L) (N : Type) : Type := N

instance twAdd {L : Type} [Field L] (s : L →+* L) (N : Type) [AddCommGroup N] : AddCommGroup (Tw s N) :=
  inferInstanceAs (AddCommGroup N)

instance twModule {L : Type} [Field L] (s : L →+* L) (N : Type) [AddCommGroup N] [Module L N] : Module L (Tw s N) :=
  Module.compHom N s

lemma exists_semilinearMap_piTensorProduct {L : Type} [Field L] (s : L →+* L) {ι : Type} (M M' : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module L (M i)] [∀ i, AddCommGroup (M' i)] [∀ i, Module L (M' i)] (g : ∀ i, M i →ₛₗ[s] M' i) :
    ∃ F : PiTensorProduct L M →ₛₗ[s] PiTensorProduct L M',
      ∀ x, F (PiTensorProduct.tprod L x) = PiTensorProduct.tprod L (fun i => g i (x i)) := by
  let φ : MultilinearMap L M (Tw s (PiTensorProduct L M')) :=
    { toFun := fun x => (PiTensorProduct.tprod L (fun i => g i (x i)) : PiTensorProduct L M')
      map_update_add' := by
        intro _ m i x y
        have h : ∀ v, (fun j => g j (Function.update m i v j)) = Function.update (fun j => g j (m j)) i (g i v) :=
          fun v => funext fun j => Function.apply_update (fun k => g k) m i v j
        show (PiTensorProduct.tprod L (fun j => g j (Function.update m i (x + y) j)) : PiTensorProduct L M') = _
        rw [h, map_add, MultilinearMap.map_update_add, ← h, ← h]
        rfl
      map_update_smul' := by
        intro _ m i r x
        have h : ∀ v, (fun j => g j (Function.update m i v j)) = Function.update (fun j => g j (m j)) i (g i v) :=
          fun v => funext fun j => Function.apply_update (fun k => g k) m i v j
        show (PiTensorProduct.tprod L (fun j => g j (Function.update m i (r • x) j)) : PiTensorProduct L M') = _
        rw [h, LinearMap.map_smulₛₗ, MultilinearMap.map_update_smul, ← h]
        rfl }
  refine ⟨{ toFun := fun z => (PiTensorProduct.lift φ z : Tw s (PiTensorProduct L M'))
            map_add' := fun a b => (PiTensorProduct.lift φ).map_add a b
            map_smul' := fun r a => (PiTensorProduct.lift φ).map_smul r a }, fun x => ?_⟩
  exact PiTensorProduct.lift.tprod (φ := φ) x

section fields
variable {p : ℕ} [Fact p.Prime]

lemma continuous_algEquiv {E : IntermediateField ℚ_[p] (Ql p)} (s : Ql p ≃ₐ[E] Ql p) : Continuous s := by
  have h : ∀ x : Ql p, ‖s x‖ = ‖x‖ := fun x =>
    (spectralNorm_eq_of_equiv (AlgEquiv.restrictScalars ℚ_[p] s) x).symm
  have hi : Isometry s := AddMonoidHomClass.isometry_of_norm s h
  exact hi.continuous

end fields

open ArtinGalois.Fam in
def gT {L : Type} [Field L] {n m : ℕ} (s : L →+* L) : ∀ j, TensorModelFactor L n m j →ₛₗ[s] TensorModelFactor L n m j
  | .inl _ =>
      { toFun := fun (f : Fin n → L) => ((fun r => s (f r)) : Fin n → L)
        map_add' := fun (f f' : Fin n → L) => funext fun r => map_add s (f r) (f' r)
        map_smul' := fun a (f : Fin n → L) => funext fun r => map_mul s a (f r) }
  | .inr _ =>
      { toFun := fun (f : L) => (s f : L)
        map_add' := fun (f f' : L) => map_add s f f'
        map_smul' := fun a (f : L) => map_mul s a f }

open ArtinGalois.Fam in
lemma gT_eq {L : Type} [Field L] {n m : ℕ} (s : L →+* L) (f : ∀ j, TensorModelFactor L n m j) :
    (fun j => gT s j (f j)) = sT s f := by
  funext j
  rcases j with q | u <;> rfl

end ArtinGaloisProofs.SemilinearTensorTwist

namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGaloisProofs.SemilinearTensorTwist

theorem basicWeightGaloisActionExists_holds {B : Base} : BasicWeightGaloisActionExists (B := B) := by
  intro D c W0 s
  let s0 : Ql B.p →+* Ql B.p := s.toRingEquiv.toRingHom
  have hs : Continuous s := continuous_algEquiv s
  have hs' : Continuous s.symm := continuous_algEquiv s.symm
  let e : Fac D ≃ Fac D := Equiv.sigmaCongrRight fun w =>
    { toFun := fun σ => ⟨(s : Ql B.p →+* Ql B.p).comp σ.1, hs.comp σ.2⟩
      invFun := fun σ => ⟨(s.symm : Ql B.p →+* Ql B.p).comp σ.1, hs'.comp σ.2⟩
      left_inv := fun σ => Subtype.ext (RingHom.ext fun x => s.symm_apply_apply _)
      right_inv := fun σ => Subtype.ext (RingHom.ext fun x => s.apply_symm_apply _) }
  obtain ⟨G, hG⟩ := exists_semilinearMap_piTensorProduct s0 (TensorModelFactor (Ql B.p) D.N W0.m) (TensorModelFactor (Ql B.p) D.N W0.m) (gT s0)
  obtain ⟨F, hF⟩ := exists_semilinearMap_piTensorProduct s0 (fun _ : Fac D => TensorPowerDetModel (Ql B.p) D.N W0.m)
    (fun _ : Fac D => TensorPowerDetModel (Ql B.p) D.N W0.m) (fun _ => G)
  let R := PiTensorProduct.reindex (Ql B.p) (fun _ : Fac D => TensorPowerDetModel (Ql B.p) D.N W0.m) e
  refine ⟨{ toFun := fun z => R (F z), map_zero' := ?_, map_add' := ?_ }, ?_, ?_⟩
  · exact (congrArg R (map_zero F)).trans (map_zero R)
  · intro a b
    exact (congrArg R (map_add F a b)).trans (map_add R _ _)
  · intro r x
    exact (congrArg R (F.map_smulₛₗ r x)).trans (R.map_smul _ _)
  · intro m m' h
    show R (F (PiTensorProduct.tprod (Ql B.p) fun i => PiTensorProduct.tprod (Ql B.p) (m i))) = _
    refine ((congrArg R (hF _)).trans (PiTensorProduct.reindex_tprod e _)).trans ?_
    refine congrArg (PiTensorProduct.tprod (Ql B.p)) (funext fun i => ?_)
    refine (hG _).trans (congrArg (PiTensorProduct.tprod (Ql B.p)) ?_)
    rw [gT_eq]
    obtain ⟨w, σ⟩ := i
    exact (h w σ _ (RingHom.ext fun x => s.apply_symm_apply _)).symm

theorem basicWeightGaloisActionExistsAllBases_holds : BasicWeightGaloisActionExistsAllBases := fun B => basicWeightGaloisActionExists_holds (B := B)

end ArtinGalois.Fam
