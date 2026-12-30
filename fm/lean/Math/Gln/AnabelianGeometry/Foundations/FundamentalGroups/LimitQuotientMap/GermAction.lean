import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.RelativeDegree

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open IntermediateField

section
variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {T : ∀ i, IntermediateField (L i) (A i)} {Hs : ∀ i, Subgroup Gal(T i/L i)}
  {Sf As : Type} [Field Sf] [Field As] [Algebra Sf As] {Ts : IntermediateField Sf As}
  {Hst : Subgroup Gal(Ts/Sf)} {J : As →+* UP U A}
  (hI : FixedFieldImageEqGerms (k := k) T Hs Ts Hst J) {Q : Type} [Group Q]
  (rho : ∀ i, Q →* Gal(fixedField (Hs i)/L i))

def FixedFieldGermAction (q : Q) (y : fixedField Hst) : fixedField Hst :=
  Classical.choose (exists_action_of_fixedFieldImageEqGerms hI rho q y)

theorem fixedFieldGermAction_spec (q : Q) (y : fixedField Hst) (v : ∀ i, fixedField (Hs i))
    (hv : J ((y : Ts) : As) = mk U (fun i => (((v i : T i)) : A i))) :
    J ((FixedFieldGermAction hI rho q y : Ts) : As) =
      mk U (fun i => ((((rho i q (v i) : fixedField (Hs i)) : T i)) : A i)) :=
  Classical.choose_spec (exists_action_of_fixedFieldImageEqGerms hI rho q y) v hv

omit [∀ i, Field (k i)] [∀ i, Algebra (k i) (L i)] in
theorem fixedField_eq_of_embedding_eq {y z : fixedField Hst} (h : J ((y : Ts) : As) = J ((z : Ts) : As)) : y = z :=
  Subtype.ext (Subtype.ext (J.injective h))

theorem fixedFieldGermAction_add (q : Q) (y z : fixedField Hst) :
    FixedFieldGermAction hI rho q (y + z) = FixedFieldGermAction hI rho q y + FixedFieldGermAction hI rho q z := by
  obtain ⟨w, -, hw⟩ := fixedFieldGerm_fwd hI y
  obtain ⟨u, -, hu⟩ := fixedFieldGerm_fwd hI z
  have hs : J (((y + z : fixedField Hst) : Ts) : As) = mk U (fun i => (((w i + u i : fixedField (Hs i)) : T i) : A i)) := by
    have : (((y + z : fixedField Hst) : Ts) : As) = ((y : Ts) : As) + ((z : Ts) : As) := rfl
    rw [this, map_add, hw, hu, ← map_add]; rfl
  refine fixedField_eq_of_embedding_eq (A := A) (J := J) ?_
  have : (((FixedFieldGermAction hI rho q y + FixedFieldGermAction hI rho q z : fixedField Hst) : Ts) : As) =
      ((FixedFieldGermAction hI rho q y : Ts) : As) + ((FixedFieldGermAction hI rho q z : Ts) : As) := rfl
  rw [this, map_add, fixedFieldGermAction_spec hI rho q _ _ hs, fixedFieldGermAction_spec hI rho q _ _ hw,
    fixedFieldGermAction_spec hI rho q _ _ hu, ← map_add]
  congr 1; funext i; simp

theorem fixedFieldGermAction_mul (q : Q) (y z : fixedField Hst) :
    FixedFieldGermAction hI rho q (y * z) = FixedFieldGermAction hI rho q y * FixedFieldGermAction hI rho q z := by
  obtain ⟨w, -, hw⟩ := fixedFieldGerm_fwd hI y
  obtain ⟨u, -, hu⟩ := fixedFieldGerm_fwd hI z
  have hs : J (((y * z : fixedField Hst) : Ts) : As) = mk U (fun i => (((w i * u i : fixedField (Hs i)) : T i) : A i)) := by
    have : (((y * z : fixedField Hst) : Ts) : As) = ((y : Ts) : As) * ((z : Ts) : As) := rfl
    rw [this, map_mul, hw, hu, ← map_mul]; rfl
  refine fixedField_eq_of_embedding_eq (A := A) (J := J) ?_
  have : (((FixedFieldGermAction hI rho q y * FixedFieldGermAction hI rho q z : fixedField Hst) : Ts) : As) =
      ((FixedFieldGermAction hI rho q y : Ts) : As) * ((FixedFieldGermAction hI rho q z : Ts) : As) := rfl
  rw [this, map_mul, fixedFieldGermAction_spec hI rho q _ _ hs, fixedFieldGermAction_spec hI rho q _ _ hw,
    fixedFieldGermAction_spec hI rho q _ _ hu, ← map_mul]
  congr 1; funext i; simp

theorem fixedFieldGermAction_comp (q q' : Q) (y : fixedField Hst) :
    FixedFieldGermAction hI rho (q * q') y = FixedFieldGermAction hI rho q (FixedFieldGermAction hI rho q' y) := by
  obtain ⟨w, -, hw⟩ := fixedFieldGerm_fwd hI y
  refine fixedField_eq_of_embedding_eq (A := A) (J := J) ?_
  rw [fixedFieldGermAction_spec hI rho _ _ _ hw,
    fixedFieldGermAction_spec hI rho q _ _ (fixedFieldGermAction_spec hI rho q' _ _ hw)]
  congr 1; funext i; simp

theorem fixedFieldGermAction_one (y : fixedField Hst) : FixedFieldGermAction hI rho 1 y = y := by
  obtain ⟨w, -, hw⟩ := fixedFieldGerm_fwd hI y
  refine fixedField_eq_of_embedding_eq (A := A) (J := J) ?_
  rw [fixedFieldGermAction_spec hI rho _ _ _ hw, hw]
  congr 1; funext i; simp

variable {io : Sf → UP U L}
  (hJ : ∀ x, J (algebraMap Sf As x) = algebraMap (UP U L) (UP U A) (io x))
include hJ in
theorem fixedFieldGermAction_alg (q : Q) (x : Sf) :
    FixedFieldGermAction hI rho q (algebraMap Sf (fixedField Hst) x) = algebraMap Sf (fixedField Hst) x := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (I := eventuallyZeroIdeal U L) (io x)
  have hv : J (((algebraMap Sf (fixedField Hst) x : fixedField Hst) : Ts) : As) =
      mk U (fun i => (((algebraMap (L i) (fixedField (Hs i)) (f i) : fixedField (Hs i)) : T i) : A i)) := by
    have : (((algebraMap Sf (fixedField Hst) x : fixedField Hst) : Ts) : As) = algebraMap Sf As x := rfl
    rw [this, hJ, ← hf]; rfl
  refine fixedField_eq_of_embedding_eq (A := A) (J := J) ?_
  rw [fixedFieldGermAction_spec hI rho _ _ _ hv, hv]
  congr 1; funext i; rw [AlgEquiv.commutes]

def FixedFieldGermActionHom : Q →* (fixedField Hst ≃ₐ[Sf] fixedField Hst) where
  toFun q :=
    { toFun := FixedFieldGermAction hI rho q
      invFun := FixedFieldGermAction hI rho q⁻¹
      left_inv := fun y => by rw [← fixedFieldGermAction_comp, inv_mul_cancel, fixedFieldGermAction_one]
      right_inv := fun y => by rw [← fixedFieldGermAction_comp, mul_inv_cancel, fixedFieldGermAction_one]
      map_mul' := fixedFieldGermAction_mul hI rho q
      map_add' := fixedFieldGermAction_add hI rho q
      commutes' := fixedFieldGermAction_alg hI rho hJ q }
  map_one' := AlgEquiv.ext (fixedFieldGermAction_one hI rho)
  map_mul' := fun q q' => AlgEquiv.ext (fixedFieldGermAction_comp hI rho q q')

theorem fixedFieldGermActionHom_apply (q : Q) (y : fixedField Hst) :
    FixedFieldGermActionHom hI rho hJ q y = FixedFieldGermAction hI rho q y := rfl

end

end UltralimitFunctionField
end G
end PadicSections
