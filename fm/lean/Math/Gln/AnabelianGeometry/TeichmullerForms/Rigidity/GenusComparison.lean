import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannRoch
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Tower

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open AbsoluteGrothendieck IntermediateField WithZero

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def Place.toLibrary : Place k F ≃ ResiduesAndForms.C.Res.Place k F where
  toFun v := ⟨v.ring, v.algebraMap_mem, v.ne_top⟩
  invFun V := ⟨V.1, V.2.2, V.2.1⟩

variable [IsAlgClosed k] [CharZero k] [IsFunctionField k F]

section coordinate
variable [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F]

theorem Place.ord_toLibrary (v : Place k F) {f : F} (hf : f ≠ 0) :
    FunctionFieldAdelesRiemannRoch.ord v.toLibrary f = v.ord f := by
  have e : v.toLibrary.1.valuation.IsEquiv v.valuation := Valuation.isEquiv_of_val_le_one fun _ =>
    (v.ring.valuation_le_one_iff _).trans v.valuation_le_one_iff.symm
  obtain ⟨t, ht⟩ := v.exists_valuation.choose_spec.1 (exp (-1))
  change v.valuation t = _ at ht
  have uniformiser : ResiduesAndForms.C.Res.IsUnif v.toLibrary t := by
    refine ⟨v.valuation.ne_zero_iff.1 (by simp [ht]), e.lt_one_iff_lt_one.2 ?_, fun a ha => (e a t).2 ?_⟩
    · rw [ht]; decide
    · rw [ht, ← lt_mul_exp_iff_le exp_ne_zero]
      exact e.lt_one_iff_lt_one.1 ha
  have := ((FunctionFieldAdelesRiemannRoch.primitivePartOrderPPoint_holds (k := k) (F := F)).1 _ t f uniformiser hf).1
  rw [← map_zpow₀, e.eq_iff] at this
  simp [Place.ord, this, ht]

variable (k F) in
theorem gen_eq_genus : FunctionFieldAdelesRiemannRoch.gen k F = genus k F := by
  classical
  obtain ⟨v⟩ : Nonempty (Place k F) := inferInstance
  let n : ℤ := 2 * (FunctionFieldAdelesRiemannRoch.gen k F + genus k F)
  have same : FunctionFieldAdelesRiemannRoch.LL (.single v.toLibrary n) = sections (.single v n) := by
    ext f
    by_cases hf : f = 0 <;> simp [FunctionFieldAdelesRiemannRoch.LL, mem_sections, hf, Place.toLibrary.surjective.forall,
      Place.ord_toLibrary, Finsupp.single_apply, neg_le_iff_add_nonneg]
  have h₁ := finrank_sections_of_lt (D := .single v n) (by rw [Finsupp.degree_single]; omega)
  have h₂ := (FunctionFieldAdelesRiemannRoch.riemann_roch_of_large_deg (D := .single v.toLibrary n) (by rw [FunctionFieldAdelesRiemannRoch.deg_single]; omega)).2
  rw [Finsupp.degree_single] at h₁
  rw [same, FunctionFieldAdelesRiemannRoch.deg_single, FunctionFieldAdelesRiemannRoch.dm, Submodule.span_eq] at h₂
  omega

end coordinate

variable (k F) in
theorem libraryGenus : ProPGrothendieck.IsFunctionFieldOfGenus k F (genus k F) := by
  obtain ⟨x, hx, _⟩ := IsFunctionField.exists_transcendental (k := k) (F := F)
  let e := RatFunc.algEquivOfTranscendental x hx
  let φ := k⟮x⟯.val.comp e.toAlgHom
  let _ := φ.toAlgebra
  have tower : IsScalarTower k (RatFunc k) F := .of_algHom φ
  have finite : φ.toRingHom.Finite :=
    (RingHom.finite_algebraMap (A := k⟮x⟯) (B := F)).2 ‹_› |>.comp e.toRingEquiv.finite
  have : FiniteDimensional (RatFunc k) F := finite
  exact ⟨_, this, tower, gen_eq_genus k F⟩

end MainClauses.AnabelianReciprocity.Forms.Rigidity
