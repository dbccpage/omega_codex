import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.FunctionFields
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.IntermediateFields

namespace AbsoluteGrothendieck.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

theorem isOpen_coe_top_subgroup_atEveryPrime : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := by
  rw [Subgroup.coe_top]; exact isOpen_univ

theorem finiteDimensional_ratFunc_fixedField_top₃_atEveryPrime : FiniteDimensional (RatFunc (Qb p)) (T.M ⊤) := by
  obtain ⟨B, hB⟩ := T.fin
  have hle : Subalgebra.toSubmodule (T.M ⊤).toSubalgebra ≤
      Submodule.span (RatFunc (Qb p)) (B : Set T.KK) := by
    intro z hz
    refine hB z fun e he => ?_
    have ee : (e : ArithSemidirectProduct₂AtEveryPrime A) = SemidirectProduct.inl (e : ArithSemidirectProduct₂AtEveryPrime A).left :=
      SemidirectProduct.ext rfl (by rw [he, SemidirectProduct.right_inl])
    have hd : SemidirectProduct.inl (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ T.E := ee ▸ e.2
    have h1 : T.a (e : ArithSemidirectProduct₂AtEveryPrime A).left z = z := hz _ ⟨hd, Subgroup.mem_top _⟩
    rw [towerAction_eq_act_of_inl_mem₃_atEveryPrime T hd] at h1
    have e2 : e = ⟨_, hd⟩ := Subtype.ext ee
    rw [e2]; exact h1
  have : FiniteDimensional (RatFunc (Qb p)) (Subalgebra.toSubmodule (T.M ⊤).toSubalgebra) :=
    Submodule.finiteDimensional_of_le hle
  let e : (Subalgebra.toSubmodule (T.M ⊤).toSubalgebra) ≃ₗ[RatFunc (Qb p)] T.M ⊤ :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact Module.Finite.equiv e

theorem finiteDimensional_ratFunc_fixedField₃_atEveryPrime {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) : FiniteDimensional (RatFunc (Qb p)) (T.M V) := by
  have := finiteDimensional_ratFunc_fixedField_top₃_atEveryPrime T
  have h : V ≤ ⊤ := le_top
  have hpos : 0 < Module.finrank (T.M ⊤) (fixedIntermediateField₆AtEveryPrime T h) := by
    rw [finrank_fixedIntermediateField_eq_relIndex₃_atEveryPrime T h (isOpen_coe_top_subgroup_atEveryPrime) hV]; exact Nat.pos_of_ne_zero (relIndex_inf_ne_zero_of_isOpen₃_atEveryPrime T h hV)
  have : FiniteDimensional (T.M ⊤) (fixedIntermediateField₆AtEveryPrime T h) := Module.finite_of_finrank_pos hpos
  have : Module.Finite (RatFunc (Qb p)) (fixedIntermediateField₆AtEveryPrime T h) := Module.Finite.trans (T.M ⊤) (fixedIntermediateField₆AtEveryPrime T h)
  exact Module.Finite.equiv (fixedIntermediateFieldEquivAtEveryPrime T h)

theorem finrank_fixedField_eq_relIndex_mul₅_atEveryPrime {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (V' : Subgroup X.F) (hV' : IsOpen (V' : Set X.F))
    (h : V' ≤ V) : Module.finrank (RatFunc (Qb p)) (T.M V') =
      (T.D ⊓ V').relIndex (T.D ⊓ V) * Module.finrank (RatFunc (Qb p)) (T.M V) := by
  have := finiteDimensional_ratFunc_fixedField₃_atEveryPrime T hV
  rw [← (fixedIntermediateFieldEquivAtEveryPrime T h).finrank_eq, ← Module.finrank_mul_finrank (RatFunc (Qb p)) (T.M V) (fixedIntermediateField₆AtEveryPrime T h),
    finrank_fixedIntermediateField_eq_relIndex₃_atEveryPrime T h hV hV', mul_comm]

theorem exists_open_mem_fixedField₃_atEveryPrime (z : T.KK) : ∃ V' : Subgroup X.F, IsOpen (V' : Set X.F) ∧ z ∈ T.M V' := by
  obtain ⟨N, hN, hz⟩ := exists_open_forall_towerAction_eq_self_atEveryPrime T z
  exact ⟨N, hN, hz⟩

end

end AbsoluteGrothendieck.CrossedProductTowers.GA
