import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.RelativeDegrees

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A)

theorem isOpen_top_subgroup : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := by
  rw [Subgroup.coe_top]; exact isOpen_univ

theorem finiteDimensional_fixedField_top₄ : FiniteDimensional (RatFunc (Qb p)) (T.M ⊤) := by
  obtain ⟨B, hB⟩ := T.fin
  have hle : Subalgebra.toSubmodule (T.M ⊤).toSubalgebra ≤
      Submodule.span (RatFunc (Qb p)) (B : Set T.KK) := by
    intro z hz
    refine hB z fun e he => ?_
    have ee : (e : ArithmeticSemidirectProduct A) = SemidirectProduct.inl (e : ArithmeticSemidirectProduct A).left :=
      SemidirectProduct.ext rfl (by rw [he, SemidirectProduct.right_inl])
    have hd : SemidirectProduct.inl (e : ArithmeticSemidirectProduct A).left ∈ T.E := ee ▸ e.2
    have h1 : T.a (e : ArithmeticSemidirectProduct A).left z = z := hz _ ⟨hd, Subgroup.mem_top _⟩
    rw [galoisTowerAction_eq_act_of_inl_mem T hd] at h1
    have e2 : e = ⟨_, hd⟩ := Subtype.ext ee
    rw [e2]; exact h1
  have : FiniteDimensional (RatFunc (Qb p)) (Subalgebra.toSubmodule (T.M ⊤).toSubalgebra) :=
    Submodule.finiteDimensional_of_le hle
  let e : (Subalgebra.toSubmodule (T.M ⊤).toSubalgebra) ≃ₗ[RatFunc (Qb p)] T.M ⊤ :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact Module.Finite.equiv e

theorem finiteDimensional_fixedField_of_isOpen₆ {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) : FiniteDimensional (RatFunc (Qb p)) (T.M V) := by
  have := finiteDimensional_fixedField_top₄ T
  have h : V ≤ ⊤ := le_top
  have hpos : 0 < Module.finrank (T.M ⊤) (relativeFixedField₂ T h) := by
    rw [finrank_relativeFixedField₂ T h (isOpen_top_subgroup) hV]; exact Nat.pos_of_ne_zero (relIndex_inf_ne_zero_of_isOpen₄ T h hV)
  have : FiniteDimensional (T.M ⊤) (relativeFixedField₂ T h) := Module.finite_of_finrank_pos hpos
  have : Module.Finite (RatFunc (Qb p)) (relativeFixedField₂ T h) := Module.Finite.trans (T.M ⊤) (relativeFixedField₂ T h)
  exact Module.Finite.equiv (relativeFixedFieldEquiv₂ T h)

theorem finrank_fixedField_eq_relIndex_mul₆ {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (V' : Subgroup X.F) (hV' : IsOpen (V' : Set X.F))
    (h : V' ≤ V) : Module.finrank (RatFunc (Qb p)) (T.M V') =
      (T.D ⊓ V').relIndex (T.D ⊓ V) * Module.finrank (RatFunc (Qb p)) (T.M V) := by
  have := finiteDimensional_fixedField_of_isOpen₆ T hV
  rw [← (relativeFixedFieldEquiv₂ T h).finrank_eq, ← Module.finrank_mul_finrank (RatFunc (Qb p)) (T.M V) (relativeFixedField₂ T h),
    finrank_relativeFixedField₂ T h hV hV', mul_comm]

theorem exists_isOpen_mem_fixedField₃ (z : T.KK) : ∃ V' : Subgroup X.F, IsOpen (V' : Set X.F) ∧ z ∈ T.M V' := by
  obtain ⟨N, hN, hz⟩ := exists_isOpen_subgroup_towerAction_apply_eq T z
  exact ⟨N, hN, hz⟩

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
