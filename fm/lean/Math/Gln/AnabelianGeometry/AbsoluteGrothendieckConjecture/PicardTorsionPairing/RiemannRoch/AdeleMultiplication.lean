import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.RiemannRoch.WeilFormDimension

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem finite_places_not_mem₂ (f : F) : {V : Place k F | f ∉ V.1}.Finite :=
  (ord_finite f).subset fun V hV => by
    simp only [Set.mem_setOf_eq, mem_iff_ord] at hV
    simp only [Function.mem_support]
    omega

def rc_mul (f : F) : functionFieldAdeles k F →ₗ[k] functionFieldAdeles k F where
  toFun α := ⟨fun V => f * α.1 V, by
    have h2 : {V : Place k F | α.1 V ∉ V.1}.Finite := α.2
    exact ((finite_places_not_mem₂ f).union h2).subset fun V hV => by
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
      exact hV (mul_mem h.1 h.2)⟩
  map_add' α β := Subtype.ext (funext fun V => mul_add f (α.1 V) (β.1 V))
  map_smul' c α := Subtype.ext (funext fun V => mul_smul_comm c f (α.1 V))

theorem rc_mul_apply (f : F) (α : functionFieldAdeles k F) (V : Place k F) : (rc_mul f α).1 V = f * α.1 V := rfl

theorem rc_mul_add (a b : F) (α : functionFieldAdeles k F) : rc_mul (a + b) α = rc_mul a α + rc_mul b α :=
  Subtype.ext (funext fun V => add_mul a b (α.1 V))

theorem rc_mul_smul (c : k) (a : F) (α : functionFieldAdeles k F) : rc_mul (c • a) α = c • rc_mul a α :=
  Subtype.ext (funext fun V => smul_mul_assoc c a (α.1 V))

theorem rc_mul_zero (α : functionFieldAdeles k F) : rc_mul (0 : F) α = 0 :=
  Subtype.ext (funext fun V => zero_mul (α.1 V))

theorem rc_mul_one (α : functionFieldAdeles k F) : rc_mul (1 : F) α = α :=
  Subtype.ext (funext fun V => one_mul (α.1 V))

theorem rc_mul_mul (a b : F) (α : functionFieldAdeles k F) : rc_mul a (rc_mul b α) = rc_mul (a * b) α :=
  Subtype.ext (funext fun V => (mul_assoc a b (α.1 V)).symm)

theorem rc_comp_mem {ω : functionFieldAdeles k F →ₗ[k] k} {D E : Dv k F} (hω : ω ∈ weilForms₂ D) {a : F} (ha : a ∈ RiemannRochSubmodule₅ (D + E)) :
    ω.comp (rc_mul a) ∈ weilForms₂ (-E) := by
  rw [mem_riemannRochSpace] at ha
  refine ⟨fun α hα => hω.1 (rc_mul a α) fun V => ?_,
    fun α g h => hω.2 (rc_mul a α) (a * g) fun V => by rw [rc_mul_apply, h]⟩
  rw [rc_mul_apply]
  by_cases h1 : a = 0
  · left; rw [h1, zero_mul]
  by_cases h2 : α.1 V = 0
  · left; rw [h2, mul_zero]
  right
  rw [ord_mul V h1 h2]
  have h3 := ha.resolve_left h1 V
  have h4 := (hα V).resolve_left h2
  simp only [Finsupp.add_apply, Finsupp.neg_apply] at h3 h4
  omega

theorem rc_dep {γ : ℤ} (hγ : IsRiemannGenus k F γ) {D1 D2 : Dv k F} {ω1 ω2 : functionFieldAdeles k F →ₗ[k] k}
    (h1 : ω1 ∈ weilForms₂ D1) (h2 : ω2 ∈ weilForms₂ D2) :
    ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ α : functionFieldAdeles k F, ω1 (rc_mul a α) + ω2 (rc_mul b α) = 0 := by
  by_contra H
  obtain ⟨P⟩ := exists_place (k := k) (F := F)
  obtain ⟨n, hn1, hn3⟩ : ∃ n : ℤ, 1 ≤ n ∧ 3 * γ - deg D1 - deg D2 < n :=
    ⟨(3 * γ - deg D1 - deg D2).toNat + 1, by omega,
      by have := Int.self_le_toNat (3 * γ - deg D1 - deg D2); omega⟩
  obtain ⟨B, hdB⟩ : ∃ B : Dv k F, deg B = n := ⟨Finsupp.single P n, deg_single P n⟩
  let Φ : (RiemannRochSubmodule₅ (D1 + B) × RiemannRochSubmodule₅ (D2 + B)) →ₗ[k] (functionFieldAdeles k F →ₗ[k] k) :=
    { toFun := fun p => ω1.comp (rc_mul p.1.1) + ω2.comp (rc_mul p.2.1)
      map_add' := fun p q => LinearMap.ext fun α => by
        show ω1 (rc_mul (p.1.1 + q.1.1) α) + ω2 (rc_mul (p.2.1 + q.2.1) α) =
          (ω1 (rc_mul p.1.1 α) + ω2 (rc_mul p.2.1 α)) + (ω1 (rc_mul q.1.1 α) + ω2 (rc_mul q.2.1 α))
        rw [rc_mul_add, rc_mul_add, map_add, map_add]
        abel
      map_smul' := fun c p => LinearMap.ext fun α => by
        show ω1 (rc_mul (c • p.1.1) α) + ω2 (rc_mul (c • p.2.1) α) =
          c * (ω1 (rc_mul p.1.1 α) + ω2 (rc_mul p.2.1 α))
        rw [rc_mul_smul, rc_mul_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add] }
  have hmem : ∀ p, Φ p ∈ weilForms₂ (-B) := fun p => add_mem (rc_comp_mem h1 p.1.2) (rc_comp_mem h2 p.2.2)
  have hinj : Function.Injective (Φ.codRestrict (weilForms₂ (-B)) hmem) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    by_contra hp0
    apply H
    refine ⟨p.1.1, p.2.1, ?_, fun α => ?_⟩
    · by_contra hc
      simp only [not_or, not_not] at hc
      exact hp0 (Prod.ext (Subtype.ext hc.1) (Subtype.ext hc.2))
    · have e := congrArg (fun ω : weilForms₂ (-B) => (ω.1 : functionFieldAdeles k F →ₗ[k] k) α) hp
      exact e
  obtain ⟨hfd, hdim⟩ := rc_dim hγ (-B)
  haveI := hfd
  haveI := finiteDimensional_riemannRochSpace₂ (D1 + B)
  haveI := finiteDimensional_riemannRochSpace₂ (D2 + B)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod] at hle
  have l1 := hγ.1 (D1 + B)
  have l2 := hγ.1 (D2 + B)
  rw [riemannRochDim_eq_finrank] at l1 l2
  have l3 : dm k (LL (-B)) = 0 := dim_riemannRochSpace_eq_zero_of_deg_neg (by rw [deg_neg, hdB]; omega)
  rw [l3, deg_neg, hdB] at hdim
  rw [deg_add, hdB] at l1 l2
  omega

end
end AbsoluteGrothendieck.PicTorsionPairing
