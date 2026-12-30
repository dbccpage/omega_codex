import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch.WeilForms

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem adeleMulFunction_add (a b : F) (α : AA k F) : adeleMulFunction (a + b) α = adeleMulFunction a α + adeleMulFunction b α :=
  Subtype.ext (funext fun V => add_mul a b (α.1 V))

theorem adeleMulFunction_smul (c : k) (a : F) (α : AA k F) : adeleMulFunction (c • a) α = c • adeleMulFunction a α :=
  Subtype.ext (funext fun V => smul_mul_assoc c a (α.1 V))

theorem adeleMulFunction_zero (α : AA k F) : adeleMulFunction (0 : F) α = 0 :=
  Subtype.ext (funext fun V => zero_mul (α.1 V))

theorem adeleMulFunction_one (α : AA k F) : adeleMulFunction (1 : F) α = α :=
  Subtype.ext (funext fun V => one_mul (α.1 V))

theorem adeleMulFunction_mul (a b : F) (α : AA k F) : adeleMulFunction a (adeleMulFunction b α) = adeleMulFunction (a * b) α :=
  Subtype.ext (funext fun V => (mul_assoc a b (α.1 V)).symm)

theorem residueForm_neg (f : F) (α : AA k F) : rrW (-f) α = -rrW f α := by
  have := residueForm_smul (-1 : k) f α
  rwa [neg_one_smul, neg_one_mul] at this

theorem residueForm_zero (α : AA k F) : rrW (0 : F) α = 0 := by
  simpa using residueForm_smul (0 : k) (0 : F) α

theorem comp_adeleMulFunction_mem_OmD_neg {ω : AA k F →ₗ[k] k} {D E : Dv k F} (hω : ω ∈ WeilFormsOfDivisor D) {a : F} (ha : a ∈ RiemannRochSubspace₄ (D + E)) :
    ω.comp (adeleMulFunction a) ∈ WeilFormsOfDivisor (-E) := by
  rw [mem_riemannRochSpace_iff₆] at ha
  refine ⟨fun α hα => hω.1 (adeleMulFunction a α) fun V => ?_,
    fun α g h => hω.2 (adeleMulFunction a α) (a * g) fun V => by rw [adeleMulFunction_apply, h]⟩
  rw [adeleMulFunction_apply]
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

theorem weilForms_dependent_over_functions {γ : ℤ} (hγ : IsRiemannGenus k F γ) {D1 D2 : Dv k F} {ω1 ω2 : AA k F →ₗ[k] k}
    (h1 : ω1 ∈ WeilFormsOfDivisor D1) (h2 : ω2 ∈ WeilFormsOfDivisor D2) :
    ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ α : AA k F, ω1 (adeleMulFunction a α) + ω2 (adeleMulFunction b α) = 0 := by
  by_contra H
  obtain ⟨P⟩ := exists_place (k := k) (F := F)
  obtain ⟨n, hn1, hn3⟩ : ∃ n : ℤ, 1 ≤ n ∧ 3 * γ - deg D1 - deg D2 < n :=
    ⟨(3 * γ - deg D1 - deg D2).toNat + 1, by omega,
      by have := Int.self_le_toNat (3 * γ - deg D1 - deg D2); omega⟩
  obtain ⟨B, hdB⟩ : ∃ B : Dv k F, deg B = n := ⟨Finsupp.single P n, deg_single P n⟩
  let Φ : (RiemannRochSubspace₄ (D1 + B) × RiemannRochSubspace₄ (D2 + B)) →ₗ[k] (AA k F →ₗ[k] k) :=
    { toFun := fun p => ω1.comp (adeleMulFunction p.1.1) + ω2.comp (adeleMulFunction p.2.1)
      map_add' := fun p q => LinearMap.ext fun α => by
        show ω1 (adeleMulFunction (p.1.1 + q.1.1) α) + ω2 (adeleMulFunction (p.2.1 + q.2.1) α) =
          (ω1 (adeleMulFunction p.1.1 α) + ω2 (adeleMulFunction p.2.1 α)) + (ω1 (adeleMulFunction q.1.1 α) + ω2 (adeleMulFunction q.2.1 α))
        rw [adeleMulFunction_add, adeleMulFunction_add, map_add, map_add]
        abel
      map_smul' := fun c p => LinearMap.ext fun α => by
        show ω1 (adeleMulFunction (c • p.1.1) α) + ω2 (adeleMulFunction (c • p.2.1) α) =
          c * (ω1 (adeleMulFunction p.1.1 α) + ω2 (adeleMulFunction p.2.1 α))
        rw [adeleMulFunction_smul, adeleMulFunction_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add] }
  have hmem : ∀ p, Φ p ∈ WeilFormsOfDivisor (-B) := fun p => add_mem (comp_adeleMulFunction_mem_OmD_neg h1 p.1.2) (comp_adeleMulFunction_mem_OmD_neg h2 p.2.2)
  have hinj : Function.Injective (Φ.codRestrict (WeilFormsOfDivisor (-B)) hmem) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    by_contra hp0
    apply H
    refine ⟨p.1.1, p.2.1, ?_, fun α => ?_⟩
    · by_contra hc
      simp only [not_or, not_not] at hc
      exact hp0 (Prod.ext (Subtype.ext hc.1) (Subtype.ext hc.2))
    · have e := congrArg (fun ω : WeilFormsOfDivisor (-B) => (ω.1 : AA k F →ₗ[k] k) α) hp
      exact e
  obtain ⟨hfd, hdim⟩ := finrank_weilForms_eq_dim_sub_deg_add_genus_sub_one hγ (-B)
  haveI := hfd
  haveI := riemannRochSpace_finiteDimensional (D1 + B)
  haveI := riemannRochSpace_finiteDimensional (D2 + B)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod] at hle
  have l1 := hγ.1 (D1 + B)
  have l2 := hγ.1 (D2 + B)
  rw [dim_eq_finrank_riemannRochSpace] at l1 l2
  have l3 : dm k (LL (-B)) = 0 := dim_riemannRoch_eq_zero_of_deg_neg (by rw [deg_neg, hdB]; omega)
  rw [l3, deg_neg, hdB] at hdim
  rw [deg_add, hdB] at l1 l2
  omega

theorem rr_surj {γ : ℤ} (hγ : IsRiemannGenus k F γ) {D : Dv k F} {ω : AA k F →ₗ[k] k} (hω : ω ∈ WeilFormsOfDivisor D) :
    ∃ g : F, rrW g = ω := by
  have h1 : rrW (1 : F) ∈ WeilFormsOfDivisor (dw k (1 : F)) := residueForm_mem_weilFormsOfDivisor _ (Or.inr fun V => by rw [form_divisor_apply_eq_formOrder])
  obtain ⟨a, b, hab, h⟩ := weilForms_dependent_over_functions hγ hω h1
  by_cases ha : a = 0
  · exfalso
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    apply hb
    apply residueFormLinearMap_inj (k := k)
    show rrW b = rrW 0
    refine LinearMap.ext fun α => ?_
    have e := h α
    rw [ha, adeleMulFunction_zero, map_zero, zero_add, residueForm_adeleMulFunction, mul_one] at e
    rw [e, residueForm_zero]
  · refine ⟨-(a⁻¹ * b), LinearMap.ext fun α => ?_⟩
    have e := h (adeleMulFunction a⁻¹ α)
    rw [adeleMulFunction_mul, adeleMulFunction_mul, mul_inv_cancel₀ ha, adeleMulFunction_one, residueForm_adeleMulFunction] at e
    rw [residueForm_neg, show a⁻¹ * b = b * a⁻¹ * 1 by ring]
    linear_combination -e

theorem map_residueFormLinearMap (D : Dv k F) : Submodule.map (residueFormLinearMap (k := k) (F := F)) (FormSubspaceOfDivisor D) = WeilFormsOfDivisor D := by
  obtain ⟨γ, hγ⟩ := riemann (k := k) (F := F)
  ext ω
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact residueForm_mem_weilFormsOfDivisor D ((mem_formSubspaceOfDivisor_iff D f).mp hf)
  · intro hω
    obtain ⟨g, rfl⟩ := rr_surj hγ hω
    exact ⟨g, (mem_formSubspaceOfDivisor_iff D g).mpr (mem_WW_of_residueForm_mem_OmD D hω), rfl⟩

theorem dm_WW_eq_finrank_OmD (D : Dv k F) : dm k (WW D) = Module.finrank k (WeilFormsOfDivisor D) := by
  rw [dm_WW_eq_finrank_WS, ← map_residueFormLinearMap D]
  exact (Submodule.equivMapOfInjective _ residueFormLinearMap_inj (FormSubspaceOfDivisor D)).finrank_eq

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
