import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.FinitelyGenerated
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
variable {H ι : Type} [Group H] (Kc : Subgroup H) (Kl Rk : ι → Subgroup H) (S : Finset ι)
  (F : ι → Finset H) (c : ι → H → H → ℂ)
def IsInvariantAwayFromPlaces (t : H → ℂ) : Prop := ∀ a ∈ Kc, ∀ d ∈ Kc, (∀ u ∈ S, d ∈ Rk u) → t (a * d) = t a
def SatisfiesLocalRelations (t : H → ℂ) : Prop := ∀ a ∈ Kc, ∀ u ∈ S, ∀ k ∈ Kl u, t (a * k) = ∑ p ∈ F u, c u k p * t (a * p)
variable {Kc Kl Rk S F c}
theorem fin_vals (hdec : ∀ u ∈ S, ∀ κ ∈ Kc, ∃ k0 ∈ Kl u, κ * k0⁻¹ ∈ Rk u)
    (hcross : ∀ u u', u ≠ u' → Kl u' ≤ Rk u) (hcomm : ∀ u ∈ S, ∀ k ∈ Kl u, ∀ d ∈ Rk u, d * k = k * d)
    (hKl : ∀ u ∈ S, Kl u ≤ Kc) (hF : ∀ u ∈ S, ∀ p ∈ F u, p ∈ Kl u) :
    ∀ S' ⊆ S, ∃ (ι' : Type) (_ : Fintype ι') (π : ι' → H), (∀ i, π i ∈ Kc) ∧ ∀ κ ∈ Kc, (∀ u ∈ S, u ∉ S' → κ ∈ Rk u) →
      ∃ b : ι' → ℂ, ∀ t, IsInvariantAwayFromPlaces Kc Rk S t → SatisfiesLocalRelations Kc Kl S F c t → ∀ a ∈ Kc, t (a * κ) = ∑ i, b i * t (a * π i) := by
  intro S'
  induction S' using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => Kc.one_mem, fun κ hκ hR => ⟨fun _ => 1, fun t hA hB a ha => ?_⟩⟩
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, mul_one]
    exact hA a ha κ hκ fun u hu => hR u hu (Finset.notMem_empty u)
  | insert u S' hu ih =>
    intro hsub
    have huS : u ∈ S := hsub (Finset.mem_insert_self u S')
    obtain ⟨ι', _, π, hπ, hrec⟩ := ih ((Finset.subset_insert u S').trans hsub)
    refine ⟨F u × ι', inferInstance, fun x => x.1.1 * π x.2, fun x => Kc.mul_mem (hKl u huS (hF u huS _ x.1.2)) (hπ x.2),
      fun κ hκ hR => ?_⟩
    obtain ⟨k0, hk0, hd⟩ := hdec u huS κ hκ
    have hdK : κ * k0⁻¹ ∈ Kc := Kc.mul_mem hκ (Kc.inv_mem (hKl u huS hk0))
    obtain ⟨b, hb⟩ := hrec (κ * k0⁻¹) hdK fun u' hu' hn => by
      by_cases e : u' = u
      · exact e ▸ hd
      · exact (Rk u').mul_mem (hR u' hu' (by simp [e, hn])) ((Rk u').inv_mem (hcross u' u e hk0))
    refine ⟨fun x => c u k0 x.1.1 * b x.2, fun t hA hB a ha => ?_⟩
    have e1 : a * κ = a * (κ * k0⁻¹) * k0 := by group
    rw [e1, hB _ (Kc.mul_mem ha hdK) u huS k0 hk0, Fintype.sum_prod_type, ← Finset.sum_coe_sort (F u)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e2 : a * (κ * k0⁻¹) * p.1 = a * p.1 * (κ * k0⁻¹) := by
      rw [mul_assoc a (κ * k0⁻¹) p.1, hcomm u huS p.1 (hF u huS _ p.2) _ hd, ← mul_assoc]
    rw [e2, hb t hA hB _ (Kc.mul_mem ha (hKl u huS (hF u huS _ p.2))), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, mul_assoc]
def extendByZero₇ (Kc : Subgroup H) (t : Kc → ℂ) (h : H) : ℂ := if hh : h ∈ Kc then t ⟨h, hh⟩ else 0
theorem extendByZero_add₂ (t t' : Kc → ℂ) : extendByZero₇ Kc (t + t') = extendByZero₇ Kc t + extendByZero₇ Kc t' := by
  funext h; unfold extendByZero₇; by_cases hh : h ∈ Kc <;> simp [hh]
theorem extendByZero_smul (r : ℂ) (t : Kc → ℂ) : extendByZero₇ Kc (r • t) = r • extendByZero₇ Kc t := by
  funext h; unfold extendByZero₇; by_cases hh : h ∈ Kc <;> simp [hh]
def TSp (Kc : Subgroup H) (Kl Rk : ι → Subgroup H) (S : Finset ι) (F : ι → Finset H) (c : ι → H → H → ℂ) :
    Submodule ℂ (Kc → ℂ) where
  carrier := {t | IsInvariantAwayFromPlaces Kc Rk S (extendByZero₇ Kc t) ∧ SatisfiesLocalRelations Kc Kl S F c (extendByZero₇ Kc t)}
  add_mem' {t t'} ht ht' := by
    refine ⟨fun a ha d hd hR => ?_, fun a ha u hu k hk => ?_⟩
    · simp only [extendByZero_add₂, Pi.add_apply, ht.1 a ha d hd hR, ht'.1 a ha d hd hR]
    · simp only [extendByZero_add₂, Pi.add_apply, ht.2 a ha u hu k hk, ht'.2 a ha u hu k hk, mul_add,
        Finset.sum_add_distrib]
  zero_mem' := by
    have : extendByZero₇ Kc (0 : Kc → ℂ) = 0 := by funext h; unfold extendByZero₇; split_ifs <;> rfl
    refine ⟨fun a ha d hd hR => ?_, fun a ha u hu k hk => ?_⟩ <;> simp [this]
  smul_mem' r t ht := by
    refine ⟨fun a ha d hd hR => ?_, fun a ha u hu k hk => ?_⟩
    · simp only [extendByZero_smul, Pi.smul_apply, ht.1 a ha d hd hR]
    · simp only [extendByZero_smul, Pi.smul_apply, ht.2 a ha u hu k hk, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
theorem finiteDimensional_localRelationSpace (hdec : ∀ u ∈ S, ∀ κ ∈ Kc, ∃ k0 ∈ Kl u, κ * k0⁻¹ ∈ Rk u)
    (hcross : ∀ u u', u ≠ u' → Kl u' ≤ Rk u) (hcomm : ∀ u ∈ S, ∀ k ∈ Kl u, ∀ d ∈ Rk u, d * k = k * d)
    (hKl : ∀ u ∈ S, Kl u ≤ Kc) (hF : ∀ u ∈ S, ∀ p ∈ F u, p ∈ Kl u) :
    FiniteDimensional ℂ (TSp Kc Kl Rk S F c) := by
  obtain ⟨ι', _, π, hπ, hrec⟩ := fin_vals hdec hcross hcomm hKl hF S subset_rfl
  let L : TSp Kc Kl Rk S F c →ₗ[ℂ] (ι' → ℂ) :=
    { toFun := fun t i => extendByZero₇ Kc t.1 (π i)
      map_add' := fun t t' => funext fun i => by simp [extendByZero_add₂]
      map_smul' := fun r t => funext fun i => by simp [extendByZero_smul] }
  refine Module.Finite.of_injective L fun t t' e => ?_
  have key : ∀ t : TSp Kc Kl Rk S F c, ∀ κ : Kc, t.1 κ = ∑ i, (Classical.choose (hrec κ.1 κ.2
      fun u hu hn => absurd hu hn)) i * L t i := fun t κ => by
    have := Classical.choose_spec (hrec κ.1 κ.2 fun u hu hn => absurd hu hn) (extendByZero₇ Kc t.1) t.2.1 t.2.2 1 Kc.one_mem
    simp only [one_mul] at this
    have e2 : L t = fun i => extendByZero₇ Kc t.1 (π i) := rfl
    rw [e2, ← this]; simp [extendByZero₇]
  exact Subtype.ext (funext fun κ => by rw [key t κ, key t' κ, e])
end InducedModule.TypeSpaceFiniteDim
