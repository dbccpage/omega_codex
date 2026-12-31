import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PullbackOfForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.CanonicalMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.RamifiedRegularForms

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem algEquiv_fixes_mem_adjoin (σ : F ≃ₐ[k] F) (S : Set F) (h : ∀ z ∈ S, σ z = z) {z : F}
    (hz : z ∈ IntermediateField.adjoin k S) : σ z = z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem dx_algEquiv_chain_rule_and_ne_zero (σ : F ≃ₐ[k] F) :
    (∀ f v : F, f * dx k F v ∈ WW (0 : Dv k F) → σ f * dx k F (σ v) ∈ WW (0 : Dv k F)) ∧
    (∀ v : F, dx k F (σ v) = σ (dx k F v) * dx k F (σ (algebraMap (RatFunc k) F RatFunc.X))) ∧
    dx k F (σ (algebraMap (RatFunc k) F RatFunc.X)) ≠ 0 := by
  let A : Algebra F F := (σ : F →+* F).toAlgebra
  have hfin : @Module.Finite F F _ _ A.toModule := RingHom.Finite.of_surjective (σ : F →+* F) σ.surjective
  have htow : @IsScalarTower k F F _ A.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq k F F _ _ _ _ A _ fun c => (σ.commutes c).symm
  exact ⟨fun f v h => (@pull k _ _ _ F _ _ _ _ _ F _ A hfin _ _ _ _ htow f v).mp h,
    fun v => @dx_algebraMap_chain_rule₂ k _ _ _ F _ _ _ _ _ F _ A hfin _ _ _ _ htow v,
    @dx_algebraMap_X_ne_zero k _ _ _ F _ _ _ _ _ F _ A hfin _ _ _ _ htow⟩

theorem algEquiv_involutive_of_fixes_ratios (σ : F ≃ₐ[k] F) (hg : 2 ≤ gen k F) (h1 : σ ≠ 1) (hr : ∀ z ∈ rat k F, σ z = z) (z : F) :
    σ (σ z) = z := by
  have hc : ∀ z ∈ can k F, σ z = z := fun z hz => algEquiv_fixes_mem_adjoin σ _ hr hz
  rcases (canonical_map_birational_or_hyperelliptic hg).1 with h | ⟨h, -⟩
  · exact absurd (AlgEquiv.ext fun z => hc z (h ▸ IntermediateField.mem_top)) h1
  have : FiniteDimensional (can k F) F := Module.finite_of_finrank_pos (by omega)
  let τ : F ≃ₐ[can k F] F := { σ.toRingEquiv with commutes' := fun a => hc a a.2 }
  have hτ : τ ≠ 1 := fun e => h1 (AlgEquiv.ext fun z => DFunLike.congr_fun e z)
  have h2 : orderOf τ ≤ 2 := h ▸ orderOf_le_card.trans (by
    rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le)
  have h3 : orderOf τ ≠ 1 := fun e => hτ (orderOf_eq_one_iff.mp e)
  have h4 := orderOf_pos τ
  have h5 := pow_orderOf_eq_one τ
  rw [show orderOf τ = 2 by omega, pow_two] at h5
  exact DFunLike.congr_fun h5 z

theorem invo : AutomorphismActionOnRegularForms k F := by
  intro σ
  obtain ⟨h1, h2, h3⟩ := dx_algEquiv_chain_rule_and_ne_zero σ
  refine ⟨h1, fun hg hσ hr f v hf => ?_⟩
  set x := algebraMap (RatFunc k) F RatFunc.X with hx
  set J := dx k F (σ x) with hJ
  have hdx : dx k F x = 1 := derivation_X_of_extendsRatFuncDeriv extendsRatFuncDeriv_dx
  have hT : ∀ a ∈ WW (0 : Dv k F), σ a * J ∈ WW (0 : Dv k F) := fun a ha => h1 a x (by rwa [hdx, mul_one])
  rw [h2 v, ← mul_assoc, ← map_mul]
  set b := f * dx k F v with hb
  by_cases hb0 : b = 0
  · simp [hb0]
  set c := σ b * J / b with hc
  have hσb : σ b ≠ 0 := (map_ne_zero _).mpr hb0
  have hca : ∀ a ∈ WW (0 : Dv k F), σ a * J = c * a := fun a ha => by
    have h := hr (a / b) ⟨a, ha, b, hf, rfl⟩
    rw [map_div₀, div_eq_div_iff hσb hb0] at h
    rw [hc, div_mul_eq_mul_div, eq_div_iff hb0]
    linear_combination J * h
  have hσc : σ c = c := hr c ⟨_, hT b hf, b, hf, rfl⟩
  have hJJ : σ J * J = 1 := by rw [← h2, algEquiv_involutive_of_fixes_ratios σ hg hσ hr, hdx]
  have hcc : c * c = 1 := by
    have h4 := hca _ (hT b hf)
    rw [map_mul, algEquiv_involutive_of_fixes_ratios σ hg hσ hr, mul_assoc, hJJ, hca b hf] at h4
    apply mul_right_cancel₀ hb0
    linear_combination -h4
  rcases mul_self_eq_one_iff.mp hcc with h | h
  · exfalso
    refine hσ (AlgEquiv.ext fun z => algEquiv_fixes_mem_adjoin σ _ ?_ ((canonicalRatiosGenerate_holds hg).symm ▸ IntermediateField.mem_top (x := z)))
    rintro z (hz | ⟨a, ha, w, hw, rfl⟩)
    · exact hr z hz
    · have h5 := h2 w
      have h6 := hca a ha
      rw [hr w hw] at h5
      rw [h, one_mul] at h6
      rw [map_div₀, ← mul_div_mul_right _ _ h3, h6, ← h5]
  · rw [hca b hf, h, neg_one_mul]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
