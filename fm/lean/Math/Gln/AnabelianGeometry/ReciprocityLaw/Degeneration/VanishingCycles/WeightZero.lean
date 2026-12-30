import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.CharacterSumsPairings
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.WeightZero
open Prym Finset CharacterSums

section
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing A]
  [TopologicalSpace A] [IsTopologicalRing A] {U : Subgroup G} [hU : U.Normal] {S : Set G} {f : G → A}

theorem comp_conj_mem (hf : f ∈ homs A U S) (e : G) (hS : ∀ x ∈ S, e⁻¹ * x * e ∈ S) :
    (fun x => f (e⁻¹ * x * e)) ∈ homs A U S := by
  refine ⟨hf.1.comp (by fun_prop) fun x hx => hU.conj_mem' x hx e, fun x hx y hy => ?_,
    fun x hx => hf.2.2.1 _ fun h => hx ?_, fun x hx => hf.2.2.2 _ (hS x hx)⟩
  · simpa [mul_assoc] using hf.2.1 _ (hU.conj_mem' x hx e) _ (hU.conj_mem' y hy e)
  · simpa [mul_assoc] using hU.conj_mem _ h e

omit [IsTopologicalGroup G] in
theorem apply_conj (hf : f ∈ homs A U S) {e : G} (he : e ∈ U) (x : G) : f (e⁻¹ * x * e) = f x := by
  by_cases hx : x ∈ U
  · simpa using IsAdditiveOn.map_conj ⟨hf.1, hf.2.1⟩ (U.inv_mem he) hx
  · rw [hf.2.2.1 x hx, hf.2.2.1 _ fun h => hx (by simpa [mul_assoc] using hU.conj_mem _ h e)]

def deckAction (O : Subgroup G) (hS : ∀ e ∈ O, ∀ x ∈ S, e⁻¹ * x * e ∈ S) :
    O ⧸ U.subgroupOf O →* Module.End A (homs A U S) :=
  QuotientGroup.lift _
    { toFun e := (LinearMap.funLeft A A fun x => e.1⁻¹ * x * e).restrict
        fun _ hf => comp_conj_mem hf e.1 (hS e e.2)
      map_one' := by ext; simp
      map_mul' a b := by ext; simp [mul_assoc] }
    fun e he => LinearMap.ext fun f => Subtype.ext (funext (apply_conj f.2 he))

theorem deckAction_apply (O : Subgroup G) (hS : ∀ e ∈ O, ∀ x ∈ S, e⁻¹ * x * e ∈ S)
    (g : O ⧸ U.subgroupOf O) (f : homs A U S) (x : G) :
    (deckAction O hS g f).1 x = f.1 ((g.out : G)⁻¹ * x * g.out) := by
  conv_lhs => rw [← QuotientGroup.out_eq' g]
  rfl

end

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {u : Place K} (Γ : DualGraph X u)
  {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [CharZero C] [Algebra ℚ_[p] C] {U O : Subgroup X.E}
  {θ : X.E → C}

theorem eq_zero (hU : IsTame X u U p) [FiniteDimensional ℚ_[p] (homs ℚ_[p] U ∅)] (hO : O ≤ X.Δ)
    (mul : ∀ x ∈ O, ∀ y ∈ O, θ (x * y) = θ x * θ y) (one : ∀ x ∈ U, θ x = 1) (ne : ∃ y ∈ O, θ y ≠ 1)
    (edge : ∀ i x, ∃ n : ℕ, x * Γ.c i ^ n * x⁻¹ ∈ O ∧ θ (x * Γ.c i ^ n * x⁻¹) ≠ 1) {N : ℕ}
    {f : Fin N → X.E → ℚ_[p]} (hf : ∀ i, f i ∈ homs ℚ_[p] U (conjugates X.Δ Γ.D))
    (L : (Fin N → ℚ_[p]) →ₗ[ℚ_[p]] C)
    (hL : ∀ d ∈ O, ∀ x, L (f · (d * x * d⁻¹)) = θ d * L (f · x)) (x : X.E) : L (f · x) = 0 := by
  classical
  have := hU.normal
  have index : U.relIndex X.Δ ≠ 0 := fun h => hU.index (by simp [h])
  have : (U.subgroupOf O).FiniteIndex := ⟨fun h => index (Subgroup.relIndex_eq_zero_of_le_right hO h)⟩
  let _ := Fintype.ofFinite (O ⧸ U.subgroupOf O)
  have : FiniteDimensional ℚ_[p] (homs ℚ_[p] U (conjugates X.Δ Γ.D)) :=
    Submodule.finiteDimensional_of_le (S₂ := homs ℚ_[p] U ∅) fun _ h => ⟨h.1, h.2.1, h.2.2.1, by simp⟩
  let χ : O ⧸ U.subgroupOf O →* C := QuotientGroup.lift _
    ⟨⟨fun y => θ y, one 1 U.one_mem⟩, fun a b => mul a a.2 b b.2⟩ fun y hy => one y hy
  have hχ (g) : χ g = θ g.out := congrArg χ (QuotientGroup.out_eq' g).symm
  have stable : ∀ e ∈ O, ∀ y ∈ conjugates X.Δ Γ.D, e⁻¹ * y * e ∈ conjugates X.Δ Γ.D :=
    fun e he y ⟨v, d, hd, h⟩ => ⟨v, e⁻¹ * d, mul_mem (inv_mem (hO he)) hd, by simpa [mul_assoc] using h⟩
  let τ := deckAction (A := ℚ_[p]) (U := U) O stable
  choose n hn h0 using sum_fixedCosets χ index
  have edges (i) : n (.zpowers (Γ.c i)) = 0 := h0 _ fun y _ =>
    have ⟨k, hk, h⟩ := edge i y
    ⟨⟨_, hk⟩, by simp [mul_assoc], h⟩
  have total : ∑ g, χ g = 0 :=
    have ⟨y, hy, h⟩ := ne
    sum_hom_units_eq_zero χ fun e => h congr($e (⟨y, hy⟩ : O))
  have trace (g) := Γ.trace U p hU (g.out : X.E)⁻¹ (inv_mem (hO g.out.2)) (τ g) fun f x => by
    rw [deckAction_apply, inv_inv]
  have orthogonal := sum_coefficient_eq_zero τ χ (n := ∑ v, n (Γ.D v)) (by
    simp only [trace, map_add, map_sub, map_one, map_sum, map_natCast, mul_add, mul_sub, mul_one,
      sum_add_distrib, sum_sub_distrib, mul_sum, sum_comm (γ := O ⧸ U.subgroupOf O), hn, edges, total]
    simp)
  have term (g : O ⧸ U.subgroupOf O) :
      L (f · x) = ∑ i, χ g * L (Pi.single i ((τ g ⟨_, hf i⟩).1 x)) := by
    rw [← mul_sum, ← map_sum, univ_sum_single]
    simp only [τ, deckAction_apply, hχ, ← hL _ g.out.2]
    simp [mul_assoc]
  have : ∑ _ : O ⧸ U.subgroupOf O, L (f · x) = 0 := by
    rw [sum_congr rfl fun g _ => term g, sum_comm]
    refine sum_eq_zero fun i _ => ?_
    let value : homs ℚ_[p] U (conjugates X.Δ Γ.D) →ₗ[ℚ_[p]] ℚ_[p] :=
      ⟨⟨fun w => w.1 x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact orthogonal (L ∘ₗ LinearMap.single ℚ_[p] (fun _ => ℚ_[p]) i ∘ₗ value) ⟨_, hf i⟩
  simpa using this

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.WeightZero
