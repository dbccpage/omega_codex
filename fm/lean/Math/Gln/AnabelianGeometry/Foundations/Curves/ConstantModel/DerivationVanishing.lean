import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LocalQuotient
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.FixedFunctions
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.Main

noncomputable section

open Classical

namespace PadicSections.G.DerivationKillsSums

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {R : Type} [Field R] (S : Subfield R) (δ : R → R)

theorem der_zero (h : DerOn S δ) : δ 0 = 0 := by
  have := (h 0 S.zero_mem 0 S.zero_mem).2.1
  simp only [add_zero] at this
  exact (add_eq_left.mp this.symm)

theorem der_one (h : DerOn S δ) : δ 1 = 0 := by
  have := (h 1 S.one_mem 1 S.one_mem).2.2
  simp only [mul_one, one_mul] at this
  have h2 : δ 1 + δ 1 = δ 1 := this.symm
  exact add_eq_left.mp h2

theorem der_pow (h : DerOn S δ) (a : R) (ha : a ∈ S) :
    ∀ n : ℕ, δ (a ^ n) = (n : R) * a ^ (n - 1) * δ a ∧ a ^ n ∈ S := by
  intro n
  induction n with
  | zero => simp [der_one S δ h, S.one_mem]
  | succ n ih =>
    refine ⟨?_, by rw [pow_succ]; exact S.mul_mem ih.2 ha⟩
    rw [pow_succ, (h _ ih.2 a ha).2.2, ih.1]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

theorem der_sum (h : DerOn S δ) {n : ℕ} (x : Fin n → R) (hx : ∀ i, x i ∈ S) :
    δ (∑ i, x i) = ∑ i, δ (x i) := by
  have key : ∀ s : Finset (Fin n), δ (∑ i ∈ s, x i) = ∑ i ∈ s, δ (x i) ∧ (∑ i ∈ s, x i) ∈ S := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [der_zero S δ h, S.zero_mem]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, (h _ (hx j) _ ih.2).2.1, ih.1]
      exact ⟨rfl, S.add_mem (hx j) ih.2⟩
  exact (key Finset.univ).1

theorem kill {K₁ Ω : Type} [Field K₁] [Field Ω] [Algebra K₁ Ω] (p : ℕ) (hp : p.Prime)
    (hU : IsUniversalDomain p K₁ K₁ Ω) (C₁ : Cv K₁ Ω) (hC : C₁.IsCurveModel) (Δ : CoordinateDerivation₂ C₁) (S : Subfield C₁.F)
    (hS : C₁.F₀ ≤ S) (δ : C₁.F → C₁.F) (hδ : DerOn S δ) (ht : δ Δ.t₀ = 0) :
    ∀ f ∈ C₁.F₀, δ f = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K₁ p := hU.1
  have hCF : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap K₁ C₁.F).injective p
  have hD2 := derivationStatementTwo_holds p K₁ K₁ Ω hp hU C₁ hC Δ
  intro f hf
  obtain ⟨a, ha, huniq⟩ := hD2.2.1 Δ.t₀ (by rw [Δ.h₁]; exact one_ne_zero) f
  have hF0 : ∀ i, a i ∈ C₁.F₀ := by
    intro i
    have hfx := PadicSections.G.LiftFixedField.fix p K₁ Ω hp hU C₁ hC (a i) (fun σ => by
      set s := (C₁.lift σ).σ
      have hσF := (hC.2.2.2.2.2.2.1 σ).2
      have e : f = ∑ j, (s (a j)) ^ p * Δ.t₀ ^ (j : ℕ) := by
        conv_lhs => rw [← hσF f hf, ha]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, map_pow, hσF _ Δ.h₀]
      have := huniq (fun j => s (a j)) e
      exact congrFun this i)
    unfold Cv.FunctionSubfieldOver at hfx
    refine (Subfield.closure_le.2 ?_ : _ ≤ C₁.F₀) hfx
    rintro z (hz | ⟨c, ⟨c', rfl⟩, rfl⟩)
    · exact hz
    · show algebraMap Ω C₁.F (algebraMap K₁ Ω c') ∈ C₁.F₀
      rw [← IsScalarTower.algebraMap_apply]
      exact hC.2.2.2.1 c'
  have hmem : ∀ i, a i ∈ S := fun i => hS (hF0 i)
  have ht0 : Δ.t₀ ∈ S := hS Δ.h₀
  rw [ha, der_sum S δ hδ _ (fun i => S.mul_mem ((der_pow S δ hδ _ (hmem i) p).2)
    ((der_pow S δ hδ _ ht0 _).2))]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(hδ _ ((der_pow S δ hδ _ (hmem i) p).2) _ ((der_pow S δ hδ _ ht0 _).2)).2.2,
    (der_pow S δ hδ _ (hmem i) p).1, (der_pow S δ hδ _ ht0 _).1, ht, CharP.cast_eq_zero C₁.F p]
  ring

end PadicSections.G.DerivationKillsSums
