import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.CompatibleBases

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open TruncatedWittModel IdempotentCornerMaps

section
variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem lattice_foldl_mul_eq_foldl_one_mul (Md : Model W p Sg) (κ : ℕ) :
    ∀ (v : List Sg) (B : Module.End (PowerQuotientRing W p κ) (Md.A κ)),
      v.foldl (fun B d => Md.T d κ * B) B = v.foldl (fun B d => Md.T d κ * B) 1 * B := by
  intro v
  induction v with
  | nil => intro B; simp
  | cons d v ih =>
    intro B
    simp only [List.foldl_cons]
    rw [ih (Md.T d κ * B), ih (Md.T d κ * 1), mul_one, mul_assoc]

theorem lattice_wordOperator_append (Md : Model W p Sg) (κ : ℕ) (u v : List Sg) :
    Md.ModelWordOperator κ (u ++ v) = Md.ModelWordOperator κ v * Md.ModelWordOperator κ u := by
  unfold Model.ModelWordOperator
  rw [List.foldl_append, lattice_foldl_mul_eq_foldl_one_mul]

theorem wordOperator_mem_lattice₂ (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (κ : ℕ) (u : List Sg) :
    ∀ x ∈ Md.L κ, Md.ModelWordOperator κ u x ∈ Md.L κ := by
  induction u using List.reverseRecOn with
  | nil => intro x hx; simpa [Model.ModelWordOperator] using hx
  | append_singleton u d ih =>
    intro x hx
    rw [lattice_wordOperator_append, Module.End.mul_apply]
    have : Md.ModelWordOperator κ [d] = Md.T d κ := by simp [Model.ModelWordOperator]
    rw [this]
    exact hAx.2.1 d κ _ (ih x hx)

def LatticeWordOperator (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (κ : ℕ) (u : List Sg) :
    Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ :=
  (Md.ModelWordOperator κ u).restrict (wordOperator_mem_lattice₂ Md hAx κ u)

theorem latticeWordOperator_coe (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (κ : ℕ) (u : List Sg) (x : Md.L κ) :
    ((LatticeWordOperator Md hAx κ u x : Md.L κ) : Md.A κ) = Md.ModelWordOperator κ u x := rfl

theorem latticeWordOperator_append (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (κ : ℕ) (u v : List Sg) :
    LatticeWordOperator Md hAx κ (u ++ v) = LatticeWordOperator Md hAx κ v * LatticeWordOperator Md hAx κ u := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  show Md.ModelWordOperator κ (u ++ v) x = Md.ModelWordOperator κ v (Md.ModelWordOperator κ u x)
  rw [lattice_wordOperator_append, Module.End.mul_apply]

theorem finite_quotient_level_zero : Finite (PowerQuotientRing W p 0) := by
  have : Subsingleton (PowerQuotientRing W p 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
  exact Finite.of_subsingleton

theorem finite_model_lattice (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (κ : ℕ) [Finite (PowerQuotientRing W p κ)] :
    Finite (Md.L κ) := by
  have := (hAx.1 κ).2.1
  exact Module.finite_of_finite (PowerQuotientRing W p κ)

theorem finite_model_lattice_end (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (κ : ℕ) [Finite (PowerQuotientRing W p κ)] :
    Finite (Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ) := by
  have := finite_model_lattice Md hAx κ
  exact Finite.of_injective (fun f : Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ => (f : Md.L κ → Md.L κ))
    DFunLike.coe_injective

theorem range_le_range_of_mul_eq_right {κ : ℕ} (Md : Model W p Sg) (e f : Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ)
    (hef : e * f = f) : LinearMap.range f ≤ LinearMap.range e := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, by rw [← Module.End.mul_apply, hef]⟩

theorem card_range_eq_card_pow_of_basis {κ : ℕ} (Md : Model W p Sg) (e : Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ)
    (rh : ℕ) (b : Module.Basis (Fin rh) (PowerQuotientRing W p κ) (LinearMap.range e)) :
    Nat.card (LinearMap.range e) = Nat.card (PowerQuotientRing W p κ) ^ rh := by
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin rh),
    Fintype.card_fin]

theorem idempotent_eq_of_finrank_range_eq (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel)
    (hfl : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W p κ) ∧ IsLocalRing (PowerQuotientRing W p κ)) (Sl : Set Sg)
    (e f : ∀ κ, Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ) (he : IsWordEndomorphismFamily Md Sl e) (hf : IsWordEndomorphismFamily Md Sl f)
    (hee : ∀ κ, e κ * e κ = e κ) (hff : ∀ κ, f κ * f κ = f κ) (hef : ∀ κ, e κ * f κ = f κ)
    (hfe : ∀ κ, f κ * e κ = f κ)
    (hrk : Module.finrank (PowerQuotientRing W p 1) (LinearMap.range (f 1)) =
      Module.finrank (PowerQuotientRing W p 1) (LinearMap.range (e 1))) : ∀ κ, f κ = e κ := by
  obtain ⟨rhe, be, -⟩ := CompatibleBases.s1_holds W p Sg Md hAx hfl Sl e he hee
  obtain ⟨rhf, bf, -⟩ := CompatibleBases.s1_holds W p Sg Md hAx hfl Sl f hf hff
  have : IsLocalRing (PowerQuotientRing W p 1) := (hfl 1 le_rfl).2
  have h1 : rhf = rhe := by
    have a1 := Module.finrank_eq_card_basis (be 1)
    have a2 := Module.finrank_eq_card_basis (bf 1)
    simp only [Fintype.card_fin] at a1 a2
    omega
  intro κ
  have : Finite (PowerQuotientRing W p κ) := by
    rcases Nat.eq_zero_or_pos κ with h | h
    · subst h; exact finite_quotient_level_zero
    · exact (hfl κ h).1
  have hle := range_le_range_of_mul_eq_right Md (e κ) (f κ) (hef κ)
  have hcard : Nat.card (LinearMap.range (f κ)) = Nat.card (LinearMap.range (e κ)) := by
    rw [card_range_eq_card_pow_of_basis Md _ _ (bf κ), card_range_eq_card_pow_of_basis Md _ _ (be κ), h1]
  have : Finite (Md.L κ) := finite_model_lattice Md hAx κ
  have heq : LinearMap.range (f κ) = LinearMap.range (e κ) := by
    apply SetLike.coe_injective
    apply Set.eq_of_subset_of_ncard_le hle _ (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact hcard.symm.le
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ : e κ x ∈ LinearMap.range (f κ) := heq ▸ LinearMap.mem_range_self (e κ) x
  calc f κ x = (f κ * e κ) x := by rw [hfe]
    _ = f κ (f κ y) := by rw [Module.End.mul_apply, hy]
    _ = (f κ * f κ) y := rfl
    _ = e κ x := by rw [hff, hy]

theorem finrank_range_level_one_le_of_mul_eq (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel)
    (hfl : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W p κ) ∧ IsLocalRing (PowerQuotientRing W p κ)) (Sl : Set Sg)
    (e f : ∀ κ, Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ) (he : IsWordEndomorphismFamily Md Sl e) (hf : IsWordEndomorphismFamily Md Sl f)
    (hee : ∀ κ, e κ * e κ = e κ) (hff : ∀ κ, f κ * f κ = f κ) (hef : ∀ κ, e κ * f κ = f κ) :
    Module.finrank (PowerQuotientRing W p 1) (LinearMap.range (f 1)) ≤
      Module.finrank (PowerQuotientRing W p 1) (LinearMap.range (e 1)) := by
  obtain ⟨rhe, be, -⟩ := CompatibleBases.s1_holds W p Sg Md hAx hfl Sl e he hee
  obtain ⟨rhf, bf, -⟩ := CompatibleBases.s1_holds W p Sg Md hAx hfl Sl f hf hff
  have : IsLocalRing (PowerQuotientRing W p 1) := (hfl 1 le_rfl).2
  have : Finite (PowerQuotientRing W p 1) := (hfl 1 le_rfl).1
  have : Finite (Md.L 1) := finite_model_lattice Md hAx 1
  rw [Module.finrank_eq_card_basis (be 1), Module.finrank_eq_card_basis (bf 1), Fintype.card_fin,
    Fintype.card_fin]
  have hle := range_le_range_of_mul_eq_right Md (e 1) (f 1) (hef 1)
  have hc : Nat.card (LinearMap.range (f 1)) ≤ Nat.card (LinearMap.range (e 1)) := by
    exact Nat.card_mono (Set.toFinite _) hle
  rw [card_range_eq_card_pow_of_basis Md _ _ (bf 1), card_range_eq_card_pow_of_basis Md _ _ (be 1)] at hc
  exact (Nat.pow_le_pow_iff_right (Finite.one_lt_card_iff_nontrivial.2 inferInstance)).1 hc

end

end Hzk
end G
end PadicSections
