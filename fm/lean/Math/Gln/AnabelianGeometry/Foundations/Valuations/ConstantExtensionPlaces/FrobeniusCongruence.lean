import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldFinite.Main
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_valuation_frobenius_sub_lt_one₂ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : IsFunField ka K) (V : HPlace ka K) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ a : K, a ∈ V.1 → V.1.valuation (a ^ (Nat.card ka ^ D) - a) < 1 := by
  classical
  letI := Fintype.ofFinite ka
  have hQ := placeResidueFieldFinite_holds ka K hK V
  haveI : Finite (V.ring ⧸ (V.max).comap V.ring.subtype) := Module.finite_of_finite ka
  have hmk : Function.Surjective
      (Submodule.Quotient.mk : V.ring → V.ring ⧸ (V.max).comap V.ring.subtype) :=
    Submodule.Quotient.mk_surjective _
  let f : V.ring ⧸ (V.max).comap V.ring.subtype → IsLocalRing.ResidueField V.1 := fun y =>
    IsLocalRing.residue V.1 ⟨(Function.surjInv hmk y).1, (Function.surjInv hmk y).2⟩
  have hf : Function.Surjective f := by
    intro r
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    refine ⟨Submodule.Quotient.mk ⟨a.1, a.2⟩, ?_⟩
    have h1 := Function.surjInv_eq hmk
      (Submodule.Quotient.mk ⟨a.1, a.2⟩ : V.ring ⧸ (V.max).comap V.ring.subtype)
    rw [Submodule.Quotient.eq, Submodule.mem_comap] at h1
    change V.1.valuation (_ - a.1) < 1 at h1
    simp only [f]
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    simpa using h1
  haveI : Finite (IsLocalRing.ResidueField V.1) := Finite.of_surjective f hf
  letI := Fintype.ofFinite (IsLocalRing.ResidueField V.1)
  let ι : ka →+* V.1 := (algebraMap ka K).codRestrict V.1 (fun c => V.2.1 c)
  letI : Algebra ka (IsLocalRing.ResidueField V.1) := ((IsLocalRing.residue V.1).comp ι).toAlgebra
  have hcard : Fintype.card (IsLocalRing.ResidueField V.1) =
      Fintype.card ka ^ Module.finrank ka (IsLocalRing.ResidueField V.1) :=
    Module.card_eq_pow_finrank
  refine ⟨Module.finrank ka (IsLocalRing.ResidueField V.1), ?_, ?_⟩
  · by_contra h0
    have h0' : Module.finrank ka (IsLocalRing.ResidueField V.1) = 0 := by omega
    rw [h0', pow_zero] at hcard
    have := Fintype.one_lt_card (α := IsLocalRing.ResidueField V.1)
    omega
  · intro a ha
    have h2 : IsLocalRing.residue V.1 (⟨a, ha⟩ ^ (Nat.card ka ^
        Module.finrank ka (IsLocalRing.ResidueField V.1))) = IsLocalRing.residue V.1 ⟨a, ha⟩ := by
      rw [map_pow, Nat.card_eq_fintype_card, ← hcard, FiniteField.pow_card]
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff] at h2
    simpa using h2

theorem exists_unit_mul_unif_pow {ka K : Type} [Field ka] [Field K] [Algebra ka K] (hK : IsFunField ka K)
    (V : HPlace ka K) {t : K} (ht : IsUnif V t) (c : K) (hc : c ∈ V.1) (hc0 : c ≠ 0) :
    ∃ (m : ℕ) (u : K), u ∈ V.1 ∧ u⁻¹ ∈ V.1 ∧ c = u * t ^ m := by
  haveI := PadicSections.H.place_isDiscreteValuationRing₂ hK V
  have hx0 : (⟨c, hc⟩ : V.1) ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 (PadicSections.H.LNormB_irr V ht)
  have h1 : ((((u⁻¹ : V.1ˣ) : V.1)) : K) * (((u : V.1)) : K) = 1 := by
    exact congrArg Subtype.val u.inv_mul
  refine ⟨m, ((u : V.1) : K), (u : V.1).2, ?_, ?_⟩
  · rw [← eq_inv_of_mul_eq_one_left h1]; exact ((u⁻¹ : V.1ˣ) : V.1).2
  · have := congrArg Subtype.val hu
    simpa using this

theorem exists_unif_pow_mul_mem {ka K : Type} [Field ka] [Field K] [Algebra ka K] (hK : IsFunField ka K)
    (V : HPlace ka K) {t : K} (ht : IsUnif V t) (c : K) : ∃ M : ℕ, t ^ M * c ∈ V.1 := by
  by_cases hc : c ∈ V.1
  · exact ⟨0, by simpa using hc⟩
  have hc0 : c ≠ 0 := by rintro rfl; exact hc V.1.zero_mem
  have hci : c⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem c).resolve_left hc
  obtain ⟨m, u, -, hui, he⟩ := exists_unit_mul_unif_pow hK V ht c⁻¹ hci (inv_ne_zero hc0)
  refine ⟨m, ?_⟩
  have h1 : (t ^ m * c) * u = 1 := by
    rw [show t ^ m * c * u = (u * t ^ m) * c by ring, ← he, inv_mul_cancel₀ hc0]
  rw [eq_inv_of_mul_eq_one_left h1]
  exact hui

theorem unif_mem_valuationSubring {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (V : HPlace ka K) {t : K} (ht : IsUnif V t) : t ∈ V.1 :=
  (V.1.valuation_le_one_iff t).1 ht.1.le

theorem exists_unif_pow_mul_mem_forall_le {ka K : Type} [Field ka] [Field K] [Algebra ka K] (hK : IsFunField ka K)
    (V : HPlace ka K) {t : K} (ht : IsUnif V t) (f : ℕ → K) :
    ∀ N : ℕ, ∃ M : ℕ, ∀ i ≤ N, t ^ M * f i ∈ V.1 := by
  intro N
  induction N with
  | zero =>
    obtain ⟨M, hM⟩ := exists_unif_pow_mul_mem hK V ht (f 0)
    exact ⟨M, fun i hi => by rw [Nat.le_zero.1 hi]; exact hM⟩
  | succ N ih =>
    obtain ⟨M1, h1⟩ := ih
    obtain ⟨M2, h2⟩ := exists_unif_pow_mul_mem hK V ht (f (N + 1))
    refine ⟨M1 + M2, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hi | hi
    · rw [pow_add, mul_comm (t ^ M1), mul_assoc]
      exact V.1.mul_mem _ _ (V.1.pow_mem (unif_mem_valuationSubring V ht) _) (h1 i (by omega))
    · rw [hi, pow_add, mul_assoc]
      exact V.1.mul_mem _ _ (V.1.pow_mem (unif_mem_valuationSubring V ht) _) h2

theorem exists_eq_unif_mul_of_valuation_lt_one {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (V : HPlace ka K) {t : K} (ht : IsUnif V t) (y : K) (hy : V.1.valuation y < 1) :
    ∃ b : K, b ∈ V.1 ∧ y = t * b := by
  have hv0 := Voc_unif_ne_zero V ht
  have ht0 : t ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  refine ⟨y / t, ?_, by field_simp⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
  exact (div_le_one₀ (zero_lt_iff.2 hv0)).2 (ht.2 y hy)

end G
end PadicSections

end
