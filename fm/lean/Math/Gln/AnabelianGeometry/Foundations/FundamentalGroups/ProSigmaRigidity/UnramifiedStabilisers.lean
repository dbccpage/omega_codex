import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaRigidity.FixedFieldDescent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerIsInertia
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.PlaceBelow

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

theorem exists_valuation_sub_constant_lt_one₂ {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [IsAlgClosed k] (hF : IsFunField k L) [Algebra.IsAlgebraic L A] (O : ValuationSubring A) (hO : O ≠ ⊤)
    (hk : ∀ c : k, algebraMap L A (algebraMap k L c) ∈ O) (a : A) (ha : a ∈ O) :
    ∃ c : k, O.valuation (a - algebraMap L A (algebraMap k L c)) < 1 := by
  set f := algebraMap L A
  let V0 : HPlace k L := ⟨O.comap f, fun c => hk c, comap_ne_top_of_isAlgebraic₂ O hO⟩
  have hdeg : V0.deg = 1 := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V0
  have hres : ∀ x : L, O.valuation (f x) ≤ 1 →
      ∃ c : k, O.valuation (f x - f (algebraMap k L c)) < 1 := by
    intro x hx
    have hx' : x ∈ V0.1 := (O.valuation_le_one_iff _).1 hx
    obtain ⟨c, hc⟩ := exists_valuation_sub_const_lt_one_of_deg_one₂ V0 hdeg hx'
    refine ⟨c, ?_⟩
    have := (valuation_comap_lt_one_iff₁₆ f O _).1 hc
    rwa [map_sub] at this
  exact towersResA_main (k := k) O hk hres a (Algebra.IsAlgebraic.isAlgebraic a) ha

theorem valuation_sub_lt_one_of_stabilises {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [IsAlgClosed k] (hF : IsFunField k L) [Algebra.IsAlgebraic L A] (O : ValuationSubring A) (hO : O ≠ ⊤)
    (hk : ∀ c : k, algebraMap L A (algebraMap k L c) ∈ O) (σ : A ≃ₐ[L] A) (hσ : ∀ a, σ a ∈ O ↔ a ∈ O)
    (a : A) (ha : a ∈ O) : O.valuation (σ a - a) < 1 := by
  obtain ⟨c, hc⟩ := exists_valuation_sub_constant_lt_one₂ hF O hO hk a ha
  have h1 := valuation_map_lt_one_of_stabilizes O σ hσ hc
  have hcc : σ (algebraMap L A (algebraMap k L c)) = algebraMap L A (algebraMap k L c) := σ.commutes _
  rw [map_sub, hcc] at h1
  have h2 : σ a - a = (σ a - algebraMap L A (algebraMap k L c)) - (a - algebraMap L A (algebraMap k L c)) := by
    ring
  rw [h2]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hc)

theorem apply_eq_of_twUnramOff_isGalois {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [IsAlgClosed k] (hF : IsFunField k L) [Algebra.IsAlgebraic L A] (S : Set (HPlace k L))
    (σ : A ≃ₐ[L] A) (O : ValuationSubring A) (hO : O ≠ ⊤)
    (hk : ∀ c : k, algebraMap L A (algebraMap k L c) ∈ O) (hnot : ¬ twOverSet k L S A O)
    (hσ : ∀ a, σ a ∈ O ↔ a ∈ O) (E : IntermediateField L A) [IsGalois L E]
    (hE : twUnramOff k L A S E) : ∀ x ∈ E, σ x = x := by
  have : Algebra.IsAlgebraic E A := Algebra.IsAlgebraic.tower_top (K := L) E
  set W : ValuationSubring E := O.comap (algebraMap E A) with hW
  have hWt : W ≠ ⊤ := comap_ne_top_of_isAlgebraic₂ O hO
  have hWk : ∀ c : k, algebraMap L E (algebraMap k L c) ∈ W := by
    intro c
    rw [hW, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hk c
  have hWn : ¬ twOverSet k L S E W := by
    rintro ⟨V, hV, he⟩
    apply hnot
    refine ⟨V, hV, ?_⟩
    rw [← he, hW, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  let τ : E ≃ₐ[L] E := σ.restrictNormal E
  have hτc : ∀ a : E, algebraMap E A (τ a) = σ (algebraMap E A a) :=
    fun a => AlgEquiv.restrictNormal_commutes σ E a
  have hτ : τ ∈ galoisInertiaSet L E W := by
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · change algebraMap E A (τ a) ∈ O ↔ algebraMap E A a ∈ O
      rw [hτc]; exact hσ _
    · rw [valuation_comap_lt_one_iff₁₆ (algebraMap E A) O, map_sub, hτc]
      exact valuation_sub_lt_one_of_stabilises hF O hO hk σ hσ _ ha
  have h1 : τ = 1 := by
    have := hE W hWt hWk hWn
    rw [this] at hτ
    exact hτ
  intro x hx
  have := hτc ⟨x, hx⟩
  rw [h1] at this
  exact this.symm

theorem placeStabilizerFixesSigmaTower_holds : PlaceStabilizerFixesSigmaTower := by
  intro k L A _ _ _ _ _ hk hF halg Si S σ O hO hkO hnot hσ
  have hle : sgT k L A Si S ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    unfold sgT
    refine iSup_le fun E => ?_
    have : IsGalois L E.1 := E.2.2.1
    intro x hx
    rw [IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
    have h1 : σ x = x := apply_eq_of_twUnramOff_isGalois hF S σ O hO hkO hnot hσ E.1 E.2.2.2.2 x hx
    have h2 : ∀ m : ℕ, (σ ^ m) x = x := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ, AlgEquiv.mul_apply, h1, ih]
    rcases Int.eq_nat_or_neg m with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]; exact h2 m
    · rw [zpow_neg, zpow_natCast]
      conv_lhs => rw [← h2 m]
      exact AlgEquiv.symm_apply_apply _ _
  intro x hx
  exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) σ (Subgroup.mem_zpowers σ)

end ProSigmaTower
end G
end PadicSections
