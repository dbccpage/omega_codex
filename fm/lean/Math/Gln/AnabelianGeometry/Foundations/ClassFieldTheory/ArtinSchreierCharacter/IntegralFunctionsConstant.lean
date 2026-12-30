import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.TraceStatements
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem asCst_holds : EverywhereIntegralIsConstant := by
  intro ka K _ _ _ _ hK h hh
  obtain ⟨-, -, -, hr1, -⟩ := FunctionFieldLFunctionRoots.base_holds ka K hK
  have hL : ∀ f : K, (∀ x : B.HPlace ka K, f ∈ x.1) → f ∈ B.LSp (0 : B.HDiv ka K) := by
    intro f hf
    apply Submodule.subset_span
    intro V t _
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    exact (V.1.valuation_le_one_iff f).2 (hf V)
  have h1 := hL 1 (fun x => x.1.one_mem)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1⟩ : B.LSp (0 : B.HDiv ka K))
    (by intro h0; exact one_ne_zero (congrArg Subtype.val h0))).1 hr1 ⟨h, hL h hh⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa [Algebra.smul_def] using this

theorem zpow_ne {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (hγ : γ < 1) {k : ℤ}
    (hk : k ≠ 0) : γ ^ k ≠ 1 := by
  rcases lt_or_gt_of_ne hk with hk | hk
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat (le_of_lt hk)
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
    rw [hm, zpow_neg, zpow_natCast, Ne, inv_eq_one]
    exact ne_of_lt (pow_lt_one₀ zero_le hγ hm0)
  · lift k to ℕ using le_of_lt hk
    rw [zpow_natCast]
    exact ne_of_lt (pow_lt_one₀ zero_le hγ (by omega))

theorem zpow_lt {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (hγ : γ < 1) {k : ℤ}
    (hk : 0 < k) : γ ^ k < 1 := by
  lift k to ℕ using le_of_lt hk
  rw [zpow_natCast]
  exact pow_lt_one₀ zero_le hγ (by omega)

theorem order_eq_zero_of_valuation_eq_one {V : B.HPlace ka K} {t f : K} (ht : B.IsUnif V t) {k : ℤ}
    (hf : V.1.valuation f = V.1.valuation t ^ k) (h1 : V.1.valuation f = 1) : k = 0 := by
  by_contra hk
  exact zpow_ne ht.1 hk (hf ▸ h1)

theorem valuation_eq_one_of_valuation_sub_one_lt_one {V : B.HPlace ka K} {z : K} (hz : V.1.valuation (z - 1) < 1) :
    V.1.valuation z = 1 := by
  have : z = 1 + (z - 1) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hz), map_one]

theorem valuation_lt_one_iff_inv_not_mem₁₀ (V : ValuationSubring K) {z : K} (hz : z ≠ 0) :
    V.valuation z < 1 ↔ z⁻¹ ∉ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv_iff₀]
  constructor
  · intro h; exact ⟨(Valuation.pos_iff _).2 hz, h⟩
  · intro h; exact h.2

theorem trA_mul (a f : K) (z : K) (hz : z ∈ IntermediateField.adjoin ka ({a} : Set K)) :
    traceToAdjoinSimple (ka := ka) a (z * f) = z * traceToAdjoinSimple (ka := ka) a f := by
  unfold traceToAdjoinSimple
  have : z * f = (⟨z, hz⟩ : IntermediateField.adjoin ka ({a} : Set K)) • f := by
    rw [Algebra.smul_def]; rfl
  rw [this, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul]

theorem trA_mem (a f : K) :
    traceToAdjoinSimple (ka := ka) a f ∈ IntermediateField.adjoin ka ({a} : Set K) := by
  unfold traceToAdjoinSimple; exact SetLike.coe_mem _

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
