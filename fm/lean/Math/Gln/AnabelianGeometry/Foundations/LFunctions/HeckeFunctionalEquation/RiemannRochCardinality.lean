import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.RiemannRochSpaces

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem L0_const (h1 : Module.finrank ka (B.LSp (0 : B.HDiv ka K)) = 1) {a : K}
    (ha : a ∈ B.LSp (0 : B.HDiv ka K)) : ∃ c : ka, algebraMap ka K c = a := by
  have hne : (⟨1, one_mem_riemannRochSpace_zero⟩ : B.LSp (0 : B.HDiv ka K)) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 h1 ⟨a, ha⟩
  refine ⟨c, ?_⟩
  have h2 := congrArg Subtype.val hc
  rw [Submodule.coe_smul, Algebra.smul_def, mul_one] at h2
  exact h2

def riemannRochFinset (D : B.HDiv ka K) : Finset K :=
  if h : ((B.LSp D : Submodule ka K) : Set K).Finite then h.toFinset else ∅

theorem riemannRochSpace_finite [Finite ka] {D : B.HDiv ka K} (hD : FiniteDimensional ka (B.LSp D)) :
    ((B.LSp D : Submodule ka K) : Set K).Finite := by
  have : Finite (B.LSp D) := Module.finite_of_finite ka
  exact Set.toFinite _

theorem mem_riemannRochFinset [Finite ka] {D : B.HDiv ka K} (hD : FiniteDimensional ka (B.LSp D))
    (a : K) : a ∈ riemannRochFinset D ↔ a ∈ B.LSp D := by
  unfold riemannRochFinset
  rw [dif_pos (riemannRochSpace_finite hD), Set.Finite.mem_toFinset]
  rfl

theorem card_riemannRochFinset [Finite ka] {D : B.HDiv ka K} (hD : FiniteDimensional ka (B.LSp D)) :
    (riemannRochFinset D).card = Nat.card ka ^ Module.finrank ka (B.LSp D) := by
  have hf := riemannRochSpace_finite hD
  unfold riemannRochFinset
  rw [dif_pos hf]
  have : Finite (B.LSp D) := Module.finite_of_finite ka
  let _ := Fintype.ofFinite ka
  let _ := Fintype.ofFinite (B.LSp D)
  rw [← Set.ncard_eq_toFinset_card _ hf, ← Nat.card_coe_set_eq]
  change Nat.card (B.LSp D) = _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

end FunctionFieldLFunctionRoots
end G
end PadicSections
