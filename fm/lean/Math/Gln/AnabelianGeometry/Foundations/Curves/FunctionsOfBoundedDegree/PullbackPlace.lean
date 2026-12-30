import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionsOfBoundedDegree.DegreeZeroDivisors

noncomputable section

namespace PadicSections
namespace G
namespace PlacePullbackByAutomorphism

open B

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem v_ge (V : HPlace k L) {t f : L} (ht : IsUnif V t) {n : ℤ}
    (hf : V.1.valuation f = V.1.valuation t ^ n) (h : V.1.valuation f ≤ 1) : 0 ≤ n := by
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  rw [hf, ← zpow_zero (V.1.valuation t)] at h
  exact (zpow_le_zpow_iff_right_of_lt_one₀ h0 ht.1).1 h

theorem v_pos (V : HPlace k L) {t f : L} (ht : IsUnif V t) {n : ℤ}
    (hf : V.1.valuation f = V.1.valuation t ^ n) (h : V.1.valuation f < 1) : 1 ≤ n := by
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  by_contra hc
  have hn : n ≤ 0 := by omega
  have : V.1.valuation t ^ (0 : ℤ) ≤ V.1.valuation t ^ n :=
    (zpow_le_zpow_iff_right_of_lt_one₀ h0 ht.1).2 hn
  rw [zpow_zero, ← hf] at this
  exact absurd h (not_lt.2 this)

def back (a : L ≃ₐ[k] L) (V : HPlace k L) : HPlace k L :=
  UnivB.pmap (RingEquiv.refl k) a.symm.toRingEquiv (fun c => a.symm.commutes c) V

theorem mem_back (a : L ≃ₐ[k] L) (V : HPlace k L) (x : L) : x ∈ (back a V).1 ↔ a x ∈ V.1 := by
  show a.symm.toRingEquiv.symm x ∈ V.1 ↔ a x ∈ V.1
  rfl

theorem back_eq (a : L ≃ₐ[k] L) (V P : HPlace k L) (hP : ∀ x, a x ∈ P.1 ↔ x ∈ P.1)
    (h : back a V = P) : V = P := by
  apply Subtype.ext
  ext x
  have := mem_back a V (a.symm x)
  rw [h, AlgEquiv.apply_symm_apply] at this
  rw [← this, ← hP, AlgEquiv.apply_symm_apply]


theorem const_of (hL0 : Module.finrank k (LSp (0 : HDiv k L)) = 1) (h : L)
    (hh : ∀ V : HPlace k L, V.1.valuation h ≤ 1) : ∃ c : k, h = algebraMap k L c := by
  have hin : ∀ x : L, (∀ V : HPlace k L, V.1.valuation x ≤ 1) → x ∈ LSp (0 : HDiv k L) := by
    intro x hx
    refine Submodule.subset_span ?_
    intro V t _
    simpa using hx V
  have h1 : (1 : L) ∈ LSp (0 : HDiv k L) := hin 1 fun V => by simp
  have hne : (⟨1, h1⟩ : LSp (0 : HDiv k L)) ≠ 0 := fun e => one_ne_zero (congrArg Subtype.val e)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hL0 ⟨h, hin h hh⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.algebraMap_eq_smul_one]

theorem fix_top (a : L ≃ₐ[k] L) (f : L) (hf : a f = f) (hgen : IntermediateField.adjoin k {f} = ⊤) :
    a = 1 := by
  have hle : IntermediateField.adjoin k {f} ≤ IntermediateField.fixedField (Subgroup.zpowers a) := by
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
    intro x hx
    have hs : Subgroup.zpowers a ≤ MulAction.stabilizer (L ≃ₐ[k] L) f :=
      Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 hf)
    exact MulAction.mem_stabilizer_iff.1 (hs hx)
  ext x
  have hx : x ∈ IntermediateField.adjoin k {f} := by rw [hgen]; trivial
  exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) a (Subgroup.mem_zpowers a)

end PlacePullbackByAutomorphism
end G
end PadicSections
