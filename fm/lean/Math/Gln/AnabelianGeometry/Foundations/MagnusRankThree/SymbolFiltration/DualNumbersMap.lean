import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolFiltration.Part02
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.DualNumbersMap

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration MagnusFiltration.SurfaceWeightFiltration TrivSqZeroExt

theorem zmod_pow_zero_one_eq_zero (p : ℕ) : (1 : ZMod (p ^ 0)) = 0 := by
  show (1 : ZMod 1) = 0
  exact Subsingleton.elim _ _

theorem inr_pow_eq_zero_zmod_pow {p K n : ℕ} (hKn : K + 1 ≤ n) (z : ZMod (p ^ K)) :
    (inr z : TrivSqZeroExt (ZMod (p ^ K)) (ZMod (p ^ K))) ^ n = 0 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have hK : K = 0 := by omega
    subst hK
    have hz : z = 0 := by rw [← mul_one z, zmod_pow_zero_one_eq_zero, mul_zero]
    rw [hz, inr_zero, zero_pow (by omega)]
  · rw [← Nat.sub_add_cancel h, pow_add, pow_two, inr_mul_inr, mul_zero]

theorem lift_inr_eq_of_surfaceTruncRel {p g w n K : ℕ} (hK : K + w ≤ n) (hw : 1 ≤ w) (σ : SL g → ZMod (p ^ K))
    (a b : FreeAlgebra ℤ (SL g)) (h : SurfaceTruncRel p g w n a b) :
    FreeAlgebra.lift ℤ (fun j => (inr (σ j) : TrivSqZeroExt (ZMod (p ^ K)) (ZMod (p ^ K)))) a =
      FreeAlgebra.lift ℤ (fun j => (inr (σ j) : TrivSqZeroExt (ZMod (p ^ K)) (ZMod (p ^ K)))) b := by
  have hc : (FreeAlgebra.lift ℤ fun j => (inr (σ j) : TrivSqZeroExt (ZMod (p ^ K)) (ZMod (p ^ K))))
      ∘ FreeAlgebra.ι ℤ = fun j => inr (σ j) := by
    funext j; simp
  rcases h with ⟨rfl, k, e, he, rfl⟩ | ⟨rfl, rfl⟩
  · unfold freeAlgebraWord
    rw [map_zero, map_mul, map_pow, map_natCast, map_list_prod, List.map_map, hc]
    rcases e with _ | ⟨c, e⟩
    · simp only [List.length_nil, mul_zero, add_zero] at he
      rw [List.map_nil, List.prod_nil, mul_one, ← inl_natCast, inl_pow,
        zmod_natCast_pow_eq_zero_of_le p K k (by omega), inl_zero]
    · rw [prod_map_inr_cons, ← inl_natCast, inl_pow, inl_mul_inr]
      split_ifs with hl
      · subst hl
        simp only [List.length_cons, List.length_nil] at he
        rw [zmod_natCast_pow_eq_zero_of_le p K k (by omega), zero_smul, inr_zero]
      · rw [smul_zero, inr_zero]
  · rw [map_one]
    have := SurfaceWordRingMaps.hom_truncatedSurfaceRelator n
      (FreeAlgebra.lift ℤ fun j => (inr (σ j) : TrivSqZeroExt (ZMod (p ^ K)) (ZMod (p ^ K)))).toRingHom
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, FreeAlgebra.lift_ι_apply] at this
    rw [this]
    apply List.prod_eq_one
    intro y hy
    rw [List.mem_ofFn] at hy
    obtain ⟨i, rfl⟩ := hy
    have hr : ∀ a b c d : TrivSqZeroExt (ZMod (p ^ K)) (ZMod (p ^ K)),
        a * b * c * d = (a * c) * (b * d) := fun a b c d => by ring
    rw [hr, SurfaceWeightFiltration.truncatedInvOneAdd_mul n _ (inr_pow_eq_zero_zmod_pow (by omega) _),
      SurfaceWeightFiltration.truncatedInvOneAdd_mul n _ (inr_pow_eq_zero_zmod_pow (by omega) _), one_mul]

noncomputable def ToDualNumbersModPow (p g w n K : ℕ) (hK : K + w ≤ n) (hw : 1 ≤ w)
    (σ : SL g → ZMod (p ^ K)) : SurfaceWordRing p g w n →+* TrivSqZeroExt (ZMod (p ^ K)) (ZMod (p ^ K)) :=
  RingQuot.lift ⟨(FreeAlgebra.lift ℤ
    (fun j => (inr (σ j) : TrivSqZeroExt (ZMod (p ^ K)) (ZMod (p ^ K))))).toRingHom,
    fun a b h => lift_inr_eq_of_surfaceTruncRel hK hw σ a b h⟩

theorem toDualNumbersModPow_mk (p g w n K : ℕ) (hK : K + w ≤ n) (hw : 1 ≤ w)
    (σ : SL g → ZMod (p ^ K)) (P : FreeAlgebra ℤ (SL g)) :
    ToDualNumbersModPow p g w n K hK hw σ (SurfaceWordRing.mk p g w n P) =
      FreeAlgebra.lift ℤ (fun j => (inr (σ j) : TrivSqZeroExt (ZMod (p ^ K)) (ZMod (p ^ K)))) P :=
  RingQuot.lift_mkRingHom_apply _ _ _

end MagnusRankThree
end PadicSections
