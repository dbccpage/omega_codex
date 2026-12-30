import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.DivisorResidues
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.SumZeroVectors

namespace PadicSections
namespace G

open B

section ResidueImageSumZero

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem dvd_sum_of_sum_eq_zero_of_dvd_off {S : Finset (HPlace k F)} {n : ℕ} (D : HDiv k F)
    (h0 : D.sum (fun _ m => m) = 0) (hoff : ∀ V, V ∉ S → (n : ℤ) ∣ D V) :
    (n : ℤ) ∣ ∑ V ∈ S, D V := by
  classical
  have h1 : ∑ V ∈ D.support, D V = ∑ V ∈ S ∪ D.support, D V :=
    Finset.sum_subset Finset.subset_union_right (fun V _ hV => by
      by_contra h; exact hV (Finsupp.mem_support_iff.mpr h))
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff] at h1
  have h3 : ∑ V ∈ D.support, D V = 0 := h0
  have h4 : (n : ℤ) ∣ ∑ V ∈ D.support \ S, D V :=
    Finset.dvd_sum fun V hV => hoff V (Finset.mem_sdiff.mp hV).2
  have h5 : ∑ V ∈ S, D V = - ∑ V ∈ D.support \ S, D V := by linarith
  rw [h5]; exact (dvd_neg).2 h4

theorem deg_eq_finsupp_sum_of_deg_one (hdeg1 : ∀ V : HPlace k F, V.deg = 1) (D : HDiv k F) :
    HDiv.deg D = D.sum (fun _ m => m) := by
  unfold HDiv.deg
  exact Finsupp.sum_congr (fun V _ => by rw [hdeg1]; simp)

theorem orderResidueHom_mem_ker_coordinateSumHom (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (hdeg1 : ∀ V : HPlace k F, V.deg = 1)
    (hdp : ∀ D ∈ Prin k F, HDiv.deg D = 0) {S : Finset (HPlace k F)} {n : ℕ} {f : Fˣ}
    (hf : f ∈ twU k F S n) :
    Multiplicative.toAdd (orderResidueHom k F hU hD S n f) ∈ (coordinateSumHom S n).ker := by
  rw [AddMonoidHom.mem_ker, coordinateSumHom_apply]
  have hp : unitDivisor k F hD f ∈ Prin k F := ⟨f, f.ne_zero, unitDivisor_spec hD f⟩
  have h0 := hdp _ hp
  rw [deg_eq_finsupp_sum_of_deg_one hdeg1] at h0
  have hd := dvd_sum_of_sum_eq_zero_of_dvd_off _ h0 ((unitDivisor_memU hU hD).1 hf)
  simp only [orderResidueHom_apply]
  rw [Finset.sum_coe_sort S (fun V => ((unitDivisor k F hD f V : ℤ) : ZMod n)), ← Int.cast_sum]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 hd

end ResidueImageSumZero

end G
end PadicSections
