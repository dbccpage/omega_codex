import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ordAt_eq_of_isDivOf₃ (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F} {D : HDiv k F}
    (hD : IsDivOf k F f D) (V : HPlace k F) : PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V = D V := by
  obtain ⟨t, ht⟩ := hu V
  exact PadicSections.K.HyperellipticPrincipalDivisors.unif_zpow_inj V ht
    ((PadicSections.K.HyperellipticPrincipalDivisors.ordAt_spec ht (hD V t ht) t ht).symm.trans (hD V t ht))

theorem deg_single_of_deg_eq_one₂ (hd1 : ∀ V : HPlace k F, V.deg = 1) (V : HPlace k F) (c : ℤ) :
    HDiv.deg (Finsupp.single V c) = c := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hd1 V]
  simp

theorem deg_eq_sum_support₃ (hd1 : ∀ V : HPlace k F, V.deg = 1) (D : HDiv k F) :
    HDiv.deg D = ∑ V ∈ D.support, D V := by
  unfold HDiv.deg Finsupp.sum
  simp [hd1]

theorem sum_ordAt_eq_zero (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hd1 : ∀ V : HPlace k F, V.deg = 1) (hdp : ∀ D ∈ Prin k F, HDiv.deg D = 0)
    {SH : Set (HPlace k F)} (T : Finset (HPlace k F)) (hT : ∀ V, V ∈ T ↔ V ∈ SH) {n : ℕ}
    {f : Fˣ} (hf : f ∈ twUSet k F SH n) :
    ∑ V ∈ T, ((PadicSections.K.HyperellipticPrincipalDivisors.ordAt (f : F) V : ℤ) : ZMod n) = 0 := by
  classical
  obtain ⟨D, hD, hdv⟩ := hf
  have h0 : ∑ V ∈ D.support, D V = 0 := by
    rw [← deg_eq_sum_support₃ hd1 D]; exact hdp D ⟨f, f.ne_zero, hD⟩
  simp_rw [ordAt_eq_of_isDivOf₃ hu hD]
  have e1 : ∑ V ∈ T, ((D V : ℤ) : ZMod n) = ∑ V ∈ D.support ∪ T, ((D V : ℤ) : ZMod n) := by
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro V _ hV
    obtain ⟨m, hm⟩ := hdv V (fun h => hV ((hT V).2 h))
    rw [hm]; push_cast; simp
  have e2 : ∑ V ∈ D.support ∪ T, ((D V : ℤ) : ZMod n) = ∑ V ∈ D.support, ((D V : ℤ) : ZMod n) := by
    refine (Finset.sum_subset Finset.subset_union_left ?_).symm
    intro V _ hV
    rw [Finsupp.notMem_support_iff.1 hV]; simp
  rw [e1, e2, ← Int.cast_sum, h0, Int.cast_zero]

end G
end PadicSections

end
