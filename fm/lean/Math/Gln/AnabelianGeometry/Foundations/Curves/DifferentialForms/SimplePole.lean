import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.NonvanishingResidue
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.SimplePoles
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

section
open Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem inL_mono_divisor₂ {D D' : HDiv k F} (h : D ≤ D') {f : F} (hf : InL D f) : InL D' f := by
  intro V t ht
  refine (hf V t ht).trans ?_
  exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one (Voc_unif_ne_zero V ht) ht.1).2 (by have := h V; omega)

theorem riemannRochSpace_mono₄ {D D' : HDiv k F} (h : D ≤ D') : LSp D ≤ LSp D' :=
  Submodule.span_mono fun _ hf => inL_mono_divisor₂ h hf

theorem MRankB_smul_add (rV : KaehlerDifferential k F →ₗ[k] k) (u u' : F) (c : k)
    (x : KaehlerDifferential k F) :
    rV ((u + algebraMap k F c * u') • x) = rV (u • x) + c * rV (u' • x) := by
  rw [add_smul, mul_smul, algebraMap_smul, map_add, rV.map_smul c, smul_eq_mul]

theorem residueForm_add_divisor_add_smul (r : HPlace k F → KaehlerDifferential k F →ₗ[k] k)
    (hr : ∀ V, IsResidueMapAt V (r V)) {B B' : HDiv k F} (hd : Disjoint B.support B'.support)
    {u u' : F} (hu : u ∈ LSp B) (hu' : u' ∈ LSp B') {x y : KaehlerDifferential k F}
    (hx : FormIn 0 x) (hy : FormIn 0 y) (c : k) :
    MOq r (B + B') (u + algebraMap k F c * u') x y = MOq r B u x y + c * c * MOq r B' u' x y := by
  unfold MOq
  rw [Finsupp.support_add_eq hd, Finset.sum_union hd, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : B' b = 0 := Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 hd hb)
    rw [MRankB_smul_add, MRankB_smul_add, MRankL_zero (hr b) hb' hu' hx,
      MRankL_zero (hr b) hb' hu' hy]
    ring
  · refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : B b = 0 := Finsupp.notMem_support_iff.1 (Finset.disjoint_right.1 hd hb)
    rw [MRankB_smul_add, MRankB_smul_add, MRankL_zero (hr b) hb' hu hx,
      MRankL_zero (hr b) hb' hu hy]
    ring

theorem MRankB_lin (r : HPlace k F → KaehlerDifferential k F →ₗ[k] k) (B : HDiv k F) (u : F)
    {n : ℕ} (c : Fin n → k) (v : Fin n → KaehlerDifferential k F) (y : KaehlerDifferential k F) :
    MOq r B u (∑ i, c i • v i) y = ∑ i, c i * MOq r B u (v i) y := by
  unfold MOq
  simp only [Finset.smul_sum, smul_comm u, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem MRankB_symm (r : HPlace k F → KaehlerDifferential k F →ₗ[k] k) (B : HDiv k F) (u : F)
    (x y : KaehlerDifferential k F) : MOq r B u x y = MOq r B u y x := by
  unfold MOq
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem MRankB_fresh {α : Type} [Infinite α] (X : Finset α) (m : ℕ) :
    ∃ A : Finset α, Disjoint A X ∧ m ≤ A.card := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α (m + X.card)
  refine ⟨s \ X, Finset.sdiff_disjoint, ?_⟩
  have := Finset.le_card_sdiff X s
  omega

variable [IsAlgClosed k]

theorem MRankB_E_supp (T : Finset (HPlace k F)) : (ReducedDivisorOfSupport T).support = T := by
  classical
  ext V
  rw [Finsupp.mem_support_iff, reducedDivisorOfSupport_apply]
  split_ifs with h <;> simp [h]

theorem MRankB_E_red (T : Finset (HPlace k F)) : IsReducedEffectiveDivisor (ReducedDivisorOfSupport T) := by
  refine ⟨fun V => ?_, fun V => ?_⟩ <;> rw [reducedDivisorOfSupport_apply] <;> split_ifs <;> simp

theorem MRankB_E_mono (T T' : Finset (HPlace k F)) (h : T ⊆ T') : ReducedDivisorOfSupport T ≤ ReducedDivisorOfSupport T' := by
  intro V
  rw [reducedDivisorOfSupport_apply, reducedDivisorOfSupport_apply]
  split_ifs with h1 h2 <;> first | exact absurd (h h1) h2 | norm_num

theorem MRankB_pole (T : Finset (HPlace k F)) {b : HPlace k F} (hb : b ∈ T) {u : F}
    (hin : InL (ReducedDivisorOfSupport T) u) (hout : ¬ InL (ReducedDivisorOfSupport T - Finsupp.single b 1) u) :
    (∀ t, IsUnif b t → b.1.valuation u ≤ b.1.valuation t ^ (-1 : ℤ)) ∧ 1 < b.1.valuation u := by
  refine ⟨fun t ht => by have := hin b t ht; rwa [reducedDivisorOfSupport_apply, if_pos hb] at this, ?_⟩
  unfold InL at hout
  push Not at hout
  obtain ⟨V, t, ht, hlt⟩ := hout
  by_cases hV : V = b
  · subst hV
    rw [Finsupp.sub_apply, reducedDivisorOfSupport_apply, if_pos hb, Finsupp.single_eq_same, sub_self, neg_zero,
      zpow_zero] at hlt
    exact hlt
  · exfalso
    have := hin V t ht
    rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hV), sub_zero] at hlt
    exact absurd this (not_le.2 hlt)

end

end G
end PadicSections
