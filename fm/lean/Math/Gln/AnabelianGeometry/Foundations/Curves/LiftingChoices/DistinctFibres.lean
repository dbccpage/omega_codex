import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.BasisThroughElement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V
open Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isDivOf_mul_add₅ {f f' : F} {X Y : HDiv k F} (hX : IsDivOf k F f X) (hY : IsDivOf k F f' Y) :
    IsDivOf k F (f * f') (X + Y) := fun V t ht => by
  rw [map_mul, hX V t ht, hY V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem exists_large_not_ringChar_dvd (k : Type) [Field k] (γ : ℕ) :
    ∃ m, 2 * γ + 1 ≤ m ∧ ¬ ringChar k ∣ m := by
  by_cases h : ringChar k ∣ 2 * γ + 1
  · refine ⟨2 * γ + 1 + 1, by omega, fun h' => ?_⟩
    have h1 : ringChar k ∣ 1 := (Nat.dvd_add_right h).1 h'
    exact CharP.ringChar_ne_one (Nat.dvd_one.1 h1)
  · exact ⟨2 * γ + 1, le_rfl, h⟩

theorem sum_single_apply_eq_zero_of_disjoint_places {m g : ℕ} (W' : Fin m → HPlace k F) (W : Fin g → HPlace k F)
    (hd : ∀ j i, W' j ≠ W i) (i : Fin g) : (∑ j, Finsupp.single (W' j) (1 : ℤ)) (W i) = 0 := by
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [Finsupp.single_apply, if_neg (hd j i)]

theorem exists_injective_isUnif_sub_const [IsAlgClosed k] (hK : IsFunField k F) {g : ℕ} (hg : IsGenus k F g)
    (W : Fin g → HPlace k F) (hW : Function.Injective W) (m : ℕ) (hm : 2 * g + 1 ≤ m)
    (W' : Fin m → HPlace k F) (hd : ∀ j i, W' j ≠ W i) {tb : F}
    (htb : tb ∈ LSp (∑ j, Finsupp.single (W' j) (1 : ℤ)))
    (hn : ∀ i i', tb ∉ (LSp (∑ j, Finsupp.single (W' j) (1 : ℤ) - Finsupp.single (W i) 1 -
        Finsupp.single (W i') 1) ⊔ Submodule.span k {(1 : F)} : Submodule k F)) :
    ∃ ta : Fin g → k, Function.Injective ta ∧ ∀ i, IsUnif (W i) (tb - algebraMap k F (ta i)) := by
  obtain ⟨-, -, -, -, -, hall, -⟩ := CBaseT_base k F hK
  set G : HDiv k F := ∑ j, Finsupp.single (W' j) (1 : ℤ) with hG
  have hG0 : ∀ V, 0 ≤ G V := sum_single_one_apply_nonneg W'
  have hdG : HDiv.deg G = m := hDiv_deg_sum_single_one_eq_card hall W'
  have hc : ∀ i, ∃ c : k, tb - algebraMap k F c ∈ LSp (G - Finsupp.single (W i) 1) := fun i =>
    exists_sub_const_mem_lSp_sub_single hK hg G (W i) hG0 (sum_single_apply_eq_zero_of_disjoint_places W' W hd i) (by omega) htb
  choose ta hta using hc
  refine ⟨ta, fun i i' h => ?_, fun i => isUnif_sub_const_of_not_mem_lSp_sup_span hK G (W i)
    (sum_single_apply_eq_zero_of_disjoint_places W' W hd i) (hta i) (hn i i)⟩
  by_contra hne
  exact false_of_not_mem_lSp_sub_sub_sup_span_one hK G (W i) (W i') (hW.ne hne) (hta i) (h ▸ hta i') (hn i i')

end G
end PadicSections
