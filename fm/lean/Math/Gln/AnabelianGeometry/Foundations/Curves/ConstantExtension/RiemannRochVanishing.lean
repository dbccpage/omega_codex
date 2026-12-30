import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PoleOrderReduction

noncomputable section

namespace PadicSections
namespace G

open B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem ge_of_inL {D Df : HDiv K F} {f : F} (hD : IsDivOf K F f Df) (hf : InL D f)
    (V : HPlace K F) {t : F} (ht : IsUnif V t) : -(D V) ≤ Df V := by
  have h := hf V t ht
  rw [hD V t ht] at h
  exact (zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos_of_isUnif₂ V ht) ht.1).1 h

theorem inL_of_ge {D Df : HDiv K F} {f : F} (hD : IsDivOf K F f Df)
    (h : ∀ V : HPlace K F, -(D V) ≤ Df V) : InL D f := by
  intro V t ht
  rw [hD V t ht]
  exact (zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos_of_isUnif₂ V ht) ht.1).2 (h V)

theorem deg_add_single_of_deg_eq_one (D : HDiv K F) (P : HPlace K F) (n : ℤ) (hP : P.deg = 1) :
    (D + Finsupp.single P n).deg = D.deg + n := by
  have h := (degHom K F).map_add D (Finsupp.single P n)
  change HDiv.deg (D + Finsupp.single P n) = HDiv.deg D + HDiv.deg (Finsupp.single P n) at h
  rw [h]
  congr 1
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hP]
  simp

theorem riemannRochSpace_add_single_mono (D : HDiv K F) (P : HPlace K F) {n n' : ℤ} (h : n ≤ n') :
    LSp (D + Finsupp.single P n) ≤ LSp (D + Finsupp.single P n') := by
  classical
  apply riemannRochSpace_mono₅
  intro V
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

variable (hu : ∀ V : HPlace K F, ∃ t : F, IsUnif V t)
  (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv K F, IsDivOf K F f D)
include hu hdiv

theorem exists_riemannRochSpace_add_single_eq_bot {g : ℤ} (hg : IsGenus K F g) (D : HDiv K F) (P : HPlace K F) :
    ∃ n : ℤ, LSp (D + Finsupp.single P n) = ⊥ := by
  classical
  let A : ℤ → Submodule K F := fun n => LSp (D + Finsupp.single P n)
  have hne : (Set.range fun n => Module.finrank K (A n)).Nonempty := ⟨_, 0, rfl⟩
  obtain ⟨n0, hn0⟩ := Nat.sInf_mem hne
  have hst : ∀ n ≤ n0, A n = A n0 := by
    intro n hn
    have := (hg.1 (D + Finsupp.single P n0)).1
    apply Submodule.eq_of_le_of_finrank_le (riemannRochSpace_add_single_mono D P hn)
    have e : Module.finrank K (A n0) = sInf (Set.range fun n => Module.finrank K (A n)) := hn0
    show Module.finrank K (A n0) ≤ Module.finrank K (A n)
    rw [e]
    exact Nat.sInf_le ⟨n, rfl⟩
  refine ⟨n0, ?_⟩
  by_contra hbot
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨Df, hDf⟩ := hdiv f hf0
  obtain ⟨t, ht⟩ := hu P
  let n := min n0 (-(D P) - Df P - 1)
  have hfn : f ∈ A n := by rw [hst n (min_le_left _ _)]; exact hf
  have h1 := ge_of_inL hDf (mem_riemannRochSpace_iff_inL₆.1 hfn) P ht
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
  have : n ≤ -(D P) - Df P - 1 := min_le_right _ _
  omega

end G
end PadicSections
