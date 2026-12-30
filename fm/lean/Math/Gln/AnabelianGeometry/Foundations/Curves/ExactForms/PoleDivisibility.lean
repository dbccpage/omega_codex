import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_uniformizer_zpow_le_of_le {V : HPlace k F} {t : F} (ht : IsUnif V t) {a b : ℤ} (hab : b ≤ a) :
    V.1.valuation t ^ a ≤ V.1.valuation t ^ b :=
  (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1).2 hab

theorem inL_mono₂ {D D' : HDiv k F} (hle : ∀ W, D W ≤ D' W) {f : F} (hf : InL D f) :
    InL D' f := fun W t ht => (hf W t ht).trans (valuation_uniformizer_zpow_le_of_le ht (by have := hle W; omega))

theorem deg_add_single_of_isAlgClosed [IsAlgClosed k] (hF : IsFunField k F) (B : HDiv k F) (V : HPlace k F)
    (n : ℤ) : HDiv.deg (B + Finsupp.single V n) = HDiv.deg B + n := by
  have hdeg1 := (CBaseT_base k F hF).2.2.2.2.2.1
  have e1 : HDiv.deg (B + Finsupp.single V n) = HDiv.deg B + HDiv.deg (Finsupp.single V n) :=
    map_add (degHom k F) B _
  rw [e1]
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hdeg1 V]
  simp

theorem exists_exact_pole_order_of_nonspecial [IsAlgClosed k] (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ))
    {B : HDiv k F} (hB : IsReducedNonspecial g B) (V : HPlace k F) (j : ℤ) (hj : 1 ≤ j) :
    ∃ w : F, InL (B + Finsupp.single V j) w ∧ ¬ InL (B + Finsupp.single V (j - 1)) w := by
  have hle0 : ∀ W, (B + Finsupp.single V (j - 1)) W ≤ (B + Finsupp.single V j) W := by
    intro W
    classical
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hleB : B ≤ B + Finsupp.single V (j - 1) := by
    rw [Finsupp.le_def]
    intro W
    classical
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hmono := finrank_riemannRochSpace_le_add_deg_sub CBaseT_base laurentExpansion_at_places hF (j - 1).toNat
    (B + Finsupp.single V (j - 1)) B hleB (by rw [deg_add_single_of_isAlgClosed hF]; omega)
  have hB1 : Module.finrank k (LSp B) = 1 := hB.2.2.2.2
  have hdB : HDiv.deg B = g := hB.2.2.2.1
  have hl1 := (hg.1 (B + Finsupp.single V j)).2
  rw [deg_add_single_of_isAlgClosed hF, hdB] at hl1
  rw [hB1] at hmono
  have hsub : LSp (B + Finsupp.single V (j - 1)) ≤ LSp (B + Finsupp.single V j) :=
    Submodule.span_mono fun f hf => inL_mono₂ hle0 hf
  have hne : LSp (B + Finsupp.single V (j - 1)) ≠ LSp (B + Finsupp.single V j) := by
    intro he
    rw [he] at hmono
    omega
  obtain ⟨w, hw1, hw0⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hsub hne)
  exact ⟨w, mem_riemannRochSpace_iff_inL₃.1 hw1, fun h => hw0 (mem_riemannRochSpace_iff_inL₃.2 h)⟩

theorem char_dvd_poleOrder_of_exact_form [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (hF : IsFunField k F)
    {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k} (hφ : IsLaurentExpansionAt V t φ)
    {h : F} {M : ℤ}
    (hform : ∃ g : F, dd (k := k) h = g • dd (k := k) t ∧ V.1.valuation g ≤ V.1.valuation t ^ (-M))
    {N : ℤ} (hN : M < N) (ha : (φ h).coeff (-N) ≠ 0) : (p : ℤ) ∣ N := by
  obtain ⟨g0, hg0, hv⟩ := hform
  obtain ⟨u, hu, hc⟩ := laurentExpansion_auxiliary_holds k F hF V t φ hφ h
  have hdt := dd_ne_of_isUnif hF hφ.1
  have hgu : g0 = u := smul_left_injective F hdt (hg0.symm.trans hu)
  rw [hgu, valuation_le_zpow_iff_coeff_eq_zero hφ] at hv
  have h1 := hv (-N - 1) (by omega)
  rw [hc, show -N - 1 + 1 = -N by ring] at h1
  have h2 : ((-N : ℤ) : k) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h ha
  have h3 : ((N : ℤ) : k) = 0 := by push_cast at h2 ⊢; exact neg_eq_zero.1 h2
  exact (CharP.intCast_eq_zero_iff k p N).1 h3

end G
end PadicSections
