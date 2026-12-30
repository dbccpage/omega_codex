import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_eq_of_isUnif₁₈ {V : B.HPlace ka K} {t t' : K} (ht : B.IsUnif V t) (ht' : B.IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem valuation_pos_of_isUnif₇ {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)

theorem valuation_zpow_anti_of_isUnif {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) {m n : ℤ} (h : m ≤ n) :
    V.1.valuation t ^ n ≤ V.1.valuation t ^ m :=
  zpow_le_zpow_right_of_le_one₀ (valuation_pos_of_isUnif₇ ht) ht.1.le h

theorem valuation_zpow_strictAnti_of_isUnif {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) {m n : ℤ} (h : m < n) :
    V.1.valuation t ^ n < V.1.valuation t ^ m :=
  zpow_lt_zpow_right_of_lt_one₀ (valuation_pos_of_isUnif₇ ht) ht.1 h

theorem inRiemannRochSpace_iff_valuation_le {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    {D : B.HDiv ka K} {f : K} :
    B.InL D f ↔ ∀ V, V.1.valuation f ≤ V.1.valuation (pi V : K) ^ (-(D V)) := by
  constructor
  · intro h V; exact h V _ (hpi V)
  · intro h V t ht; rw [valuation_eq_of_isUnif₁₈ ht (hpi V)]; exact h V

theorem mem_riemannRochSpace_iff_valuation_le {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    {D : B.HDiv ka K} {f : K} :
    f ∈ B.LSp D ↔ ∀ V, V.1.valuation f ≤ V.1.valuation (pi V : K) ^ (-(D V)) := by
  rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃, inRiemannRochSpace_iff_valuation_le hpi]

theorem exists_valuation_eq_uniformizer_zpow₂ (hb : FunctionFieldBasicProperties ka K) {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    {f : K} (hf : f ≠ 0) (V : B.HPlace ka K) :
    ∃ m : ℤ, V.1.valuation f = V.1.valuation (pi V : K) ^ m := by
  obtain ⟨D, hD⟩ := hb.2.2.2.2.1 f hf
  exact ⟨D V, hD V _ (hpi V)⟩

theorem uniformizer_zpow_le_valuation_of_not_le_succ (hb : FunctionFieldBasicProperties ka K) {pi : B.HPlace ka K → Kˣ}
    (hpi : ∀ V, B.IsUnif V (pi V : K)) {f : K} (hf : f ≠ 0) {V : B.HPlace ka K} {n : ℤ}
    (h : ¬ V.1.valuation f ≤ V.1.valuation (pi V : K) ^ (n + 1)) :
    V.1.valuation (pi V : K) ^ n ≤ V.1.valuation f := by
  obtain ⟨m, hm⟩ := exists_valuation_eq_uniformizer_zpow₂ hb hpi hf V
  rw [hm] at h ⊢
  have hmn : m ≤ n := by
    by_contra hc
    exact h (valuation_zpow_anti_of_isUnif (hpi V) (by omega))
  exact valuation_zpow_anti_of_isUnif (hpi V) hmn

theorem divisor_deg_add₇ (D E : B.HDiv ka K) : (D + E).deg = D.deg + E.deg :=
  (B.degHom ka K).map_add D E

theorem divisor_deg_sub₇ (D E : B.HDiv ka K) : (D - E).deg = D.deg - E.deg :=
  (B.degHom ka K).map_sub D E

theorem divisor_deg_zsmul₄ (n : ℤ) (D : B.HDiv ka K) : (n • D).deg = n * D.deg := by
  change (B.degHom ka K) (n • D) = n * (B.degHom ka K) D
  rw [map_zsmul, smul_eq_mul]

theorem divisor_deg_single₆ (P : B.HPlace ka K) (n : ℤ) :
    B.HDiv.deg (Finsupp.single P n : B.HDiv ka K) = n * P.deg := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

theorem deg_finsetDivisor (T : Finset (B.HPlace ka K)) : (fD T).deg = ∑ P ∈ T, (P.deg : ℤ) := by
  unfold fD
  have := map_sum (B.degHom ka K) (fun v => Finsupp.single v (1 : ℤ)) T
  change (B.degHom ka K) _ = _
  rw [this]
  refine Finset.sum_congr rfl fun P _ => ?_
  change B.HDiv.deg (Finsupp.single P (1 : ℤ) : B.HDiv ka K) = _
  rw [divisor_deg_single₆, one_mul]

theorem finsetDivisor_apply (T : Finset (B.HPlace ka K)) (V : B.HPlace ka K) :
    fD T V = if V ∈ T then 1 else 0 := by
  unfold fD
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

end FunctionFieldLFunctionRoots
end G
end PadicSections
