import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

universe u

namespace PadicSections
namespace Y

open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem valuation_unif_pos₄ (V : HPlace k F) {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

theorem valuation_unif_zpow_antitone (V : HPlace k F) {t : F} (ht : IsUnif V t) {m n : ℤ} (h : m ≤ n) :
    V.1.valuation t ^ n ≤ V.1.valuation t ^ m :=
  zpow_le_zpow_right_of_le_one₀ (valuation_unif_pos₄ V ht) ht.1.le h

theorem Loc_inL {D : HDiv k F} {f : F} (hf : f ∈ LSp D) : InL D f := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => intro V t ht; simp
  | add x y _ _ hx hy =>
    intro V t ht
    exact (V.1.valuation.map_add x y).trans (max_le (hx V t ht) (hy V t ht))
  | smul c x _ hx =>
    intro V t ht
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans (hx V t ht)

theorem Loc_inL_mono {D E : HDiv k F} (h : ∀ V, D V ≤ E V) {f : F} (hf : InL D f) :
    InL E f := fun V t ht => (hf V t ht).trans (valuation_unif_zpow_antitone V ht (neg_le_neg (h V)))

theorem Loc_LSp_mono {D E : HDiv k F} (h : ∀ V, D V ≤ E V) : LSp D ≤ LSp E :=
  Submodule.span_mono fun _ hf => Loc_inL_mono h hf

theorem Loc_formIn_mono {D E : HDiv k F} (h : ∀ V, D V ≤ E V)
    {ω : KaehlerDifferential k F} (hω : PadicSections.O.FormIn D ω) : PadicSections.O.FormIn E ω := by
  intro V t ht
  obtain ⟨g, hg, hv⟩ := hω V t ht
  exact ⟨g, hg, hv.trans (valuation_unif_zpow_antitone V ht (neg_le_neg (h V)))⟩

theorem Loc_H0_mono {D E : HDiv k F} (h : ∀ V, D V ≤ E V) :
    PadicSections.O.BoundedPoleForms k F D ≤ PadicSections.O.BoundedPoleForms k F E :=
  Submodule.span_mono fun _ hω => Loc_formIn_mono h hω

theorem inL_one_of_effective₂ {E : HDiv k F} (h : ∀ V, 0 ≤ E V) : InL E (1 : F) := by
  intro V t ht
  rw [map_one]
  exact one_le_zpow_of_nonpos₀ (valuation_unif_pos₄ V ht) ht.1.le (by linarith [h V])

theorem inL_add_mul₄ {D E : HDiv k F} {f g : F} (hf : InL D f) (hg : InL E g) :
    InL (D + E) (f * g) := by
  intro V t ht
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ (Voc_unif_ne_zero V ht)]
  exact mul_le_mul' (hf V t ht) (hg V t ht)

theorem Loc_deg_single (z : HPlace k F) :
    HDiv.deg (Finsupp.single z (1 : ℤ)) = (z.deg : ℤ) := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]
  simp

end Y
end PadicSections
