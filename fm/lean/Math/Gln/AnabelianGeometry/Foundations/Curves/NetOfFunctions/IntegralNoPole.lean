import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.ChoiceOfNet
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.DivisorOfScalarMultiple

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_unif_zpow_le_iff₂ {V : HPlace k F} {t : F} (ht : IsUnif V t) {m n : ℤ} :
    V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1

theorem inL_of_neg_le_divisor {f : F} {E D : HDiv k F} (hf : IsDivOf k F f E) (h : -D ≤ E) : InL D f := by
  intro V t ht
  rw [hf V t ht]
  exact (valuation_unif_zpow_le_iff₂ ht).2 (by simpa using (Finsupp.le_def.1 h) V)

theorem inL_add_of_inL {D : HDiv k F} {f g : F} (hf : InL D f) (hg : InL D g) : InL D (f + g) :=
  fun V t ht => (V.1.valuation.map_add f g).trans (max_le (hf V t ht) (hg V t ht))

theorem inL_algebraMap_mul {D : HDiv k F} {f : F} (c : k) (hf : InL D f) :
    InL D (algebraMap k F c * f) := fun V t ht => by
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans (hf V t ht)

theorem neg_le_divisor_of_inL [IsAlgClosed k] (hF : IsFunField k F) {f : F} {E D : HDiv k F}
    (hf : IsDivOf k F f E) (hL : InL D f) : -D ≤ E := by
  rw [Finsupp.le_def]
  intro V
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
  have h := hL V t ht
  rw [hf V t ht] at h
  simpa using (valuation_unif_zpow_le_iff₂ ht).1 h

theorem valuation_ne_inv_uniformizer_of_le_one {V : HPlace k F} {t : F} (ht : IsUnif V t) {h : F}
    (hh : V.1.valuation h ≤ 1) (hv : V.1.valuation h = V.1.valuation t ^ (-1 : ℤ)) : False := by
  rw [hv, ← zpow_zero (V.1.valuation t), valuation_unif_zpow_le_iff₂ ht] at hh
  omega

end G
end PadicSections
