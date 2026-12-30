import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.TripleMatching

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

theorem rootsSameStabilizer_holds : RootsSameStabilizer := by
  intro k L A _ _ _ _ _ l hl z hz H j y₁ y₂ he h0
  have hn : NeZero (l ^ j) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hinj : Function.Injective ((algebraMap L (maximalProLExtension k L A l)).comp (algebraMap k L)) :=
    (algebraMap L (maximalProLExtension k L A l)).injective.comp (algebraMap k L).injective
  have hζ : IsPrimitiveRoot (proLTowerConstant k L A l (z j)) (l ^ j) := (hz j).1.map_of_injective hinj
  have hy20 : y₂ ^ (l ^ j) ≠ 0 := pow_ne_zero _ h0
  have h10 : y₁ ≠ 0 := by
    rintro rfl
    apply hy20
    rw [← he, zero_pow (pow_ne_zero _ hl.ne_zero)]
  have hw : (y₁ / y₂) ^ (l ^ j) = 1 := by rw [div_pow, he, div_self hy20]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hw
  have hy : y₁ = proLTowerConstant k L A l (z j) ^ i * y₂ := by rw [hi, div_mul_cancel₀ _ h0]
  have hc0 : proLTowerConstant k L A l (z j) ^ i ≠ 0 := by rw [hi]; exact div_ne_zero h10 h0
  have hfix : ∀ g : fullTowerGaloisGroup k L A l, g (proLTowerConstant k L A l (z j) ^ i) = proLTowerConstant k L A l (z j) ^ i := by
    intro g
    rw [map_pow]
    congr 1
    exact g.commutes _
  ext g
  simp only [stabilizerIn₂, Subgroup.mem_inf, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
  apply and_congr_right
  intro _
  rw [hy, map_mul, hfix g]
  constructor
  · intro h
    exact mul_left_cancel₀ hc0 h
  · intro h
    rw [h]

end G
end PadicSections

end
