import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.RankOne
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

variable {k κ : Type} [Field k] [Field κ] [Algebra k κ]

def constantsToValuationSubring (w : ValuationSubring κ) (hk : ∀ c : k, algebraMap k κ c ∈ w) : k →+* w where
  toFun c := ⟨algebraMap k κ c, hk c⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

theorem exists_residue_algebraMap_eq_of_trdeg_one [IsAlgClosed k] (w : ValuationSubring κ) (hw : w ≠ ⊤)
    (hk : ∀ c : k, algebraMap k κ c ∈ w) (htr : Algebra.trdeg k κ = 1)
    (b : IsLocalRing.ResidueField w) :
    ∃ c : k, ∃ h : algebraMap k κ c ∈ w, IsLocalRing.residue w ⟨_, h⟩ = b := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective b
  obtain ⟨c, hc⟩ := exists_valuation_sub_const_lt_one_of_trdeg_one w hw hk htr a a.2
  refine ⟨c, hk c, ?_⟩
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have : ((⟨algebraMap k κ c, hk c⟩ - a : w) : κ) = -((a : κ) - algebraMap k κ c) := by
    show algebraMap k κ c - (a : κ) = -((a : κ) - algebraMap k κ c)
    ring
  rw [this, Valuation.map_neg]
  exact hc

theorem isClosedEquicharValuedField_of_trdeg_one [IsAlgClosed k] [IsAlgClosed κ] (w : ValuationSubring κ) (hw : w ≠ ⊤)
    (hk : ∀ c : k, algebraMap k κ c ∈ w) (htr : Algebra.trdeg k κ = 1) : IsClosedEquicharRankOneValuedField κ w := by
  set φ0 : k →+* IsLocalRing.ResidueField w := (IsLocalRing.residue w).comp (constantsToValuationSubring w hk)
  have hsurj : Function.Surjective φ0 := by
    intro b
    obtain ⟨c, h, hc⟩ := exists_residue_algebraMap_eq_of_trdeg_one w hw hk htr b
    exact ⟨c, hc⟩
  have hbij : Function.Bijective φ0 := ⟨φ0.injective, hsurj⟩
  refine ⟨inferInstance, hw, IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective φ0 hbij), ?_, ?_⟩
  · intro x hx0 y hy
    rw [ValuationSubring.valuation_lt_one_iff] at hy
    have hx0' : (x : κ) ≠ 0 := fun h => hx0 (Subtype.ext h)
    obtain ⟨n, hn⟩ := exists_valuation_pow_le_of_trdeg_one w hk htr x y hx0' x.2 hy
    refine ⟨n, Ideal.mem_span_singleton'.2 ⟨⟨(y : κ) ^ n / x, ?_⟩, Subtype.ext ?_⟩⟩
    · rw [← w.valuation_le_one_iff, map_div₀, map_pow]
      exact div_le_one_of_le₀ hn zero_le
    · show (y : κ) ^ n / x * x = (y : κ) ^ n
      field_simp
  · letI : Algebra k (IsLocalRing.ResidueField w) := φ0.toAlgebra
    rw [← Algebra.ringChar_eq k κ, ← Algebra.ringChar_eq k (IsLocalRing.ResidueField w)]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
