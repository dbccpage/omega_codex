import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WeilReciprocity.GeometricGaloisGroup
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WeilReciprocity.FractionalPartScaling

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots B HR OrderBoundAtPoint RamifiedWittVectors EulerProductAndPowerSums AffineCurveCorrespondences

def CurveOrderCongruences : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ _ => ∀ (X : Cv K) a V a' α, X.IsAdmissibleCurve p a → IsIrreducibleTrivialModEllCube p l X V → IsUnitRootKummerElement p l 𝒪 r₀ X a' (tr l V) α →
  ∀ T o, IsOrdersAtGoodPlaces p X (α ^ (p ^ a' - 1))⁻¹ T o → ∃ (a'' : ℕ) (X' : Cv K) (ka : Type) (_ : Field ka) (_ : Algebra ka X'.F)
    (Z : Finset (B.HPlace ka X'.F)) (g : ℤ) (c : ℕ) (T' : Finset (B.HPlace ka X'.F)) (φ : ValuationSubring (HE.Cl K) → B.HPlace ka X'.F)
    (e : B.HPlace ka X'.F → ℕ), IsConstantFieldExtension₃ p X a'' X' ∧ IsRationalPlaceSetting p l X' a'' ka Z ∧ B.IsGenus ka X'.F g ∧ a' ∣ a'' ∧ (c : ℤ) ≤ 25 * (g + Z.card) ∧
    Set.InjOn φ T ∧
    (∀ w ∈ T, φ w ∈ T' → o w * (((p ^ a'' - 1) / (p ^ a' - 1) : ℕ) : ℤ) ≡ (e (φ w) : ℤ) [ZMOD ((p ^ a'' - 1 : ℕ) : ℤ)]) ∧
    (∀ w ∈ T, φ w ∉ T' → o w * (((p ^ a'' - 1) / (p ^ a' - 1) : ℕ) : ℤ) ≡ 0 [ZMOD ((p ^ a'' - 1 : ℕ) : ℤ)]) ∧
    ∀ i : ℕ, ∑ z ∈ T', p ^ i * e z % (p ^ a'' - 1) ≤ (p ^ a'' - 1) * c

def CurveOrderCongruencesImplication : Prop := ConstantExtensionSettingExists → Aut → AbN → CBh → KummerElementPairStatement → ArtinSchreierConstantExists → HeckeReciprocalRoots → CurveOrderCongruences

theorem nmCbL_of_k (hk : CurveOrderCongruences) : CbL := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK 𝒪 r₀ θ hr hθ
  refine ⟨25, ?_⟩
  intro X a V a' α hX hV hKm i T o hOd
  obtain ⟨a'', X', kb, _, _, Z, g, c, T', φ, e, hEx, hBg, hgen, hd, hc, hinj, hin, hout, hsum⟩ :=
    hk p l hpl ka K hK 𝒪 r₀ θ hr hθ X a V a' α hX hV hKm T o hOd
  refine ⟨a'', X', kb, inferInstance, inferInstance, Z, g, hEx, hBg, hgen, ?_⟩
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have ha'' : 1 ≤ a'' := hEx.2.1.2.2.1
  have h2 : 2 ≤ p ^ a'' := le_trans hp (Nat.le_self_pow (by omega) p)
  have hM : 0 < p ^ a'' - 1 := by omega
  have key := sum_le_of_injective_of_sum_le_mul T T' φ hinj (fun w => Int.fract ((p : ℚ) ^ i * (o w : ℚ) / ((p : ℚ) ^ a' - 1)))
    (fun z => p ^ i * e z % (p ^ a'' - 1)) (p ^ a'' - 1) c hM ?_ ?_ (hsum i)
  · have hcq : (c : ℚ) ≤ 25 * ((g : ℚ) + Z.card) := by exact_mod_cast hc
    exact le_trans key (by simpa using hcq)
  · intro w hw hφ
    have he := (hin w hw hφ).mul_left ((p : ℤ) ^ i)
    rw [← mul_assoc] at he
    rw [fract_eq_emod_div_pow_sub_one p a' a'' i hp ha'' hd (o w) _ he]
    congr 1
  · intro w hw hφ
    have he := (hout w hw hφ).mul_left ((p : ℤ) ^ i)
    rw [← mul_assoc, mul_zero] at he
    show Int.fract _ = 0
    rw [fract_eq_emod_div_pow_sub_one p a' a'' i hp ha'' hd (o w) _ he]
    simp

theorem weilReciprocityImplication_of_orderCongruencesImplication (hk : CurveOrderCongruencesImplication) : WeilReciprocityImplication := fun h1 h2 h3 h4 h5 h6 h7 => nmCbL_of_k (hk h1 h2 h3 h4 h5 h6 h7)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
