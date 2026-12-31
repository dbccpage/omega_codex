import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.NonOrdinaryPoint
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameCovers.GenusGrowth

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots B HR OrderBoundAtPoint RamifiedWittVectors EulerProductAndPowerSums AffineCurveCorrespondences

def GeometricGaloisFixesConstants : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) a, X.IsAdmissibleCurve p a → ∀ g ∈ GeometricProLKernelSet p l X, ∀ c ∈ HE.kSet (K := K) p, g c = c

def CbL : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ _ => ∃ A : ℕ, ∀ (X : Cv K) a V a' α, X.IsAdmissibleCurve p a → IsIrreducibleTrivialModEllCube p l X V → IsUnitRootKummerElement p l 𝒪 r₀ X a' (tr l V) α →
  ∀ (i : ℕ) T o, IsOrdersAtGoodPlaces p X (α ^ (p ^ a' - 1))⁻¹ T o → ∃ (a'' : ℕ) (X' : Cv K) (ka : Type) (_ : Field ka) (_ : Algebra ka X'.F)
    (Z : Finset (B.HPlace ka X'.F)) (g : ℤ), IsConstantFieldExtension₃ p X a'' X' ∧ IsRationalPlaceSetting p l X' a'' ka Z ∧ B.IsGenus ka X'.F g ∧
    ∑ w ∈ T, Int.fract ((p : ℚ) ^ i * (o w : ℚ) / ((p : ℚ) ^ a' - 1)) ≤ (A : ℚ) * ((g : ℚ) + Z.card)

def WeilReciprocityImplication : Prop := ConstantExtensionSettingExists → Aut → AbN → CBh → KummerElementPairStatement → ArtinSchreierConstantExists → HeckeReciprocalRoots → CbL


section
variable {K : Type} [Field K]

theorem field_le_of_toSubfield_eq_constant_adjoin (p : ℕ) (X X' : Cv K) (a : ℕ) (h : X'.F.toSubfield = SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a) :
    X.F ≤ X'.F := by
  intro y hy
  have : y ∈ SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a := Subfield.subset_closure (Or.inl hy)
  rw [← h] at this
  exact this

theorem geometricGaloisGroup_eq_of_toSubfield_eq (p : ℕ) (X X' : Cv K) (a : ℕ) (ha : 1 ≤ a) (h : X'.F.toSubfield = SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a) :
    GeometricGaloisSubgroup₃ p X' = GeometricGaloisSubgroup₃ p X := by
  ext g
  simp only [GeometricGaloisSubgroup₃, Subgroup.mem_inf, IntermediateField.mem_fixingSubgroup_iff, mem_fixingSubgroup_iff, AlgEquiv.smul_def]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun y hy => h1 y (field_le_of_toSubfield_eq_constant_adjoin p X X' a h hy), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun y hy => ?_, h2⟩
    have hle : SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a ≤ (g : HE.Cl K →+* HE.Cl K).eqLocusField (RingHom.id _) := by
      refine Subfield.closure_le.mpr ?_
      rintro x (hx | hx)
      · exact h1 x hx
      · exact h2 x ⟨a, ha, hx⟩
    have hy' : y ∈ SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a := by rw [← h]; exact hy
    exact hle hy'

theorem isSeparable_of_toSubfield_eq_constant_adjoin (p : ℕ) [Fact p.Prime] [CharP K p] (X₀ X X' : Cv K) (a : ℕ) (ha : 1 ≤ a)
    (h : X'.F.toSubfield = SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a) (hs : ∀ y ∈ X.F, IsSeparable X₀.F y) :
    ∀ y ∈ X'.F, IsSeparable X₀.F y := by
  have hle : SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a ≤ (separableClosure X₀.F (HE.Cl K)).toSubfield := by
    refine Subfield.closure_le.mpr ?_
    rintro x (hx | hx)
    · exact mem_separableClosure_iff.mpr (hs x hx)
    · apply mem_separableClosure_iff.mpr
      have hP : (Polynomial.X ^ (p ^ a) - Polynomial.X : Polynomial K).Separable :=
        galois_poly_separable p (p ^ a) (dvd_pow_self p (by omega))
      have h0 : Polynomial.aeval x (Polynomial.X ^ (p ^ a) - Polynomial.X : Polynomial K) = 0 := by
        simp only [map_sub, map_pow, Polynomial.aeval_X]; exact sub_eq_zero.mpr hx
      have hK : IsSeparable K x := Polynomial.Separable.of_dvd hP (minpoly.dvd K x h0)
      exact IsSeparable.tower_top X₀.F hK
  intro y hy
  have hy' : y ∈ SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a := by rw [← h]; exact hy
  exact mem_separableClosure_iff.mp (hle hy')
end

theorem nmCbN_of (hG : G1b) (hN : GeometricGaloisFixesConstants) (hL : CbL) : CbN := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK 𝒪 r₀ θ hr hθ X₀ a₀ hX₀
  obtain ⟨c, hc⟩ := hG p l hpl ka K hK X₀ a₀ hX₀
  obtain ⟨A, hA⟩ := hL p l hpl ka K hK 𝒪 r₀ θ hr hθ
  refine ⟨A * c, ?_⟩
  intro X a V a' α hX hle hsep hgd hnn hV hKm i T o hOd
  obtain ⟨a'', X', kb, _, _, Z, g, hEx, hBg, hgen, hsum⟩ := hA X a V a' α hX hV hKm i T o hOd
  have ha'' : 1 ≤ a'' := hEx.2.1.2.2.1
  have hgb := geometricGaloisGroup_eq_of_toSubfield_eq p X X' a'' ha'' hEx.1
  have hnn' : GeometricProLKernelSet p l X₀ ⊆ (X'.G : Set (HE.GK K)) := by
    intro x hx
    have h1 : x ∈ X.G := hnn hx
    have h2 := hN p l hpl ka K hK X₀ a₀ hX₀ x hx
    have h3 : x ∈ GeometricGaloisSubgroup₃ p X := Subgroup.mem_inf.mpr ⟨h1, by simp only [mem_fixingSubgroup_iff, AlgEquiv.smul_def]; exact h2⟩
    rw [← hgb] at h3
    exact (Subgroup.mem_inf.mp h3).1
  have hkey := hc X' a'' kb Z g hEx.2.1 (le_trans hle (field_le_of_toSubfield_eq_constant_adjoin p X X' a'' hEx.1))
    (isSeparable_of_toSubfield_eq_constant_adjoin p X₀ X X' a'' ha'' hEx.1 hsep) (fun w => (hEx.2.2 w).trans (hgd w)) hnn' hBg hgen
  rw [hgb] at hkey
  have hq : ((g : ℚ) + Z.card) ≤ (c : ℚ) * ((GeometricGaloisSubgroup₃ p X).relIndex (GeometricGaloisSubgroup₃ p X₀) : ℚ) := by exact_mod_cast hkey
  have hA0 : (0 : ℚ) ≤ A := Nat.cast_nonneg A
  calc _ ≤ (A : ℚ) * ((g : ℚ) + Z.card) := hsum
    _ ≤ (A : ℚ) * ((c : ℚ) * ((GeometricGaloisSubgroup₃ p X).relIndex (GeometricGaloisSubgroup₃ p X₀) : ℚ)) := mul_le_mul_of_nonneg_left hq hA0
    _ = _ := by push_cast; ring

theorem nonOrdinaryThirdImplication_of_weilReciprocityImplication (hG : G1b) (hN : GeometricGaloisFixesConstants) (hL : WeilReciprocityImplication) : NonOrdinaryThirdImplication := fun h1 h2 h3 h4 h5 h6 h7 =>
  nmCbN_of hG hN (hL h1 h2 h3 h4 h5 h6 h7)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
