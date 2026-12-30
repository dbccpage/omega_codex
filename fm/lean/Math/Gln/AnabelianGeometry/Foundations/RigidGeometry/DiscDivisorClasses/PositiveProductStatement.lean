import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.DecompositionAlgebraicity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.OneUnits
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def PositiveProductDecomposition : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → ∀ ex : F →+* K, (∀ a, C.co (ex a) = X.e a) →
        ∀ (n : DiscPoint b r →₀ ℕ) (x y : K), x ∈ C.A → y ∈ C.B → U1 x → U1 y → n.prod (fun p e => C.pt p.1.1 (b.j p.1.2) ^ e) = x * y →
          ∃ a : F, a ≠ 0 ∧ ∃ y' : K, ex a ∈ C.A ∧ y' ∈ C.B ∧ U1 (ex a) ∧ U1 y' ∧ n.prod (fun p e => C.pt p.1.1 (b.j p.1.2) ^ e) = ex a * y'
def PositiveComplementExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → ∀ ex : F →+* K, (∀ a, C.co (ex a) = X.e a) →
        ∀ (n : DiscPoint b r →₀ ℕ), ∃ (n' : DiscPoint b r →₀ ℕ) (x y : K), x ∈ C.A ∧ y ∈ C.B ∧ U1 x ∧ U1 y ∧
          (n + n').prod (fun p e => C.pt p.1.1 (b.j p.1.2) ^ e) = x * y
namespace PositiveProductStatement
private def sup {l : ℕ} [Fact l.Prime] (a c : FinitePadicSubfield l) : FinitePadicSubfield l :=
  ⟨a.1 ⊔ c.1, by have := a.2; have := c.2; infer_instance⟩
end PositiveProductStatement
theorem decompositionFromFunction_isAwayFromConstantTerms : N1 → PositiveProductDecomposition → PositiveComplementExists → DecompositionFromFunction := by
  intro hN hP hC' l _ Ω κ F _ _ _ _ b M k τ hA hG
  obtain ⟨k1, h1⟩ := hP l Ω κ F b M k τ hA hG
  obtain ⟨k2, h2⟩ := hC' l Ω κ F b M k τ hA hG
  refine ⟨PositiveProductStatement.sup k1 k2, fun k' hk r X Q hQ D fn hD K _ C hC ex hex m x y hxA hyB hx1 hy1 heq => ?_⟩
  have e1 : k1.1 ≤ k'.1 := le_trans le_sup_left hk
  have e2 : k2.1 ≤ k'.1 := le_trans le_sup_right hk
  let pt : DiscPoint b r → K := fun p => C.pt p.1.1 (b.j p.1.2)
  let mp : DiscPoint b r →₀ ℕ := Finsupp.mapRange Int.toNat Int.toNat_zero m
  let mn : DiscPoint b r →₀ ℕ := Finsupp.mapRange (fun n : ℤ => (-n).toNat) (by simp) m
  have hmp : (m.prod fun p n => pt p ^ n.toNat) = mp.prod fun p e => pt p ^ e :=
    (Finsupp.prod_mapRange_index (fun _ => pow_zero _)).symm
  have hmn : (m.prod fun p n => pt p ^ (-n).toNat) = mn.prod fun p e => pt p ^ e :=
    (Finsupp.prod_mapRange_index (fun _ => pow_zero _)).symm
  have hadd : ∀ u v : DiscPoint b r →₀ ℕ, ((u + v).prod fun p e => pt p ^ e) = (u.prod fun p e => pt p ^ e) * (v.prod fun p e => pt p ^ e) :=
    fun u v => Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  obtain ⟨n', x2, y2, hx2A, hy2B, hx21, hy21, h2e⟩ := h2 k' e2 r X Q hQ D fn hD K C hC ex hex mn
  have hpos : ((mp + n').prod fun p e => pt p ^ e) = (x * x2) * (y * y2) := by
    rw [hadd, ← hmp]
    have heq' : (m.prod fun p n => pt p ^ n.toNat) = x * y * (mn.prod fun p e => pt p ^ e) := by
      rw [← hmn]; exact heq
    rw [heq', mul_assoc, ← hadd]
    change x * y * ((mn + n').prod fun p e => C.pt p.1.1 (b.j p.1.2) ^ e) = _
    rw [h2e]; ring
  obtain ⟨a1, ha1, y1, ha1A, hy1B, ha11, hy11, h1e⟩ := h1 k' e1 r X Q hQ D fn hD K C hC ex hex (mp + n') (x * x2) (y * y2)
    (C.A.mul_mem hxA hx2A) (C.B.mul_mem hyB hy2B) (OneUnitCoefficients.isOneUnit_mul C.toCe hx1 hx21) (OneUnitCoefficients.isOneUnit_mul C.toCe hy1 hy21) hpos
  obtain ⟨a2, ha2, y3, ha2A, hy3B, ha21, hy31, h3e⟩ := h1 k' e1 r X Q hQ D fn hD K C hC ex hex (mn + n') x2 y2
    hx2A hy2B hx21 hy21 h2e
  obtain ⟨v2, -, hv2, hv2A, -⟩ := (hN K C.toCe).1 (ex a2) ha21
  obtain ⟨v3, hv3n, hv3, -, hv3B⟩ := (hN K C.toCe).1 y3 hy31
  have hia : ex a2⁻¹ = v2 := by
    have h1' : ex a2 * ex a2⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha2, map_one]
    calc ex a2⁻¹ = ex a2⁻¹ * (ex a2 * v2) := by rw [hv2, mul_one]
    _ = (ex a2 * ex a2⁻¹) * v2 := by ring
    _ = v2 := by rw [h1', one_mul]
  have hv3u : U1 v3 := by
    have := OneUnitCoefficients.isOneUnit_inv C.toCe (OneUnitPointFactor.u1unit C.toCe y3 hy31).unit (by rw [IsUnit.unit_spec]; exact hy31)
    have e : (((OneUnitPointFactor.u1unit C.toCe y3 hy31).unit⁻¹ : Kˣ) : K) = v3 :=
      Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact hv3)
    rwa [e] at this
  have hv2u : U1 v2 := by
    have := OneUnitCoefficients.isOneUnit_inv C.toCe (OneUnitPointFactor.u1unit C.toCe _ ha21).unit (by rw [IsUnit.unit_spec]; exact ha21)
    have e : (((OneUnitPointFactor.u1unit C.toCe _ ha21).unit⁻¹ : Kˣ) : K) = v2 :=
      Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact hv2)
    rwa [e] at this
  refine ⟨a1 * a2⁻¹, mul_ne_zero ha1 (inv_ne_zero ha2), y1 * v3, ?_, C.B.mul_mem hy1B (hv3B hy3B), ?_,
    OneUnitCoefficients.isOneUnit_mul C.toCe hy11 hv3u, ?_⟩
  · rw [map_mul, hia]; exact C.A.mul_mem ha1A (hv2A ha2A)
  · rw [map_mul, hia]; exact OneUnitCoefficients.isOneUnit_mul C.toCe ha11 hv2u
  ·
    have hA1 : (m.prod fun p n => pt p ^ n.toNat) * (n'.prod fun p e => pt p ^ e) = ex a1 * y1 := by
      rw [hmp, ← hadd]; exact h1e
    have hA2 : (m.prod fun p n => pt p ^ (-n).toNat) * (n'.prod fun p e => pt p ^ e) = ex a2 * y3 := by
      rw [hmn, ← hadd]; exact h3e
    have hNu : IsUnit (n'.prod fun p e => pt p ^ e) := by
      simp only [Finsupp.prod]
      refine Finset.induction_on n'.support (by simp) (fun i s hi ih => ?_)
      rw [Finset.prod_insert hi]
      exact ((OneUnitPointFactor.u1unit C.toCe _ (OneUnitPointFactor.isOneUnit_discPoint C i.1.1 (b.j i.1.2) i.2)).pow _).mul ih
    rw [map_mul, hia]
    apply hNu.mul_right_cancel
    show (m.prod fun p n => pt p ^ n.toNat) * _ = _
    rw [hA1]
    calc ex a1 * y1 = ex a1 * y1 * ((ex a2 * v2) * (y3 * v3)) := by rw [hv2, hv3]; ring
    _ = ex a1 * v2 * (y1 * v3) * (ex a2 * y3) := by ring
    _ = _ := by rw [← hA2]; ring
end PadicSections.G.LocalCurveModels
