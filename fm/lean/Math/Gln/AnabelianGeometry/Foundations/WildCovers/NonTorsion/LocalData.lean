import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.IntegralPrimitiveStatement
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.Statements
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.DiscreteValuationStatements
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.ValuationRingStatements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.NoTorsionStatement

universe u w

namespace PadicSections
namespace Y

structure S8Ring where
  O : Type u
  [cr : CommRing O]
  [dom : IsDomain O]
  [vr : ValuationRing O]
  [cz : CharZero O]

attribute [instance] S8Ring.cr S8Ring.dom S8Ring.vr S8Ring.cz

def S8Local (O : Type u) [CommRing O] : Prop :=
  ∃ (π ε w₁ eζ : O) (n N : ℕ) (e h K ep : PowerSeries O),
    ¬ IsUnit π ∧ IsAdicComplete (Ideal.span {π}) O ∧ ε * ε = 1 ∧ 1 ≤ n ∧
    (n : O) ∈ Ideal.span {π} ∧ (∃ k : ℕ, π ^ k ∈ Ideal.span {(n : O)}) ∧ w₁ ∈ Ideal.span {π} ∧ (1 + w₁) ^ n = 1 ∧
    (1 + PowerSeries.X) * PowerSeries.derivative (R := O) e = ε • e ∧ PowerSeries.constantCoeff e = 1 ∧
    IsAdicSeriesValue π e w₁ eζ ∧ eζ ≠ 1 ∧ IsUnit (PowerSeries.constantCoeff h) ∧ 1 ≤ N ∧
    K = (PowerSeries.X - PowerSeries.C w₁) ^ N * ep ∧
    (∀ i : ℕ, PowerSeries.coeff i (K - PowerSeries.X ^ N) ∈ Ideal.span {π}) ∧
    (∀ a : ℕ, 1 ≤ a → PowerSeries.coeff (a * N - 1) ((K - PowerSeries.X ^ N) ^ a *
      (e * h.subst ((1 + PowerSeries.X) ^ n - 1) *
        ((n : PowerSeries O) * (1 + PowerSeries.X) ^ (n - 1)))) = 0)

def PrincipalMultipleLocalData (K' FZ FY : Type u) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ]
    [Algebra K' FY] [Algebra FZ FY] (τ' : B.ConstantPreservingAut₃ K' FY) (zs : B.HPlace K' FZ) : Prop :=
  ∀ Q : B.HPlace K' FY, Q.1.comap (algebraMap FZ FY) = zs.1 →
    ∀ n : ℕ, 1 ≤ n →
      n • (Finsupp.single (B.HPlace.push τ' Q) (1 : ℤ) - Finsupp.single Q 1) ∈ B.Prin K' FY →
      ∃ R : S8Ring.{w}, S8Local R.O

theorem not_localData_of_formalResidueVanishing (hP : IntegralPrimitiveExists.{u}) (hV : DiscPrimitiveValues.{u}) (hW : FormalResidueVanishing.{u})
    (hC : AdicCompleteOfPowMem.{u}) (hS : ConstantCoeffSubst.{u}) (hA : UnitCongruenceContradiction.{u}) (R : S8Ring.{u}) :
    ¬ S8Local R.O := by
  rintro ⟨π, ε, w₁, eζ, n, N, e, h, K, ep, hπ, hcpl, hε, hn1, hnπ, hπn, hw, hwn, he', he0, heζ,
    heζ1, hh0, hN, hK, hKπ, hres⟩
  have hε0 : ε ≠ 0 := by
    rintro rfl
    simp at hε
  have hn0 : (n : R.O) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : ε * (n : R.O) ≠ 0 := mul_ne_zero hε0 hn0
  have hcπ : ε * (n : R.O) ∈ Ideal.span {π} := Ideal.mul_mem_left _ _ hnπ
  have hcc : IsAdicComplete (Ideal.span {ε * (n : R.O)}) R.O := by
    refine hC R.O π _ hcpl hcπ ?_
    obtain ⟨k, hk⟩ := hπn
    refine ⟨k, ?_⟩
    have hsp : Ideal.span {ε * (n : R.O)} = Ideal.span {(n : R.O)} := by
      rw [Ideal.span_singleton_eq_span_singleton]
      exact ⟨⟨ε, ε, hε, hε⟩, by
        show ε * (n : R.O) * ε = n
        rw [mul_comm, ← mul_assoc, hε, one_mul]⟩
    rw [hsp]
    exact hk
  obtain ⟨H, hH, hH0⟩ := hP R.O (ε * (n : R.O)) hcc h
  have hv := hV R.O π ε w₁ eζ n e H h hε he' he0 hH
  obtain ⟨hder, hval⟩ := hv
  have hv2 := hval hcpl hw hwn heζ
  have hz := hW R.O π w₁ hcpl hw _ _ K ep N hder hK hKπ hres _ hv2
  have hS0 : PowerSeries.constantCoeff ((1 + PowerSeries.X : PowerSeries R.O) ^ n - 1) = 0 := by
    simp
  rw [map_mul, he0, one_mul, hS R.O H _ hS0] at hz
  exact hA R.O π (ε * (n : R.O)) _ _ eζ N hπ hN hc0 hcπ hh0 hH0 heζ1 hz

theorem nonTorsion_of_localData_of_formalResidue (K' FZ FY : Type u) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ]
    [Algebra K' FY] [Algebra FZ FY] (τ' : B.ConstantPreservingAut₃ K' FY) (zs : B.HPlace K' FZ)
    (hG : PrincipalMultipleLocalData.{u, w} K' FZ FY τ' zs) (hP : IntegralPrimitiveExists.{w}) (hV : DiscPrimitiveValues.{w})
    (hW : FormalResidueVanishing.{w}) (hC : AdicCompleteOfPowMem.{w}) (hS : ConstantCoeffSubst.{w})
    (hA : UnitCongruenceContradiction.{w}) : B.LemmaB K' FZ FY τ' zs := by
  intro Q hQ n hn hmem
  obtain ⟨R, hR⟩ := hG Q hQ n hn hmem
  exact not_localData_of_formalResidueVanishing hP hV hW hC hS hA R hR

end Y
end PadicSections
