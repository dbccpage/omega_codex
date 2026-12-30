import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

def CharpolyRestrictionDivisibility : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (W : Type) [AddCommGroup W] [Module (ZMod l) W]
    (P : Module.End (ZMod l) W) (M0 MS : Submodule (ZMod l) W) (h0 : ∀ x ∈ M0, P x ∈ M0)
    (d₀ : ℕ) (bs : Module.Basis (Fin d₀) (ZMod l) M0), (∀ x ∈ M0, P x = 0 → x = 0) →
    ∀ (N : ℕ) (q : ZMod l), (∀ x ∈ MS, Polynomial.aeval P (X ^ N - Polynomial.C q ^ N) x ∈ M0) →
    ∀ (A E : (ZMod l)[X]) (d : ℕ), A = (LinearMap.toMatrix bs bs (P.restrict h0)).charpolyRev * E →
      E.reverse ∣ (X ^ N - 1) ^ d → A.natDegree ≤ d →
      (∀ x ∈ MS, Polynomial.aeval P (A.reverse * (X ^ N - Polynomial.C q ^ N)) x = 0) ∧
      ∀ B' : (ZMod l)[X], (∀ x ∈ M0, Polynomial.aeval P B' x = 0) →
        A.reverse ∣ (X * B' * (X ^ N - 1)) ^ d

def GaloisDatumDeterminantFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk K : Type) [Field kk] [Finite kk] [CharP kk p] [Field K] [Algebra kk K],
    B.IsFunField kk K → ∀ S : Set (ValuationSubring K), S.Finite → S.Nonempty →
      S ⊆ PlacesOverSubfield (K := K) kk → ∀ (om : TeichmullerMapData kk p) (n : ℕ), 1 ≤ n →
        ∀ b : K, b ≠ 0 → (∀ v ∈ PlacesOverSubfield (K := K) kk, v ∉ S → v.valuation b = 1) →
          (∃ v ∈ S, ¬ ∃ y : K, v.valuation b = v.valuation y ^ (Nat.card kk ^ n - 1)) →
          ∀ L : (PadicAlgCl p)[X], Belongs (K := K) kk om S (Nat.card kk ^ n) b L →
          ∀ hL : (L.coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)),
          ∀ (Om : Type) [Field Om] [Algebra K Om] (ep : Om → AlgebraicClosure kk) (y : Om)
            (ga : Om ≃ₐ[K] Om), CompatibleKummerGaloisData p kk K Om (Nat.card kk ^ n) b ep y ga →
          ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ∣ N → ∃ l₀ : ℕ, ∀ l : ℕ, l.Prime → l₀ ≤ l →
            l ≡ 1 [MOD (Nat.card kk ^ n - 1)] →
            ∀ (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)) →+* ZMod l),
            ∃ (M0 MS : Submodule (ZMod l) ((Om ≃ₐ[K] Om) → ZMod l))
              (h0 : ∀ x ∈ M0, TwistedConjugationOperator om io ep y ga x ∈ M0),
              (M0 : Set ((Om ≃ₐ[K] Om) → ZMod l)) = ContinuousModLCharacterSet om io ep y ∅ ∧
              (MS : Set ((Om ≃ₐ[K] Om) → ZMod l)) = ContinuousModLCharacterSet om io ep y S ∧
              (∀ x ∈ M0, TwistedConjugationOperator om io ep y ga x = 0 → x = 0) ∧
              (∀ x ∈ MS, Polynomial.aeval (TwistedConjugationOperator om io ep y ga)
                (X ^ N - Polynomial.C ((Nat.card kk ^ n : ℕ) : ZMod l) ^ N) x ∈ M0) ∧
              ∃ (d₀ : ℕ) (bs : Module.Basis (Fin d₀) (ZMod l) M0) (E : (ZMod l)[X]),
                ioP io L hL = (LinearMap.toMatrix bs bs ((TwistedConjugationOperator om io ep y ga).restrict h0)).charpolyRev * E ∧
                E.reverse ∣ (X ^ N - 1) ^ L.natDegree

theorem side_of (hg : GaloisDatumDeterminantFormula) (hl : CharpolyRestrictionDivisibility) : RamifiedSUnitLPolynomialModPrime := by
  intro p _ kk K _ _ _ _ _ hK S hSf hSn hSP om n hn b hb hbS hram L hBL hL Om _ _ ep y ga hG
  obtain ⟨N₀, hN₀, hN⟩ := hg p kk K hK S hSf hSn hSP om n hn b hb hbS hram L hBL hL Om ep y ga hG
  refine ⟨N₀, hN₀, fun N hN' => ?_⟩
  obtain ⟨l₀, hl₀⟩ := hN N hN'
  refine ⟨l₀, fun l hlp hll hl1 io => ?_⟩
  haveI : Fact l.Prime := ⟨hlp⟩
  obtain ⟨M0, MS, h0, hM0, hMS, hinj, hres, d₀, bs, E, hE, hEd⟩ := hl₀ l hlp hll hl1 io
  have hdeg : (ioP io L hL).natDegree ≤ L.natDegree := by
    unfold ioP
    exact (Polynomial.natDegree_map_le).trans (by rw [Polynomial.natDegree_toSubring])
  obtain ⟨ha, hb'⟩ := hl l _ (TwistedConjugationOperator om io ep y ga) M0 MS h0 d₀ bs hinj N _ hres _ E L.natDegree hE hEd hdeg
  refine ⟨fun ka hka => ?_, fun B' hB' => hb' B' fun x hx => hB' x ?_⟩
  · exact ha ka (by rw [← SetLike.mem_coe, hMS]; exact hka)
  · rw [← SetLike.mem_coe, hM0] at hx; exact hx

end LFunctionModPrime
end G
end PadicSections
