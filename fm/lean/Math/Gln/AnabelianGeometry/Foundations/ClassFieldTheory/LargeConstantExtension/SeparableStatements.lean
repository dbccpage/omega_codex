import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.SeparableGrowth
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LargeConstantExtension.Statements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def SepConstExtPlacesOverDegreeOne : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)),
    ∃ f0 : ℕ, 0 < f0 ∧ ∀ f : ℕ, 0 < f → f0 ∣ f →
    ∀ (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
    Algebra.IsSeparable K K1 →
    ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    Nat.card ka1 = Nat.card ka ^ f →
    ∀ (w : B.HPlace ka1 K1) (v : B.HPlace ka K), v ∈ M → PlaceLiesOver₄ w v → w.deg = 1

def SepConstExtExistsDegreeOnePlace : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (x0 : B.HPlace ka K), x0.deg = 1 → ∀ f : ℕ, 0 < f →
    ∀ (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
    Algebra.IsSeparable K K1 →
    ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    Nat.card ka1 = Nat.card ka ^ f →
    ∃ w : B.HPlace ka1 K1, PlaceLiesOver₄ w x0 ∧ w.deg = 1

def SepConstExtPlacesCongrModMultiple : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)) (n : ℕ), 0 < n → ¬ p ∣ n →
    ∃ f0 : ℕ, 0 < f0 ∧ ∀ f : ℕ, 0 < f → f0 ∣ f →
    ∀ (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
    Algebra.IsSeparable K K1 →
    ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    Nat.card ka1 = Nat.card ka ^ f →
    ∀ (P P' : B.HPlace ka1 K1) (v v' : B.HPlace ka K), v ∈ M → v' ∈ M → PlaceLiesOver₄ P v →
      PlaceLiesOver₄ P' v' → ∃ (D Da : B.HDiv ka1 K1) (a : K1), a ≠ 0 ∧ B.IsDivOf ka1 K1 a Da ∧
        Finsupp.single P 1 - Finsupp.single P' 1 = (n : ℤ) • D + Da

theorem cFDBigSL_of (hD : SepConstExtPlacesOverDegreeOne) (hX : SepConstExtExistsDegreeOnePlace) (hR : SepConstExtPlacesCongrModMultiple) : ExistsLargeSepConstantExtension := by
  intro p hp ka K _ _ _ _ _ hK M x0 n hx0 hdeg hn hpn
  obtain ⟨fD, hfD, hDeg⟩ := hD p hp ka K hK M
  obtain ⟨fR, hfR, hRel⟩ := hR p hp ka K hK M n hn hpn
  have htot : 0 < n.totient := Nat.totient_pos.2 hn
  refine ⟨n.totient * (fD * fR), by positivity, ?_⟩
  intro K1 hCE hfd hsep ka1 _ _ _ _ hK1 hcard M1 hM1
  have hf : 0 < n.totient * (fD * fR) := by positivity
  refine ⟨hn, hpn, ?_, ?_, ?_, ?_⟩
  · rw [hcard]; exact dvd_card_pow_totient_mul_sub_one p hp ka n hn hpn (fD * fR)
  · intro P hP
    obtain ⟨v, hv, hPv⟩ := (hM1 P).1 hP
    exact hDeg _ hf (Dvd.dvd.mul_left (dvd_mul_right fD fR) _) K1 hCE hfd hsep ka1 hK1 hcard P v
      hv hPv
  · intro P hP P' hP'
    obtain ⟨v, hv, hPv⟩ := (hM1 P).1 hP
    obtain ⟨v', hv', hPv'⟩ := (hM1 P').1 hP'
    exact hRel _ hf (Dvd.dvd.mul_left (dvd_mul_left fR fD) _) K1 hCE hfd hsep ka1 hK1 hcard P P'
      v v' hv hv' hPv hPv'
  · obtain ⟨w, hw, hwd⟩ := hX p hp ka K hK x0 hdeg _ hf K1 hCE hfd hsep ka1 hK1 hcard
    refine ⟨w, fun hwM => ?_, hwd⟩
    obtain ⟨v, hv, hwv⟩ := (hM1 w).1 hwM
    have : v = x0 := Subtype.ext (hwv.symm.trans hw)
    exact hx0 (this ▸ hv)

end FunctionFieldLFunctionRoots
end G
end PadicSections
