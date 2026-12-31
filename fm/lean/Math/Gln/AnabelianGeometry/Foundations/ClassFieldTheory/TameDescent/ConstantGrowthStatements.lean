import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.Statements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def ExistsSepConstantExtension : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ f : ℕ, 0 < f →
    ∃ K1 : IntermediateField K (HE.Cl K), IsConstantExtensionOfDegree ka K1 f ∧ FiniteDimensional K K1 ∧
      Algebra.IsSeparable K K1 ∧
      ∃ (ka1 : Type) (_ : Field ka1) (_ : Finite ka1) (_ : CharP ka1 p) (_ : Algebra ka1 K1),
        B.IsFunField ka1 K1 ∧ Nat.card ka1 = Nat.card ka ^ f

def PlacesOverFinite₂ : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (K1 : IntermediateField K (HE.Cl K)), FiniteDimensional K K1 →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
  ∀ M : Finset (B.HPlace ka K), ∃ M1 : Finset (B.HPlace ka1 K1), ∀ w, w ∈ M1 ↔ ∃ v ∈ M, PlaceLiesOver₄ w v

def ExistsUniformizer : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
    ∃ pi : B.HPlace ka K → Kˣ, ∀ V, B.IsUnif V (pi V : K)

def ExistsLargeConstantExtension : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (n : ℕ), x0 ∉ M → x0.deg = 1 → 0 < n →
    ¬ p ∣ n →
    ∃ f : ℕ, 0 < f ∧ ∀ (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
    ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    Nat.card ka1 = Nat.card ka ^ f →
    ∀ M1 : Finset (B.HPlace ka1 K1), (∀ w, w ∈ M1 ↔ ∃ v ∈ M, PlaceLiesOver₄ w v) →
      HasEnoughConstants (ka := ka1) p M1 n

theorem cFDGrow_of (hC : ExistsSepConstantExtension) (hF : PlacesOverFinite₂) (hU : ExistsUniformizer) (hB : ExistsLargeConstantExtension)
    (hP : HeckeCharacterPullback) : TameCharacterPullbackConstExt := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi M x0 n hx0 hdeg hn hpn ch hch hT
  obtain ⟨f, hf, norms_le_uniformBound⟩ := hB p hp ka K hK M x0 n hx0 hdeg hn hpn
  obtain ⟨K1, hCE, hfd, hsep, ka1, _, _, _, _, hK1, hcard⟩ := hC p hp ka K hK f hf
  obtain ⟨M1, hM1⟩ := hF p hp ka K hK K1 hfd ka1 hK1 M
  obtain ⟨pi1, hpi1⟩ := hU p hp ka1 K1 hK1
  obtain ⟨ch1, hH1, hrel, hord, -⟩ :=
    hP l p hp hlp ka K hK pi hpi K1 hfd hsep ka1 hK1 pi1 hpi1 M M1 hM1 ch hch.1
  exact ⟨f, K1, hCE, hfd, ka1, inferInstance, inferInstance, inferInstance, inferInstance, hK1,
    hcard, pi1, hpi1, M1, hM1, norms_le_uniformBound K1 hCE hfd ka1 hK1 hcard M1 hM1, ch1, ⟨hH1, hord n hch.2⟩, hrel⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
