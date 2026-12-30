import Gln.AnabelianGeometry.Foundations.Statements.Tripod.SmallImage

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
namespace UnitRootSeriesOnCovers

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def IsUnitRootKummerElement₂ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (X : Cv K) (a : ℕ) (t : HE.GK K → EllAdicAlgClosure l) (α : HE.Cl K) : Prop := 1 ≤ a ∧ α ≠ 0 ∧ α ^ (p ^ a - 1) ∈ SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a ∧
  {v : ValuationSubring X.F | ∃ w g n, w.comap (algebraMap X.F (HE.Cl K)) = v ∧ Gd X.F X.S w ∧ g ∈ X.G ∧ HE.Fr p g w n ∧ 𝒪.valuation (t g) ≠ 1}.Finite ∧
  ∃ j m : ℕ, Nat.Coprime m l ∧ ∀ w g (n : ℕ) (x : 𝒪), Gd X.F X.S w → g ∈ X.G → HE.Fr p g w (a * n) → (x : EllAdicAlgClosure l) = t g → IsUnit x → 
    (((r₀ x : kF (K := K) p) : HE.Cl K) * g α) ^ l ^ j = α ^ l ^ j ∧ g α ^ m = α ^ m
end

def KummerElementStatement : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (X Z : Cv K) a a' t α α', FiniteDimensional K Z.F → Z.S.Finite → X.F ≤ Z.F →
  (∀ w, Gd Z.F Z.S w → Gd X.F X.S w) → IsUnitRootKummerElement₂ p l 𝒪 r₀ X a t α → (a ∣ a' → 1 ≤ a' → IsUnitRootKummerElement₂ p l 𝒪 r₀ Z a' t α) ∧
    (IsUnitRootKummerElement₂ p l 𝒪 r₀ Z a' t α' → α / α' ∈ SubfieldWithFiniteConstants p (Z.F : Set (HE.Cl K)) (a * a'))

theorem kummerElement_congr {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {𝒪 : ValuationSubring (EllAdicAlgClosure l)} {r₀ : 𝒪 →+* kF (K := K) p} {X : Cv K} {a : ℕ}
    {t t' : HE.GK K → EllAdicAlgClosure l} {α : HE.Cl K} (h : IsUnitRootKummerElement₂ p l 𝒪 r₀ X a t α) (ht : ∀ g ∈ X.G, t g = t' g) : IsUnitRootKummerElement₂ p l 𝒪 r₀ X a t' α := by
  obtain ⟨h1, h2, h3, h4, j, m, hm, h5⟩ := h
  refine ⟨h1, h2, h3, h4.subset ?_, j, m, hm, ?_⟩
  · rintro v ⟨w, g, n, hw, hgd, hg, hfr, hv⟩
    exact ⟨w, g, n, hw, hgd, hg, hfr, by rwa [ht g hg]⟩
  · intro w g n x hgd hg hfr hx hu
    exact h5 w g n x hgd hg hfr (by rw [hx, ht g hg]) hu

end UnitRootSeriesOnCovers
end AffineCurveCorrespondences
end G
end PadicSections
