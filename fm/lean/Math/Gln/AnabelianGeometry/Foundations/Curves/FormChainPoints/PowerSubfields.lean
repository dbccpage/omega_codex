import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.ChainComparison
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.PowersSeparablyClosed

noncomputable section

open Classical Polynomial

namespace PadicSections.G.FrobeniusPowerFamilies

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.RationalPointsOfForm

theorem powerSubfield_antitone {k : Type} [Field k] (p : ℕ) (L : Subfield k) {i j : ℕ} (h : i ≤ j) :
    Lpw p j L ≤ Lpw p i L := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  refine Subfield.closure_le.2 ?_
  rintro x ⟨c, hc, rfl⟩
  exact Subfield.subset_closure ⟨c ^ p ^ s, L.pow_mem hc _, by rw [← pow_mul, ← pow_add, add_comm]⟩

def PowerSubfieldExtension {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ) (L : Subfield k) (i j : ℕ) (h : i ≤ j) :
    IntermediateField (Lpw p j L) Ω :=
  { (Lpw p i L).map (algebraMap k Ω) with
    algebraMap_mem' := fun x => ⟨(x : k), powerSubfield_antitone p L h x.2, rfl⟩ }

def FormDescentAtPlace {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ) (C : Cv k Ω) (L : Subfield k) (j : ℕ)
    (F₁ : Subfield C.F) (v : C.CurvePlace₂) : Prop :=
  (Cv.dn (Lpw p j L) C F₁ v).IsCurveModel ∧
    (∀ E : IntermediateField k Ω,
      (Cv.dn (Lpw p j L) C F₁ v).FunctionSubfieldOver (E.restrictScalars (Lpw p j L)) = C.FunctionSubfieldOver E ∧
      RationallySpannedDivisors (Cv.dn (Lpw p j L) C F₁ v) (E.restrictScalars (Lpw p j L)) = RationallySpannedDivisors C E ∧
      (∀ X ∈ B.DegreeZeroDivisors Ω C.F, (Cv.dn (Lpw p j L) C F₁ v).fl X ≤ E.restrictScalars (Lpw p j L) ↔ C.fl X ≤ E) ∧
      ∀ P : C.CurvePlace₂, ((Cv.dn (Lpw p j L) C F₁ v).ptF (E.restrictScalars (Lpw p j L)) P : Set Ω) = C.ptF E P ∧
        ((Cv.dn (Lpw p j L) C F₁ v).IsGenericPointOver (E.restrictScalars (Lpw p j L)) P ↔ C.IsGenericPointOver E P) ∧
        ((Cv.dn (Lpw p j L) C F₁ v).IsRationalPointOver (E.restrictScalars (Lpw p j L)) P ↔ C.IsRationalPointOver E P)) ∧
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      (Cv.dn (Lpw p j L) C F₁ v).IsCurveReductionAlong (k0 (Lpw p j L) k Ω) s u rd rp ↔ C.IsCurveReductionAlong (k0 k k Ω) s u rd rp

def Fam : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    2 ≤ C.g → ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L →
  ∀ F : ℕ → Subfield C.F, (∀ i, F (i + 1) ≤ F i) → (∀ i, IsFormOver₂ C (Lpw p i L) (F i)) →
    ∃ (s : ℕ) (𝓔 : Set C.Dv), 𝓔.Infinite ∧
      (∀ E ∈ 𝓔, 0 ≤ E ∧ (∀ V, E V ≤ (C.g : ℤ)) ∧ ∀ V ∈ E.support, C.IsRationalPointOver (k0 k k Ω) V) ∧
      ∀ E ∈ 𝓔, ∀ (i : ℕ) (v : C.CurvePlace₂), FormDescentAtPlace p C L (i + s) (F (i + s)) v →
        E ∈ RationallySpannedDivisors (Cv.dn (Lpw p (i + s) L) C (F (i + s)) v) (PowerSubfieldExtension p L i (i + s) (Nat.le_add_right i s))

def Loc : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    2 ≤ C.g → ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L →
  ∀ F : ℕ → Subfield C.F, (∀ i, F (i + 1) ≤ F i) → (∀ i, IsFormOver₂ C (Lpw p i L) (F i)) →
    ∃ c' : ℕ, ∀ (i j : ℕ) (h : i + c' ≤ j) (v : C.CurvePlace₂) (E : C.Dv), FormDescentAtPlace p C L j (F j) v → 0 ≤ E →
      (∀ V, E V ≤ (C.g : ℤ)) → E ∈ RationallySpannedDivisors (Cv.dn (Lpw p j L) C (F j) v) (PowerSubfieldExtension p L (i + c') j h) →
      ∀ V ∈ E.support, (Cv.dn (Lpw p j L) C (F j) v).IsRationalPointOver
        (PowerSubfieldExtension p L i j (le_trans (Nat.le_add_right i c') h)) V

end PadicSections.G.FrobeniusPowerFamilies
