import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.MonicPolynomial
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def SpecialFibreParamValues : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (m : Polynomial b.O), m.Monic → 0 < m.natDegree → ∀ w : M.SpecialFibrePlace,
  (M.red w.1 M.t ∈ w.2.1 → ∃ c, Val w.2 (M.red w.1 M.t) c) ∧ (M.red w.1 M.t ∉ w.2.1 → M.red w.1 (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹ ∈ w.2.1) ∧
    ∀ c, Val w.2 (M.red w.1 M.t) c → (M.red w.1 (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹ ∈ w.2.1 ↔ (m.map b.r).eval c ≠ 0)
def FiniteSpecialFibreValues : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (S : Set κ), S.Finite →
  {w : M.SpecialFibrePlace | M.red w.1 M.t ∉ w.2.1 ∨ ∃ c ∈ S, Val w.2 (M.red w.1 M.t) c}.Finite
def MonicKillingOffResidueConjugates : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ : Type) [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (A B : Set κ), PadicSections.V.IsAlgebraicOverFiniteField κ → (∀ c ∈ k.1, c ∈ b.j.range) → A.Finite → B.Finite →
  ({x : κ | ∃ c ∈ B, ∀ p : Polynomial b.O, p.Monic → (∀ n, b.j (p.coeff n : Ω) ∈ k.1) → (p.map b.r).eval c = 0 → (p.map b.r).eval x = 0}).Finite ∧ (Disjoint A {x : κ | ∃ c ∈ B, ∀ p : Polynomial b.O, p.Monic → (∀ n, b.j (p.coeff n : Ω) ∈ k.1) → (p.map b.r).eval c = 0 → (p.map b.r).eval x = 0} → ∃ m : Polynomial b.O, m.Monic ∧ 0 < m.natDegree ∧ (∀ n, b.j (m.coeff n : Ω) ∈ k.1) ∧
    (∀ x ∈ A, (m.map b.r).eval x = 0) ∧ ∀ c ∈ B, (m.map b.r).eval c ≠ 0)
theorem existsMonicChartPolynomial_of (h0 : M0) (hE : SpecialFibreParamValues) (hP : FiniteSpecialFibreValues) (hF : MonicKillingOffResidueConjugates) : ExistsMonicChartPolynomial := by
  intro l _ Ω κ F _ _ _ _ b k τ M T hA hT
  let v : M.SpecialFibrePlace → κ := fun w => if h : ∃ c, Val w.2 (M.red w.1 M.t) c then h.choose else 0
  have hv : ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∈ w.2.1 → Val w.2 (M.red w.1 M.t) (v w) := by
    intro w hw
    have h1 : ∃ c, Val w.2 (M.red w.1 M.t) c :=
      (hE l Ω κ F b M Polynomial.X Polynomial.monic_X (by simp) w).1 hw
    have e : v w = h1.choose := dif_pos h1
    rw [e]
    exact h1.choose_spec
  have hbar : PadicSections.V.IsAlgebraicOverFiniteField κ := ((h0 l Ω F).2 κ b).2.1
  have hk : ∀ c ∈ k.1, c ∈ b.j.range := hA.ff.2.2
  let B : Set κ := v '' {w | w ∈ T ∧ M.red w.1 M.t ∈ w.2.1}
  have hBf : B.Finite := (hT.subset (fun w hw => hw.1)).image v
  have hSf := (hF l Ω κ b k ∅ B hbar hk Set.finite_empty hBf).1
  refine ⟨{w | M.red w.1 M.t ∉ w.2.1 ∨ ∃ c ∈ {x : κ | ∃ c ∈ B, ∀ p : Polynomial b.O, p.Monic → (∀ n, b.j (p.coeff n : Ω) ∈ k.1) → (p.map b.r).eval c = 0 → (p.map b.r).eval x = 0}, Val w.2 (M.red w.1 M.t) c}, hP l Ω κ F b M _ hSf, ?_⟩
  intro T' hT'f hdis
  have hnp : ∀ w ∈ T', M.red w.1 M.t ∈ w.2.1 := by
    intro w hw
    by_contra h
    exact Set.disjoint_left.mp hdis (Or.inl h) hw
  have hAS : Disjoint (v '' T') {x : κ | ∃ c ∈ B, ∀ p : Polynomial b.O, p.Monic → (∀ n, b.j (p.coeff n : Ω) ∈ k.1) → (p.map b.r).eval c = 0 → (p.map b.r).eval x = 0} := by
    rw [Set.disjoint_left]
    rintro x ⟨w, hw, rfl⟩ hx
    exact Set.disjoint_left.mp hdis (Or.inr ⟨v w, hx, hv w (hnp w hw)⟩) hw
  obtain ⟨m, hmon, hdeg, hco, hA0, hB0⟩ := (hF l Ω κ b k (v '' T') B hbar hk (hT'f.image v) hBf).2 hAS
  refine ⟨m, hmon, hdeg, hco, ?_, ?_⟩
  · intro w hw
    have E := hE l Ω κ F b M m hmon hdeg w
    by_cases hp : M.red w.1 M.t ∈ w.2.1
    · exact (E.2.2 (v w) (hv w hp)).2 (hB0 _ ⟨w, ⟨hw, hp⟩, rfl⟩)
    · exact E.2.1 hp
  · intro w hw
    have E := hE l Ω κ F b M m hmon hdeg w
    rw [E.2.2 (v w) (hv w (hnp w hw))]
    exact not_not.mpr (hA0 _ ⟨w, hw, rfl⟩)
theorem px_of_specialFibreParamValues (hSR : SR) (h5 : M5) (h0 : M0) (h8 : M8) (h3 : U3) (h6 : M6) (hE : SpecialFibreParamValues) (hP : FiniteSpecialFibreValues) (hF : MonicKillingOffResidueConjugates) (hR : ChartsReadGeneratorsInto) : GoodChartStatement :=
  px_of_existsMonicChartPolynomial hSR h5 h0 h8 h3 h6 (existsMonicChartPolynomial_of h0 hE hP hF) hR
end PadicSections.G.LocalCurveModels
