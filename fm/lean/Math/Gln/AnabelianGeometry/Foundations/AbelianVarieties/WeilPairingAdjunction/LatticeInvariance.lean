import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem divisorRelation_nsmul (hKtc : Ktc) (hKtf : Ktf) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hπ : Mor k C T π)
    (a : T.M) (D : C.Dv) (hK : HasThetaPullbackDatum C T π a D) : ∀ n : ℕ, HasThetaPullbackDatum C T π (n • a) (n • D) := by
  intro n
  induction n with
  | zero =>
    simp only [zero_smul]
    exact hKtf p K k Ω hp hU C hC h T hT π hπ 0 (Or.inl T.Λ.zero_mem)
  | succ n ih =>
    obtain ⟨e, c, hc⟩ := hK
    obtain ⟨e', c', hc'⟩ := ih
    obtain ⟨e'', hc''⟩ := hKtc p K k Ω hp hU C hC h T hT π hπ _ _ _ _ e' e c' c hc' hc
    rw [succ_nsmul, succ_nsmul]
    exact ⟨e'', _, hc''⟩

theorem mem_torsion_of_mem_lattice (T : ThetaVarietyData K Ω) (n : ℕ) (X : T.M) (hX : X ∈ T.Λ) : X ∈ T.TorsionPreimageSubgroup n :=
  T.Λ.nsmul_mem hX n

theorem weilPairing_eq_of_sub_mem_lattice (hS2 : S2) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) (n : ℕ) (hn : ¬ p ∣ n) (X Y Z : T.M) (hY : Y ∈ T.TorsionPreimageSubgroup n) (hZ : Z ∈ T.TorsionPreimageSubgroup n)
    (hXY : X - Y ∈ T.Λ) : T.ee n X Z = T.ee n Y Z := by
  obtain ⟨h1, h2, -⟩ := hS2 p K k Ω hp hU h T hT n hn
  have hl := mem_torsion_of_mem_lattice T n _ hXY
  have e : X = Y + (X - Y) := by abel
  rw [e, (h1 Y (X - Y) Z hY hl hZ).1, (h2 Z (X - Y) hZ hXY).2, mul_one]

end PadicSections.G.Mv
