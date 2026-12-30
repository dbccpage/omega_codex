import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismConstruction.ChartData

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section B

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem section_galois_smul_ne_zero (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} (hn : 2 ≤ n) {f : T.M → Ω}
    (hf : f ∈ T.Sec L n 0) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ L, σ c = c) {X : T.M} (hX : f X ≠ 0) :
    f (σ • X) ≠ 0 := by
  obtain ⟨B, hB, hsum, hne⟩ := (hS0a p K k Ω hp hU h T hT L hL).2.2.2 n 0 {X} hn (fun τ _ => smul_zero τ)
  have hD : T.ThetaTranslateProduct B X ≠ 0 := hne X (Finset.mem_singleton_self X)
  have hR := (hf B hB hsum).1 X hD
  obtain ⟨Q, -, hQ⟩ := (hT.o4 σ).2.2
  have hDσ : T.ThetaTranslateProduct B (σ • X) ≠ 0 := by
    unfold ThetaVarietyData.ThetaTranslateProduct at hD ⊢
    rw [Finset.prod_ne_zero_iff] at hD ⊢
    intro i hi
    have e : σ • X + B i = σ • (X + B i) := by rw [smul_add, hB i σ hσ]
    rw [e, hQ]
    exact mul_ne_zero (Units.ne_zero _) ((map_ne_zero σ).2 (hD i hi))
  have e2 : f (σ • X) / T.ThetaTranslateProduct B (σ • X) = σ (f X / T.ThetaTranslateProduct B X) := hR.2.2 σ hσ
  have hg : f X / T.ThetaTranslateProduct B X ≠ 0 := div_ne_zero hX hD
  intro h0
  have : f (σ • X) / T.ThetaTranslateProduct B (σ • X) = 0 := by rw [h0, zero_div]
  rw [e2] at this
  exact hg ((map_eq_zero σ).1 this)

theorem section_add_lattice_ne_zero (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} (hn : 2 ≤ n) {f : T.M → Ω}
    (hf : f ∈ T.Sec L n 0) {X l : T.M} (hl : l ∈ T.Λ) (hX : f X ≠ 0) : f (X + l) ≠ 0 := by
  obtain ⟨B, hB, hsum, hne⟩ := (hS0a p K k Ω hp hU h T hT L hL).2.2.2 n 0 {X} hn (fun τ _ => smul_zero τ)
  have hD : T.ThetaTranslateProduct B X ≠ 0 := hne X (Finset.mem_singleton_self X)
  have hR := (hf B hB hsum).1 X hD
  have hDl : T.ThetaTranslateProduct B (X + l) ≠ 0 := by
    unfold ThetaVarietyData.ThetaTranslateProduct at hD ⊢
    rw [Finset.prod_ne_zero_iff] at hD ⊢
    intro i hi
    have e : X + l + B i = X + B i + ((⟨l, hl⟩ : T.Λ) : T.M) := by simp only; abel
    rw [e, hT.o1]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) (hD i hi)
  have e2 : f (X + l) / T.ThetaTranslateProduct B (X + l) = f X / T.ThetaTranslateProduct B X := hR.2.1 l hl
  have hg : f X / T.ThetaTranslateProduct B X ≠ 0 := div_ne_zero hX hD
  intro h0
  apply hg
  rw [← e2, h0, zero_div]

end B

end PadicSections.G.Mv
