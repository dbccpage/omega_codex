import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.FixedPoints
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem sub_mem_lattice_of_cubicTheta_proportional (hIp : TensorSubspaceFirstProperty) (hS0a : S0a) (hC0 : C0) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {b₀ : T.M} (hb : T.IsFixedOverSubfield (k0 K k Ω) b₀)
    {Y Y' : T.M} {a : Ω} (ha : a ≠ 0)
    (hrel : ∀ B : Fin 3 → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) → ∑ i, B i = 3 • b₀ →
      T.ThetaTranslateProduct B Y' = a * T.ThetaTranslateProduct B Y) : Y' - Y ∈ T.Λ := by
  obtain ⟨𝔅, h𝔅, hI⟩ := hIp p K k Ω hp hU h T hT
  obtain ⟨-, hcl2, hcl3, -⟩ := hC0 p K k Ω hp hU
  have join : ∀ L₁ L₂ : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L₁ → IsAlgClosedFiniteTrdeg L₂ →
      ∃ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L ∧ L₁ ≤ L ∧ L₂ ≤ L := by
    intro L₁ L₂ h₁ h₂
    obtain ⟨L, hL, hle, -⟩ := hcl3 L₁ L₂ h₁.2 h₂.2
    exact ⟨L, hL, le_trans le_sup_left hle, le_trans le_sup_right hle⟩
  apply hT.o9
  intro Z
  obtain ⟨L₁, h₁, hY⟩ := hT.o5h Y
  obtain ⟨L₂, h₂, hY'⟩ := hT.o5h Y'
  obtain ⟨L₃, h₃, hZ⟩ := hT.o5h Z
  obtain ⟨L₄, h₄, h14, h24⟩ := join L₁ L₂ h₁ h₂
  obtain ⟨L, hL, h4L, h3L⟩ := join L₄ L₃ h₄ h₃
  have hYL : T.IsFixedOverSubfield L Y := thetaPoint_fixed_mono (le_trans h14 h4L) hY
  have hY'L : T.IsFixedOverSubfield L Y' := thetaPoint_fixed_mono (le_trans h24 h4L) hY'
  have hZL : T.IsFixedOverSubfield L Z := thetaPoint_fixed_mono h3L hZ
  have hkL : k0 K k Ω ≤ L := (hcl2 L hL).1
  have hbL : T.IsFixedOverSubfield L b₀ := thetaPoint_fixed_mono hkL hb
  have relL : ∀ B : Fin 3 → T.M, (∀ i, T.IsFixedOverSubfield L (B i)) → ∑ i, B i = 3 • b₀ →
      T.ThetaTranslateProduct B Y' = a * T.ThetaTranslateProduct B Y := by
    intro B hB hs
    have hm := hI L 2 B 0 hL (fun j => ⟨hB j, thetaPoint_fixed_zero⟩)
    suffices H : ∀ f ∈ Submodule.span L {f | ∃ B' : Fin (2 + 1) → T.M, (∀ j, j ≠ 0 → B' j - (0 : Fin (2 + 1) → T.M) j ∈ 𝔅) ∧
      ∑ j, B' j = ∑ j, B j ∧ f = T.ThetaTranslateProduct B'}, f Y' = a * f Y from H _ hm
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨B', hB', hsum, rfl⟩ := hf
      have h1 : B' 1 ∈ 𝔅 := by simpa using hB' 1 (by decide)
      have h2 : B' 2 ∈ 𝔅 := by simpa using hB' 2 (by decide)
      apply hrel B' _ (hsum.trans hs)
      have hs' := hsum.trans hs
      rw [Fin.sum_univ_three] at hs'
      intro i
      fin_cases i
      · have : B' 0 = 3 • b₀ - B' 1 - B' 2 := by rw [← hs']; abel
        show T.IsFixedOverSubfield _ (B' 0)
        rw [this]
        exact thetaPoint_fixed_sub (thetaPoint_fixed_sub (thetaPoint_fixed_nsmul 3 hb) (h𝔅 _ h1)) (h𝔅 _ h2)
      · exact h𝔅 _ h1
      · exact h𝔅 _ h2
    | zero => simp
    | add f g _ _ hf hg => simp only [Pi.add_apply, hf, hg]; ring
    | smul c f _ hf =>
      simp only [Pi.smul_apply, hf]
      rw [Algebra.smul_def, Algebra.smul_def]; ring
  have hA : T.IsFixedOverSubfield L (3 • b₀ - Z + Y) :=
    thetaPoint_fixed_add (thetaPoint_fixed_sub (thetaPoint_fixed_nsmul 3 hbL) hZL) hYL
  obtain ⟨B2, hyp93, hyp95, hyp94⟩ :=
    (hS0a p K k Ω hp hU h T hT L hL).2.2.2 2 (3 • b₀ - Z + Y) {Y, Y'} le_rfl hA
  have hne : T.ThetaTranslateProduct B2 Y ≠ 0 := hyp94 Y (by simp)
  have hne' : T.ThetaTranslateProduct B2 Y' ≠ 0 := hyp94 Y' (by simp)
  have key := relL ![Z - Y, B2 0, B2 1] (by
      intro i; fin_cases i
      · exact thetaPoint_fixed_sub hZL hYL
      · exact hyp93 0
      · exact hyp93 1) (by
      rw [Fin.sum_univ_two] at hyp95
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [add_assoc, hyp95]; abel)
  simp only [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_two] at hne hne'
  simp only [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at key
  have e1 : Y' + (Z - Y) = Z + (Y' - Y) := by abel
  have e2 : Y + (Z - Y) = Z := by abel
  rw [e1, e2] at key
  constructor
  · intro h0
    rw [h0, zero_mul, zero_mul] at key
    have := key.symm
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' ha
    · rcases mul_eq_zero.mp h' with h'' | h''
      · rcases mul_eq_zero.mp h'' with h3 | h3
        · exact h3
        · exact absurd (by rw [h3]; ring) hne
      · exact absurd (by rw [h'']; ring) hne
  · intro h0
    rw [h0] at key
    simp only [zero_mul, mul_zero] at key
    rcases mul_eq_zero.mp key with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact h''
      · exact absurd (by rw [h'']; ring) hne'
    · exact absurd (by rw [h']; ring) hne'

end PadicSections.G.Mv
