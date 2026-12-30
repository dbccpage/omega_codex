import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.Nullstellensatz
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GeneratingSectionsStatement
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.Main

noncomputable section

open Classical

namespace PadicSections.G.SectionPower

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.SectionGeneratorsGradedCount PadicSections.G.NullstellensatzPoint

theorem sec_pow (hPp : MultiplicationByIntegerProperty) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (g : T.M → Ω) (M : ℕ) (hM : 2 ≤ M)
    (hg : g ∈ T.Sec (k0 K k Ω) M 0) :
    ∀ n : ℕ, 1 ≤ n → (fun Z => g (p • Z) ^ n) ∈ T.Sec (k0 K k Ω) (p ^ 2 * M * n) 0 := by
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hp2 : 2 ≤ p := hp.two_le
  have h1 := (hPp p K k Ω hp hU h T hT).2 (k0 K k Ω) M 0 g p hC hM hF0 hg hp.one_lt.le
  rw [smul_zero] at h1
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa using h1
  | succ n hn ih =>
    have hp4 : 4 ≤ p ^ 2 := by nlinarith
    have hl1 : 2 ≤ p ^ 2 * M * n :=
      le_trans (by norm_num : 2 ≤ 4 * 2 * 1) (Nat.mul_le_mul (Nat.mul_le_mul hp4 hM) hn)
    have hl2 : 2 ≤ p ^ 2 * M := le_trans (by norm_num : 2 ≤ 4 * 2) (Nat.mul_le_mul hp4 hM)
    have := (Products₂.s0a p K k Ω hp hU h T hT (k0 K k Ω) hC).2.1 (p ^ 2 * M * n) (p ^ 2 * M) 0 0 _ _
      hl1 hl2 hF0 hF0 ih h1
    rw [add_zero, show p ^ 2 * M * n + p ^ 2 * M = p ^ 2 * M * (n + 1) by ring] at this
    convert this using 1
    funext Z
    simp [pow_succ]

end PadicSections.G.SectionPower
