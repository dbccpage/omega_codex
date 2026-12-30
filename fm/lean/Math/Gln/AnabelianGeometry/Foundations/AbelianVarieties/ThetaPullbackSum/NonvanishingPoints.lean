import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.RatioPeriodicity
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaZeroFiniteness.FirstHypothesis

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaDoubleShift

open ThetaCubeIdentity

theorem shift2 {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (a b β z z' y y' : T.M)
    (hl : y - z ∈ T.Λ) (hl' : y' - z' ∈ T.Λ) :
    (dn T a b β y y' = 0 ↔ dn T a b β z z' = 0) ∧
      nm T a b β y y' / dn T a b β y y' = nm T a b β z z' / dn T a b β z z' := by
  obtain ⟨p1, q1⟩ := ThetaCubePeriodicity.per hT a b β z z' ⟨y - z, hl⟩
  obtain ⟨p2, q2⟩ := ThetaCubePeriodicity.per hT a b β z' y ⟨y' - z', hl'⟩
  simp only [add_sub_cancel] at p1 q1 p2 q2
  rw [ThetaCubePeriodicity.dn_comm T a b β y' y, ThetaCubePeriodicity.dn_comm T a b β z' y] at p2
  rw [ThetaCubePeriodicity.nm_swap T a b β y' y, ThetaCubePeriodicity.dn_comm T a b β y' y, ThetaCubePeriodicity.nm_swap T a b β z' y,
    ThetaCubePeriodicity.dn_comm T a b β z' y] at q2
  exact ⟨p2.trans p1, q2.trans q1⟩

theorem exists_fixed_numerator_denominator_ne_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (a b β : T.M) : ∃ x x' : T.M, T.IsFixedOverSubfield (k0 K k Ω) x ∧ T.IsFixedOverSubfield (k0 K k Ω) x' ∧
      nm T a b β x x' ≠ 0 ∧ dn T a b β x x' ≠ 0 := by
  have hN : ∀ n ∈ ({1} : Finset ℤ), ¬ (p : ℤ) ∣ n := by
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    exact fun hd => hp.not_dvd_one (by exact_mod_cast hd)
  obtain ⟨x, hx, hx1⟩ := hT.o11 {β, a + β} {1} hN
  obtain ⟨x', hx', hx2⟩ := hT.o11 {x + a + b, β, x + b, a + β} {1} hN
  have g1 := fun X hX => by simpa using hx1 X hX 1 (Finset.mem_singleton_self 1)
  have g2 := fun X hX => by simpa using hx2 X hX 1 (Finset.mem_singleton_self 1)
  refine ⟨x, x', hx, hx', ?_, ?_⟩
  · unfold nm
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · have := g2 (x + a + b) (by simp); rwa [show x + a + b + x' = x + x' + a + b by abel] at this
    · have := g1 β (by simp); rwa [add_comm] at this
    · have := g2 β (by simp); rwa [add_comm] at this
  · unfold dn
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · have := g2 (x + b) (by simp); rwa [show x + b + x' = x + x' + b by abel] at this
    · have := g1 (a + β) (by simp); rwa [show a + β + x = x + a + β by abel] at this
    · have := g2 (a + β) (by simp); rwa [show a + β + x' = x' + a + β by abel] at this

end ThetaDoubleShift

end PadicSections.G.Mv
