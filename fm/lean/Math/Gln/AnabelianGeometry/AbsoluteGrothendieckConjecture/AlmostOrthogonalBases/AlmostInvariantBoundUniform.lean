import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.Subgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantSteps.Part03
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantSteps.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantSteps.Part04
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantSteps.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Components

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

theorem coboundaryBound_mono {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} {H : Subgroup G} {a : padicRationalSpace p S.h}
    {c c' : ℝ} (h : coboundaryBound S H a c) (hc : c ≤ c') : coboundaryBound S H a c' := by
  intro g hg k hk hk0 ε hε
  have h1 := h g hg k hk hk0 ε hε
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  by_cases h0 : 0 ≤ ε * S.gauss k
  · have hpp : (p : ℝ) ^ c ≤ (p : ℝ) ^ c' := Real.rpow_le_rpow_of_exponent_le hp1 hc
    calc S.gauss g ≤ (p : ℝ) ^ c * ε * S.gauss k := h1
      _ = (p : ℝ) ^ c * (ε * S.gauss k) := by ring
      _ ≤ (p : ℝ) ^ c' * (ε * S.gauss k) := mul_le_mul_of_nonneg_right hpp h0
      _ = (p : ℝ) ^ c' * ε * S.gauss k := by ring
  · exfalso
    have hg0 := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.base_gauss_nonneg S g
    have hpos : 0 < (p : ℝ) ^ c := Real.rpow_pos_of_pos (by linarith) c
    have : (p : ℝ) ^ c * ε * S.gauss k < 0 := by
      rw [mul_assoc]; exact mul_neg_of_pos_of_neg hpos (lt_of_not_ge h0)
    linarith

theorem pow_smul_mem_T {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) {x : padicRationalSpace p S.h} (hx : x ∈ S.T) :
    ∀ j : ℕ, (p : ℚ_[p]) ^ j • x ∈ S.T := by
  intro j
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', mul_smul]
    exact (expLattice_stable_subgroup p Cp G S).2.2.2.2 _ ih

theorem uniform_coboundary_bound : uniformCoboundaryBound := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hB hp3 hTB H hH
  classical
  obtain ⟨ν0, cR0, hR0⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.gaussFieldCharacterEstimate_of_latticeTateCondition S hTB hB.hnorm hB.tmono H hH
  obtain ⟨R0, hyp262⟩ := finiteTorsionClassesMod_holds p Cp G S hB.hnorm ν0
  have hone : ∀ r : padicRationalSpace p S.h, r ∉ S.T → ∃ c : ℝ, coboundaryBound S H r c :=
    fun r hr => coboundaryBoundSingle_holds p Cp G S hB hp3 hTB H hH r hr
  let cr : padicRationalSpace p S.h → ℝ := fun r => if hr : r ∉ S.T then Classical.choose (hone r hr) else 0
  have hcr : ∀ r, (hr : r ∉ S.T) → coboundaryBound S H r (cr r) := by
    intro r hr
    simp only [cr, dif_pos hr]
    exact Classical.choose_spec (hone r hr)
  refine ⟨|cR0| + ∑ r ∈ R0, |cr r|, ?_⟩
  have hsum : 0 ≤ ∑ r ∈ R0, |cr r| := Finset.sum_nonneg fun r _ => abs_nonneg _
  intro a ha
  have hex : ∃ ν : ℕ, (p : ℚ_[p]) ^ ν • a ∈ S.T := finiteOrderModExpLattice_holds p Cp G S a
  by_cases norms_le_uniformBound : ν0 ≤ Nat.find hex
  · have hspec := Nat.find_spec hex
    have hne : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hspec
      exact ha (by simpa using hspec)
    have hmin : (p : ℚ_[p]) ^ (Nat.find hex - 1) • a ∉ S.T :=
      Nat.find_min hex (by omega)
    have hRa : coboundaryBound S H a cR0 := fun g hg k hk hk0 ε hε =>
      hR0 a (Nat.find hex) norms_le_uniformBound hspec hmin g hg k hk hk0 ε hε
    exact coboundaryBound_mono hRa (by linarith [le_abs_self cR0])
  · have hspec := Nat.find_spec hex
    have hν0 : (p : ℚ_[p]) ^ ν0 • a ∈ S.T := by
      have := pow_smul_mem_T S hspec (ν0 - Nat.find hex)
      rw [smul_smul, ← pow_add] at this
      have he : ν0 - Nat.find hex + Nat.find hex = ν0 := by omega
      rwa [he] at this
    obtain ⟨r, hr, har⟩ := hyp262 a hν0
    have hrT : r ∉ S.T := by
      intro hrT
      apply ha
      have := (expLattice_stable_subgroup p Cp G S).2.1 _ hrT _ har
      simpa using this
    have hsh := coboundary_bound_shift_invariant p Cp G S hB H r (a - r) (cr r) har (hcr r hrT)
    rw [add_sub_cancel] at hsh
    refine coboundaryBound_mono hsh ?_
    have h1 : cr r ≤ |cr r| := le_abs_self _
    have h2 : |cr r| ≤ ∑ r ∈ R0, |cr r| :=
      Finset.single_le_sum (f := fun r => |cr r|) (fun r _ => abs_nonneg _) hr
    linarith [abs_nonneg cR0]

end AbsoluteGrothendieck.UniformSenBounds.Core
