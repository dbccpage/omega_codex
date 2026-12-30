import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.LevelRing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ClosureRegrouping

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
open Classical

noncomputable section

namespace PBAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.PB
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h) {n : ℕ} {F' : Subfield D.K}

theorem lp_A_of (hF : D.F ≤ F') {ι : Type} (I : Finset ι) (e : ι → Fin h → ℤ_[p]) (u : ι → IteratedPowerSeries D.K)
    (hu : ∀ i ∈ I, D.lpP n F' (u i)) : D.A n F' (∑ i ∈ I, D.br (e i) * u i) := by
  obtain ⟨S, G, h1, -⟩ := D.lp_family hF I e u hu
  exact ⟨S, G, h1⟩

theorem lp_A_zero : D.A n F' 0 := ⟨∅, fun _ => 0, by simp, by simp⟩

theorem lp_A_neg {f : IteratedPowerSeries D.K} (hf : D.A n F' f) : D.A n F' (-f) := by
  obtain ⟨T, g, hg⟩ := hf
  replace hg := D.lp_rn_iff.1 hg
  refine ⟨T, fun a => -g a, ?_⟩
  exact D.lp_rn_iff.2 ⟨by rw [hg.1, ← Finset.sum_neg_distrib]; simp [mul_neg], fun a ha => D.lp_P_neg (hg.2 a ha)⟩

theorem lp_add_expand {f f' : IteratedPowerSeries D.K} {T T' : Finset (Fin h → ℤ_[p])} {g g' : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K}
    (hf : f = ∑ a ∈ T, D.br a * g a) (hf' : f' = ∑ a ∈ T', D.br a * g' a) :
    f + f' = ∑ i ∈ T.disjSum T', D.br (Sum.elim id id i) * Sum.elim g g' i := by
  rw [Finset.sum_disjSum, hf, hf']; rfl

theorem lp_mul_expand {f f' : IteratedPowerSeries D.K} {T T' : Finset (Fin h → ℤ_[p])} {g g' : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K}
    (hf : f = ∑ a ∈ T, D.br a * g a) (hf' : f' = ∑ a ∈ T', D.br a * g' a) :
    f * f' = ∑ q ∈ T ×ˢ T', D.br (q.1 + q.2) * (g q.1 * g' q.2) := by
  rw [hf, hf', Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [D.bracket_add₃]; ring

theorem lp_A_add (hF : D.F ≤ F') {f f' : IteratedPowerSeries D.K} (hf : D.A n F' f) (hf' : D.A n F' f') : D.A n F' (f + f') := by
  obtain ⟨T, g, hg⟩ := hf; obtain ⟨T', g', hg'⟩ := hf'
  replace hg := D.lp_rn_iff.1 hg; replace hg' := D.lp_rn_iff.1 hg'
  rw [D.lp_add_expand hg.1 hg'.1]
  refine D.lp_A_of hF _ _ _ fun i hi => ?_
  rcases i with a | a
  · exact hg.2 a (Finset.inl_mem_disjSum.1 hi)
  · exact hg'.2 a (Finset.inr_mem_disjSum.1 hi)

theorem lp_A_mul (hF : D.F ≤ F') {f f' : IteratedPowerSeries D.K} (hf : D.A n F' f) (hf' : D.A n F' f') : D.A n F' (f * f') := by
  obtain ⟨T, g, hg⟩ := hf; obtain ⟨T', g', hg'⟩ := hf'
  replace hg := D.lp_rn_iff.1 hg; replace hg' := D.lp_rn_iff.1 hg'
  rw [D.lp_mul_expand hg.1 hg'.1]
  refine D.lp_A_of hF _ _ _ fun q hq => ?_
  rw [Finset.mem_product] at hq
  exact D.lp_P_mul (hg.2 _ hq.1) (hg'.2 _ hq.2)

theorem bracket_mem_levelRing (n : ℕ) (F' : Subfield D.K) (a : Fin h → ℤ_[p]) : D.A n F' (D.br a) := by
  refine ⟨{a}, fun _ => 1, ?_⟩
  exact D.lp_rn_iff.2 ⟨by simp, fun _ _ => D.lp_P_one⟩

theorem lp_A_one : D.A n F' 1 := by rw [← D.bracket_zero₂]; exact D.bracket_mem_levelRing n F' 0

theorem A_T2 (n : ℕ) {F' : Subfield D.K} {f : IteratedPowerSeries D.K} (h1 : T2 (D.r n) (D.ρ n) f) (h2 : InF F' f) : D.A n F' f := by
  refine ⟨{0}, fun _ => f, ?_⟩
  exact D.lp_rn_iff.2 ⟨by simp [D.bracket_zero₂], fun _ _ => ⟨h1, h2⟩⟩

theorem A_ring (n : ℕ) {F' : Subfield D.K} (hF : D.F ≤ F') : ∃ S : Subring (IteratedPowerSeries D.K), ∀ f, f ∈ S ↔ D.A n F' f :=
  ⟨{ carrier := {f | D.A n F' f}
     mul_mem' := fun ha hb => D.lp_A_mul hF ha hb
     one_mem' := D.lp_A_one
     add_mem' := fun ha hb => D.lp_A_add hF ha hb
     zero_mem' := D.lp_A_zero
     neg_mem' := fun ha => D.lp_A_neg ha }, fun _ => Iff.rfl⟩

theorem levelRing_mono_subfield (n : ℕ) {F' F'' : Subfield D.K} (hF : F' ≤ F'') {f : IteratedPowerSeries D.K} (hf : D.A n F' f) : D.A n F'' f := by
  obtain ⟨T, g, hg⟩ := hf
  exact ⟨T, g, hg.1, fun a ha => ⟨(hg.2 a ha).1, fun i j => hF ((hg.2 a ha).2 i j)⟩⟩

theorem A_rep {n : ℕ} {F' : Subfield D.K} (hF : D.F ≤ F') {Ξ : Finset (Fin h → ℤ_[p])} (hΞ : D.IsLevelTransversal n Ξ) {f : IteratedPowerSeries D.K}
    (hf : D.A n F' f) : ∃ g, D.IsLevelDecomposition₂ n F' f Ξ g := by
  obtain ⟨T, g, hg⟩ := hf
  replace hg := D.lp_rn_iff.1 hg
  obtain ⟨G, h1, -⟩ := D.lp_to_Xi hF hΞ T id g hg.2
  rw [hg.1]; exact ⟨G, h1⟩

end PBAtEveryPrime

end

end AbsoluteGrothendieck.ConstantClassPlane
