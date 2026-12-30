import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.Representatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.Basic

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section

namespace PBAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.PB
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

theorem Xi_ex (n : ℕ) : ∃ Ξ, D.IsLevelTransversal n Ξ := by
  obtain ⟨c, -, -, hc, hne⟩ := D.r_val n
  obtain ⟨Ξ, h0, hu, -⟩ := (D.hInd D.K D.io h D.β D.io_norm D.β_lin).2 (D.r n) (D.r_pos n) ⟨c, hc⟩ hne
  exact ⟨Ξ, h0, hu⟩

theorem inLevelSublattice_sub_self (n : ℕ) (a : Fin h → ℤ_[p]) : D.InLevelSublattice n (a - a) := by
  unfold PBAtEveryPrime.InLevelSublattice; rw [sub_self, D.lp_β0.1, norm_zero, mul_zero]; exact zero_lt_expConvergenceRadius₂

theorem Xi_sep {n : ℕ} {Ξ : Finset (Fin h → ℤ_[p])} (hΞ : D.IsLevelTransversal n Ξ) : IsSeparatedModRadius p D.β (D.r n) Ξ := by
  intro a ha b hb hab
  obtain ⟨ξ, -, hξu⟩ := hΞ.2 a
  have e1 := hξu a ⟨ha, D.inLevelSublattice_sub_self n a⟩
  have e2 := hξu b ⟨hb, hab⟩
  rw [e1, e2]

theorem coeff_scaledExp_eq_pow_div_factorial (b : D.K) (i : ℕ) : PowerSeries.coeff i (es b) = b ^ i / (i.factorial : D.K) := by
  simp [es, PowerSeries.coeff_exp, div_eq_mul_inv]

theorem lp_co_sum {ι : Type} (T : Finset ι) (F : ι → IteratedPowerSeries D.K) (i j : ℕ) :
    co (∑ a ∈ T, F a) i j = ∑ a ∈ T, co (F a) i j := by
  simp only [co, map_sum]

theorem lp_indep {r : ℝ} (hr : 0 < r) (ht : ∃ t : D.K, ‖t‖ = r) (hne : ∀ a, r * ‖D.β a‖ ≠ expConvergenceRadius p)
    {T : Finset (Fin h → ℤ_[p])} (hT : IsSeparatedModRadius p D.β r T) {G : (Fin h → ℤ_[p]) → PowerSeries D.K}
    (hc : ∀ a ∈ T, Conv r (G a)) (hs : ∑ a ∈ T, es (D.β a) * G a = 0) : ∀ a ∈ T, G a = 0 := by
  obtain ⟨-, -, hI, -⟩ := D.hFun D.K D.io h D.β D.io_norm D.β_lin
  set e := T.equivFin.symm
  have key := hI r T.card (fun i => D.β (e i)) (fun i => G (e i)) hr ht (fun i => hc _ (e i).2) ?_ ?_
  · intro a ha
    have := congrFun key (T.equivFin ⟨a, ha⟩)
    simpa [e] using this
  · intro i j hij
    have hne' : (e i : Fin h → ℤ_[p]) ≠ e j := fun h' => hij (e.injective (Subtype.ext h'))
    rw [← D.lp_βs]
    rcases lt_or_eq_of_le (not_lt.1 fun hl => hne' (hT _ (e i).2 _ (e j).2 hl)) with h1 | h1
    · exact h1
    · exact absurd h1.symm (hne _)
  · rw [← hs, ← Finset.sum_coe_sort T]
    exact e.sum_comp (fun x : T => es (D.β x) * G x)

theorem rep_zero {n : ℕ} {T : Finset (Fin h → ℤ_[p])} (hT : IsSeparatedModRadius p D.β (D.r n) T) {g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K}
    (hg : D.IsLevelDecomposition₂ n ⊤ 0 T g) : ∀ a ∈ T, g a = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨a0, ha0, hga0⟩ := hne
  have hex : ∃ j, ∃ a ∈ T, ∃ i, co (g a) i j ≠ 0 := by
    by_contra hn; push Not at hn
    exact hga0 (co_ext fun i j => by rw [hn j a0 ha0 i]; simp [co])
  obtain ⟨a1, ha1, i1, hi1⟩ := Nat.find_spec hex
  have hlow : ∀ a ∈ T, ∀ i j, j < Nat.find hex → co (g a) i j = 0 := by
    intro a ha i j hj; by_contra hc; exact Nat.find_min hex hj ⟨a, ha, i, hc⟩
  set j0 := Nat.find hex with hj0
  set G : (Fin h → ℤ_[p]) → PowerSeries D.K := fun a => PowerSeries.mk fun i => co (g a) i j0 with hG
  have hsum : ∑ a ∈ T, es (D.β a) * G a = 0 := by
    ext i
    have h0 := congrArg (fun f => co f i j0) hg.1
    rw [D.lp_co_sum] at h0
    rw [map_sum, map_zero]
    have hz : co (0 : IteratedPowerSeries D.K) i j0 = 0 := by simp [co]
    rw [hz] at h0
    rw [h0]; apply Finset.sum_congr rfl; intro a ha
    rw [co_mul, PowerSeries.coeff_mul]; apply Finset.sum_congr rfl; intro q _
    rw [Finset.sum_eq_single (0, j0)]
    · rw [co_ex]; simp [G, D.coeff_scaledExp_eq_pow_div_factorial]
    · intro b hb hb0
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
      obtain ⟨b1, b2⟩ := b
      have : b2 < j0 := by
        by_contra hc
        exact hb0 (Prod.ext (by show b1 = 0; simp only at hb; omega) (by show b2 = j0; simp only at hb; omega))
      rw [hlow a ha _ _ this, mul_zero]
    · intro h'; exact absurd (by simp) h'
  have hconv : ∀ a ∈ T, Conv (D.r n) (G a) := by
    intro a ha
    have ht : T2 (D.r n) (D.ρ n) (g a) := (hg.2 a ha).1
    unfold T2 at ht
    have h2 : Tendsto (fun i : ℕ => ‖co (g a) i j0‖ * D.r n ^ i * D.ρ n ^ j0) atTop (𝓝 0) := by
      have hinj : Tendsto (fun i : ℕ => (i, j0)) atTop cofinite := by
        rw [← Nat.cofinite_eq_atTop]
        exact Function.Injective.tendsto_cofinite (fun i i' hh => by simpa using hh)
      exact (ht.comp hinj : _)
    have h3 := h2.div_const (D.ρ n ^ j0)
    rw [zero_div] at h3
    have hρ := (pow_pos (D.ρ_pos n) j0).ne'
    refine h3.congr fun i => ?_
    simp only [G, PowerSeries.coeff_mk]
    rw [mul_div_assoc, div_self hρ, mul_one]
  obtain ⟨c, -, -, hc, hne⟩ := D.r_val n
  have hz := D.lp_indep (D.r_pos n) ⟨c, hc⟩ hne hT hconv hsum a1 ha1
  apply hi1
  have := congrArg (PowerSeries.coeff i1) hz
  simpa [G] using this

end PBAtEveryPrime

end

end AbsoluteGrothendieck.ConstantClassPlane
