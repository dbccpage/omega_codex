import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.NormBounds.IntegralEntries
namespace AbsoluteGrothendieck.SenOperatorTraceBound.Ba
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem inv_pow_div_le_mul_pow (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (M n len : ℕ) (hM : 0 < M) (hMn : M ≤ p ^ n)
    (hxp : (p : ℝ)⁻¹ ≤ x ^ (p ^ n)) : ((p : ℝ)⁻¹) ^ (len / M) ≤ p * x ^ len := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e : len = M * (len / M) + len % M := (Nat.div_add_mod len M).symm
  have h1 : (p : ℝ)⁻¹ ≤ x ^ M := le_trans hxp (pow_le_pow_of_le_one hx0 hx1 hMn)
  have h2 : x ^ M ≤ x ^ (len % M) := pow_le_pow_of_le_one hx0 hx1 (Nat.mod_lt _ hM).le
  have h3 : ((p : ℝ)⁻¹) ^ (len / M) ≤ (x ^ M) ^ (len / M) :=
    pow_le_pow_left₀ (inv_nonneg.mpr hp0.le) h1 _
  have h4 : (1 : ℝ) ≤ p * x ^ (len % M) := by
    have := mul_le_mul_of_nonneg_left (h1.trans h2) hp0.le
    rwa [mul_inv_cancel₀ hp0.ne'] at this
  have h5 : p * x ^ len = (x ^ M) ^ (len / M) * (p * x ^ (len % M)) := by
    conv_lhs => rw [e, pow_add, pow_mul]
    ring
  rw [h5]
  have h6 : (0 : ℝ) ≤ (x ^ M) ^ (len / M) := by positivity
  nlinarith

theorem padicInt_norm_le_mul_pow_of_dvd (z : ℤ_[p]) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (M n len : ℕ) (hM : 0 < M)
    (hMn : M ≤ p ^ n) (hxp : (p : ℝ)⁻¹ ≤ x ^ (p ^ n))
    (hz : ∀ a, a * M ≤ len → (p : ℤ_[p]) ^ a ∣ z) : ‖z‖ ≤ p * x ^ len :=
  (padicInt_norm_le_inv_pow_of_pow_dvd p z _ (hz _ (Nat.div_mul_le_self len M))).trans
    (inv_pow_div_le_mul_pow p x hx0 hx1 M n len hM hMn hxp)

theorem tendsto_iteratedDifference_cofinite_zero {F : Type} [Group F] [TopologicalSpace F] {R : ℕ} (b : Fin R → (⊤ : Subgroup F))
    (f : F → ℤ_[p]) (M : ℕ)
    (hf : ∀ (a : ℕ) (l : List F), a * M ≤ l.length → (p : ℤ_[p]) ^ a ∣ dif l f) :
    Tendsto (fun w : List (Fin R) => dif (bw b w) f) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  rw [Filter.eventually_cofinite]
  refine (List.finite_length_le (α := Fin R) (a * M)).subset fun w hw => ?_
  simp only [Set.mem_setOf_eq] at hw ⊢
  by_contra hc
  apply hw
  have hl : a * M ≤ (bw b w).length := by simp [bw]; omega
  rw [dist_zero_right]
  exact lt_of_le_of_lt (padicInt_norm_le_inv_pow_of_pow_dvd p _ a (hf a _ hl)) ha

theorem norm_entry_le_matrixSupNorm₂ {I : Type} (a : I → I → ℂ_[p]) (ha : isNullColMatrix a) (i j : I) :
    ‖a i j‖ ≤ matrixSupNorm a := by
  obtain ⟨⟨C, hC⟩, _⟩ := ha
  have : Nonempty I := ⟨j⟩
  unfold matrixSupNorm
  have hb : ∀ i, BddAbove (Set.range fun j => ‖a i j‖) := fun i =>
    ⟨C, by rintro _ ⟨j, rfl⟩; exact hC i j⟩
  refine le_trans (le_ciSup (hb i) j) (le_ciSup (f := fun i => ⨆ j, ‖a i j‖) ⟨C, ?_⟩ i)
  rintro _ ⟨i, rfl⟩
  exact ciSup_le (hC i)

end
end AbsoluteGrothendieck.SenOperatorTraceBound.Ba
