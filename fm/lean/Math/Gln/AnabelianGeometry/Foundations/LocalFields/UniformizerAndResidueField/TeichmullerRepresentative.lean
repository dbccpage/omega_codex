import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.BinomialBound
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.TeichmullerRepresentative
open PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [hl : Fact l.Prime]

theorem teich (k : FinitePadicSubfield l) (f : ℕ) (hf : 0 < f) (a : ℂ_[l]) (ha : a ∈ k.1) (h1 : ‖a‖ = 1)
    (hρ : ‖a ^ (l ^ f) - a‖ < 1) : ∃ z ∈ k.1, z ^ (l ^ f) = z ∧ ‖a - z‖ < 1 := by
  set q := l ^ f with hqdef
  have hq2 : 2 ≤ q := by
    calc 2 ≤ l := hl.out.two_le
      _ = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ f := Nat.pow_le_pow_right hl.out.pos hf
  set ρ := ‖a ^ q - a‖ with hρdef
  set x : ℕ → ℂ_[l] := fun n => a ^ (q ^ n) with hxdef
  have hxs : ∀ n, x (n + 1) = x n ^ q := by intro n; simp only [x]; rw [pow_succ, pow_mul]
  have hxn : ∀ n, ‖x n‖ = 1 := by intro n; simp only [x]; rw [norm_pow, h1, one_pow]
  set c := max (l : ℝ)⁻¹ (ρ ^ (q - 1)) with hcdef
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  have hc1 : c < 1 := max_lt (inv_lt_one_of_one_lt₀ hl1) (pow_lt_one₀ (norm_nonneg _) hρ (by omega))
  have hc0 : 0 ≤ c := le_max_of_le_left (by positivity)
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hd : ∀ n, ‖x (n + 1) - x n‖ ≤ c ^ n * ρ := by
    intro n
    induction n with
    | zero => simp [x, hρdef]
    | succ n ih =>
      have hcn : c ^ n ≤ 1 := pow_le_one₀ hc0 hc1.le
      set d := ‖x (n + 1) - x n‖
      have hdρ : d ≤ ρ := ih.trans (by nlinarith)
      have hd1 : d ≤ 1 := hdρ.trans hρ.le
      have hd0 : 0 ≤ d := norm_nonneg _
      have hb := PadicSections.G.BinomialNormBound.norm_pow_prime_pow_sub_le_max f (x (n + 1)) (x n) (hxn n).le hd1
      rw [← hxs, ← hxs] at hb
      have e1 : d ^ q = d ^ (q - 1) * d := by
        rw [← pow_succ]; congr 1; omega
      have e2 : d ^ (q - 1) ≤ ρ ^ (q - 1) := pow_le_pow_left₀ hd0 hdρ _
      have hm : max ((l : ℝ)⁻¹ * d) (d ^ q) ≤ c * d := by
        apply max_le
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hd0
        · rw [e1]; exact mul_le_mul_of_nonneg_right (e2.trans (le_max_right _ _)) hd0
      calc ‖x (n + 1 + 1) - x (n + 1)‖ ≤ c * d := hb.trans hm
        _ ≤ c * (c ^ n * ρ) := mul_le_mul_of_nonneg_left ih hc0
        _ = c ^ (n + 1) * ρ := by ring
  have hcs : CauchySeq x := by
    refine cauchySeq_of_le_geometric c ρ hc1 (fun n => ?_)
    rw [dist_comm, dist_eq_norm, mul_comm]; exact hd n
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcs
  have hzk : z ∈ k.1 := (PadicSections.G.FixedCoefficientsMem.closed_k k).mem_of_tendsto hz
    (Eventually.of_forall fun n => pow_mem ha _)
  refine ⟨z, hzk, ?_, ?_⟩
  · have t1 : Tendsto (fun n => x (n + 1)) atTop (𝓝 z) := hz.comp (tendsto_add_atTop_nat 1)
    have t2 : Tendsto (fun n => x (n + 1)) atTop (𝓝 (z ^ q)) := by
      simp only [hxs]; exact hz.pow q
    exact tendsto_nhds_unique t2 t1
  · have hxa : ∀ n, ‖x n - a‖ ≤ ρ := by
      intro n
      induction n with
      | zero => simp [x, hρ0]
      | succ n ih =>
        have e : x (n + 1) - a = (x (n + 1) - x n) + (x n - a) := by ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
        exact (hd n).trans (by have : c ^ n ≤ 1 := pow_le_one₀ hc0 hc1.le; nlinarith)
    have hcl : IsClosed {w : ℂ_[l] | ‖w - a‖ ≤ ρ} :=
      isClosed_le (continuous_norm.comp (continuous_sub_right a)) continuous_const
    have := hcl.mem_of_tendsto hz (Eventually.of_forall hxa)
    rw [norm_sub_rev]; exact lt_of_le_of_lt this hρ
end PadicSections.G.TeichmullerRepresentative
