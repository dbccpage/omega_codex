import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.SmallRootVanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem chain (v : Fin (m + 1) → ℝ) (E : ℝ) (hE : 1 ≤ E) (h0 : v 0 = 1)
    (hs : ∀ (a : Fin (m + 1)) (h : a.val + 1 < m + 1), v a ≤ E * v ⟨a.val + 1, h⟩ ∧ v ⟨a.val + 1, h⟩ ≤ E * v a) : ∀ a, (E ^ m)⁻¹ ≤ v a ∧ v a ≤ E ^ m := by
  have hp : 0 < E := by linarith
  have key : ∀ (j : ℕ) (h : j < m + 1), (E ^ j)⁻¹ ≤ v ⟨j, h⟩ ∧ v ⟨j, h⟩ ≤ E ^ j := by
    intro j
    induction j with
    | zero => intro h; have : (⟨0, h⟩ : Fin (m + 1)) = 0 := rfl; rw [this, h0]; simp
    | succ j ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨s1, s2⟩ := hs ⟨j, by omega⟩ h
      refine ⟨?_, by rw [pow_succ']; exact s2.trans (mul_le_mul_of_nonneg_left i2 hp.le)⟩
      rw [pow_succ', mul_inv, inv_mul_le_iff₀ hp]
      exact i1.trans s1
  intro a
  obtain ⟨k1, k2⟩ := key a.val a.isLt
  have hm : E ^ a.val ≤ E ^ m := pow_le_pow_right₀ hE (Nat.lt_succ_iff.1 a.isLt)
  exact ⟨(inv_anti₀ (pow_pos hp _) hm).trans k1, k2.trans hm⟩

theorem neg_le_and_le_of_zpow_inv_bounds (ρ D : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (N : ℕ) (hN : ρ ^ N < D⁻¹) (hD : 0 < D) (l : ℤ) (a1 : D⁻¹ ≤ (ρ ^ l)⁻¹) (a2 : (ρ ^ l)⁻¹ ≤ D) : -(N : ℤ) ≤ l ∧ l ≤ N := by
  have p : 0 < ρ ^ l := zpow_pos h0 l
  constructor
  · have : ρ ^ (N : ℤ) < ρ ^ (-l) := by rw [zpow_natCast, _root_.zpow_neg]; exact lt_of_lt_of_le hN a1
    have := (zpow_lt_zpow_iff_right_of_lt_one₀ h0 h1).1 this
    omega
  · have h2 : D⁻¹ ≤ ρ ^ l := by rw [inv_le_comm₀ hD p]; exact a2
    have : ρ ^ (N : ℤ) < ρ ^ l := by rw [zpow_natCast]; exact lt_of_lt_of_le hN h2
    have := (zpow_lt_zpow_iff_right_of_lt_one₀ h0 h1).1 this
    omega

theorem exists_isCompact_diagonal_zpow_mul (hf : ConverseTheoremPreliminaries.St_f1) (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (N : ℕ) : ∃ C : Set (GL (Fin m) (u.adicCompletion k)), IsCompact C ∧
    ∀ (l : Fin m → ℤ), (∀ j, -(N : ℤ) ≤ l j ∧ l j ≤ N) → ∀ κ ∈ KO u m, dg (fun j => ϖ ^ l j) * κ ∈ C := by
  refine ⟨⋃ l ∈ Fintype.piFinset fun _ : Fin m => Finset.Icc (-(N : ℤ)) N, (fun κ => dg (fun j => ϖ ^ l j) * κ) '' (KO u m : Set (GL (Fin m) (u.adicCompletion k))),
    Finset.isCompact_biUnion _ fun l _ => (hf k u m).2.1.image (continuous_const_mul _), fun l hl κ hκ => ?_⟩
  refine Set.mem_biUnion (x := l) ?_ ⟨κ, hκ, rfl⟩
  exact Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (hl j))

theorem cptC (hf : ConverseTheoremPreliminaries.St_f1) (u : Pl k) (μ : G k n →₀ ℂ) : ∃ C : Set (GL (Fin n) (u.adicCompletion k)), IsCompact C ∧ ∀ κ' ∈ KO u n, ∀ z ∈ μ.support, κ' * (wl n * gv u z) ∈ C := by
  refine ⟨⋃ z ∈ μ.support, (fun κ' => κ' * (wl n * gv u z)) '' (KO u n : Set (GL (Fin n) (u.adicCompletion k))),
    Finset.isCompact_biUnion _ fun z _ => (hf k u n).2.1.image (continuous_mul_const _), fun κ' hκ z hz => ?_⟩
  exact Set.mem_biUnion (x := z) (Finset.mem_coe.2 hz) ⟨κ', hκ, rfl⟩

end GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
