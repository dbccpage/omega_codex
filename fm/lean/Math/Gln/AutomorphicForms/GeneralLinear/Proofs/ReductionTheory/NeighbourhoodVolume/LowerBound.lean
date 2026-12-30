import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.NeighbourhoodVolume.Covering

open NumberField IsDedekindDomain Filter Matrix Module RamanujanSelberg MeasureTheory
open scoped Classical Matrix.Norms.Operator Topology ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] (n : ℕ)

theorem vol_lb [AdeleTopologyProperties k] (hq : ∀ v : Pl k, 1 < q v) (hB : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k n) (hL : IdeleLogNormProperties k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ε : ℝ) (M : (Ad k)ˣ), 0 < ε → ε ≤ 1 / 2 → IsModulus₂ Set.univ M →
    ENNReal.ofReal (c * (ε ^ finrank ℝ (Matrix (Fin n) (Fin n) (EE k)) * Real.exp ((n * n : ℕ) * ln M))) ≤
      Measure.haar {y : G k n | Near Set.univ ε M y} := by
  obtain ⟨C0, hC00, hcov⟩ := cover n hq hB hC hL
  obtain ⟨W, hWc, hW1⟩ := exists_compact_mem_nhds (1 : G k n)
  set T0 := W ∩ {y : G k n | Near Set.univ (1 / 2) 1 y}
  have hT0 : T0 ∈ 𝓝 1 := inter_mem hW1 (hC.opn (1 / 2) 1 (by norm_num))
  set μ : Measure (G k n) := Measure.haar
  have hm0 : 0 < μ T0 := Measure.measure_pos_of_mem_nhds μ hT0
  have hm1 : μ T0 ≠ ⊤ := (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hWc.measure_lt_top).ne
  set m0 := (μ T0).toReal
  have hm0r : 0 < m0 := ENNReal.toReal_pos hm0.ne' hm1
  refine ⟨m0 / (C0 + 1), by positivity, fun ε M hε hε2 hM => ?_⟩
  obtain ⟨F, hFc, hFcov⟩ := hcov ε M hε hε2 hM
  set S := {y : G k n | Near Set.univ ε M y}
  set X := ε ^ finrank ℝ (Matrix (Fin n) (Fin n) (EE k)) * Real.exp ((n * n : ℕ) * ln M)
  have hX : 0 < X := by positivity
  have hsub : T0 ⊆ ⋃ g ∈ F, (fun y => g⁻¹ * y) ⁻¹' S := fun y hy => by
    obtain ⟨g, hg, hn⟩ := hFcov y hy.2
    exact Set.mem_biUnion hg hn
  have hle : μ T0 ≤ F.card * μ S := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp only [measure_preimage_mul, Finset.sum_const, nsmul_eq_mul, le_refl]
  have hF0 : F.card ≠ 0 := by
    obtain ⟨g, hg, -⟩ := hFcov 1 (mem_of_mem_nhds hT0).2
    exact Finset.card_ne_zero.2 ⟨g, hg⟩
  have hcX : (F.card : ℝ) * X ≤ C0 + 1 := by simp only [X]; rw [← mul_assoc]; linarith
  have key : (F.card : ℝ≥0∞) * ENNReal.ofReal (m0 / (C0 + 1) * X) ≤ (F.card : ℝ≥0∞) * μ S := by
    refine le_trans ?_ hle
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_toReal hm1]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (F.card : ℝ) * (m0 / (C0 + 1) * X) = m0 * ((F.card * X) / (C0 + 1)) := by ring
      _ ≤ m0 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 hcX) hm0r.le
      _ = m0 := mul_one _
  rw [mul_comm (F.card : ℝ≥0∞), mul_comm (F.card : ℝ≥0∞)] at key
  exact (ENNReal.mul_le_mul_iff_left (by exact_mod_cast hF0) (by simp)).1 key

theorem pos_lb (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, δ < x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ, h⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have ha0 := hs a (Finset.mem_insert_self _ _)
    refine ⟨min δ (a / 2), lt_min hδ (by linarith), fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact (min_le_left _ _).trans_lt (h x hx)

theorem disc (hB : AdeleComponentProperties k) (hbox : ∀ R : ℝ, IsCompact (box (k := k) R))
    (hfin : ∀ K : Set (Ad k), IsCompact K → {ξ : k | algebraMap k _ ξ ∈ K}.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : k, algebraMap k (Ad k) ξ ∈ box δ → ξ = 0 := by
  have hf := hfin _ (hbox 1)
  obtain ⟨δ, hδ, h⟩ := pos_lb ((hf.toFinset.filter (· ≠ 0)).image fun ξ => ‖pinf (algebraMap k (Ad k) ξ)‖) (by
    intro x hx
    obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.1 hx
    have hξ0 : ξ ≠ 0 := (Finset.mem_filter.1 hξ).2
    rw [norm_pos_iff, (hB.alg ξ).1]
    exact fun h0 => hξ0 (mixedEmbedding_injective k (by rw [h0, map_zero])))
  refine ⟨min δ 1, lt_min hδ one_pos, fun ξ hξ => ?_⟩
  by_contra hξ0
  have hb1 : algebraMap k (Ad k) ξ ∈ box 1 := ⟨hξ.1.trans (min_le_right _ _), hξ.2⟩
  have := h _ (Finset.mem_image.2 ⟨ξ, Finset.mem_filter.2 ⟨hf.mem_toFinset.2 hb1, hξ0⟩, rfl⟩)
  have := hξ.1.trans (min_le_left _ _)
  linarith

end GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound
