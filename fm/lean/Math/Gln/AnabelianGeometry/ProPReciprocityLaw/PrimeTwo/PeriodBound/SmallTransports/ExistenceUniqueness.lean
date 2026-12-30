import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SmallTransports.OpenChart
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SmallTransports.Summation
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
open Filter Topology MumfordTateTateForms.LG Two.SmallDisc.Flow
open ProP.Family.Varieties (closedField mem_closedField isVarietyOver_fibre_iff)

variable {ι : ℂ ≃+* ℂ_[2]} (discs : SmallDiscsExist ι) (bounded : JetsAreBounded ι)
include discs bounded

theorem transportsInChart_of : TransportsInChart ι := by
  intro K₀ n g l _ Φ Z hg hS hF w hw V hV
  obtain ⟨ε, pos, h⟩ := exists_isSummation hS hF hw (discs _ _ _ Φ Z 0 l hS hF w hw) bounded hg hV
  exact ⟨ε, pos, fun Ω' t => (h ε le_rfl Ω' t).imp fun _ h => ⟨h.1, h.2.1, h.2.2.carries⟩⟩

theorem transportsExist_of : TransportsExist ι := by
  intro g Ω hg hΩ ε hε
  obtain ⟨K₀, n, Φ, Z, hS, hF, w, hw, rfl, isOpen⟩ := exists_open_chart ι hg hΩ
  obtain ⟨δ, pos, h⟩ := isOpen _ (eventually_isSummation hS hF hw (discs _ _ _ Φ Z 0 3 hS hF w hw) bounded hg hε)
  refine ⟨δ, pos, fun Ω' c period near => ?_⟩
  obtain ⟨v, rfl⟩ := Flow.exists_apply_eq hS period.1
  exact Exists.nonempty (h v c period near)

theorem transportsAreRegular_of : TransportsAreRegular ι := by
  intro g Ω hg hΩ
  obtain ⟨K₀, n, Φ, Z, hS, -, hF, w, hw, rfl⟩ := exists_chart (l := 3) (by omega) hg hΩ
  obtain ⟨ε₀, pos, h⟩ := exists_isSummation hS hF hw (discs _ _ _ Φ Z 0 3 hS hF w hw) bounded hg univ_mem
  refine ⟨ε₀, pos, fun ε le Ω' t => ?_⟩
  obtain ⟨v, -, rfl, step, ne, filtration, symplectic, -⟩ := h ε le _ t
  refine ⟨ne, filtration, symplectic, label_of_dvd t ne, map_tate_of_ne_two t ne, fun t' => ?_⟩
  obtain ⟨v', -, e, step', -⟩ := h ε le _ t'
  rw [hS.rng.1 e, ← step] at step'
  exact ⟨step', eq_of_step_eq t ne t' step'⟩

theorem transportsAreDetermined_of : Hecke.TransportsAreDetermined ι := by
  intro g Ω hg hΩ
  obtain ⟨K₀, n, Φ, Z, hS, -, hF, w, hw, rfl⟩ := exists_chart (l := 3) (by omega) hg hΩ
  have disc := discs _ _ _ Φ Z 0 3 hS hF w hw
  obtain ⟨ε, pos, h⟩ := exists_isSummation hS hF hw disc bounded hg univ_mem
  obtain ⟨ε', pos', h'⟩ := exists_fibre hS hF hw disc bounded hg univ_mem
  refine ⟨min ε ε', lt_min pos pos', fun Ω' t S T c symm small hT jets => ?_⟩
  obtain ⟨v, -, rfl, step, ne, -⟩ := h _ (min_le_left ..) _ t
  obtain ⟨v', -, e, step'⟩ := h' S _ c symm (fun i j => (small i j).trans (min_le_right ..)) t.isPeriodMatrix
    fun β => by simpa only [coeff_zero_thetaJet, Germs.torsionPoint_zero] using jets β 0
  rw [hS.rng.1 e, ← step] at step'
  subst step'
  exact (eq_of_jets t ne hT jets).1

theorem transcendentalPointsExist_of : TranscendentalPointsExist ι := by
  intro g Ω hg hΩ ε hε
  obtain ⟨K₀, n, Φ, Z, hS, -, hF, w, hw, rfl⟩ := exists_chart (l := 3) (by omega) hg hΩ
  have disc := discs _ _ _ Φ Z 0 3 hS hF w hw
  obtain ⟨c, transcendental, finite, -⟩ := ProP.Count.Periods.exists_transcendental ι
  have dense : Dense (Set.univ.pi fun _ : Fin n => (· - ι c) ⁻¹' (ι '' MumfordTateTateForms.Qb)) :=
    dense_pi _ fun _ _ => (LevelRing.Z.dense 2 ι).preimage (isOpenMap_sub_right _)
  obtain ⟨_, algebraic, v, ⟨t, ht⟩, rfl⟩ := dense.inter_nhds_nonempty
    (disc.onto (image_mem_map (eventually_isSummation hS hF hw disc bounded hg hε)))
  have mem (S i) : Φ.y v i - c ∈ closedField S := by
    obtain ⟨q, hq, e⟩ := algebraic i trivial
    rw [← ι.injective (e.trans (map_sub ι ..).symm), mem_closedField]
    exact (mem_algebraicClosure_iff.1 hq).tower_top _
  refine ⟨Z v, c, ⟨t⟩, finite, ?_⟩
  simp only [isVarietyOver_fibre_iff hS hF ht.carries.mem, Set.range_subset_iff, ← mem_closedField]
  refine ⟨fun i => ?_, fun h => transcendental ?_⟩
  · simpa using add_mem (mem {c} i)
      (mem_closedField.2 (isAlgebraic_algebraMap (IntermediateField.AdjoinSimple.gen ℚ c)))
  obtain ⟨s, hs⟩ := Flow.exists_apply_eq hS Matrix.isSymm_one
  have := Fin.pos_iff_nonempty.1 hg
  obtain ⟨i, -⟩ := Function.ne_iff.1 (ne_zero_of_map (hs.trans_ne one_ne_zero))
  have := IntermediateField.isAlgebraic_adjoin (K := ℚ) (S := (∅ : Set ℂ)) (by simp)
  exact IsAlgebraic.restrictScalars ℚ (S := IntermediateField.adjoin ℚ (∅ : Set ℂ))
    (mem_closedField.1 (by simpa using sub_mem (h i) (mem ∅ i)))

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
