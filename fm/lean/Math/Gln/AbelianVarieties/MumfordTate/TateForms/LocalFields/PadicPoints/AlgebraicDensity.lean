import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.Defs

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {k : IntermediateField ℚ_[p] ℂ_[p]}
theorem exists_isAlgebraic_norm_sub_lt₅ [FiniteDimensional ℚ_[p] k] {x : ℂ_[p]} (hx : x ∈ k) {ε : ℝ} (e : 0 < ε) : ∃ y ∈ k, IsAlgebraic ℚ y ∧ ‖y - x‖ < ε := by
  classical
  let ι : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p] := IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]
  have hιdef : ∀ z, ι z = algebraMap (PadicAlgCl p) ℂ_[p] z := fun z => rfl
  have hι : ∀ z, ‖ι z‖ = ‖z‖ := fun z => PadicComplex.norm_extends (p := p) z
  have hxi : IsIntegral ℚ_[p] x :=
    IntermediateField.isIntegral_iff.mp (Algebra.IsIntegral.isIntegral (⟨x, hx⟩ : k))
  have hsp : ((minpoly ℚ_[p] x).map (algebraMap ℚ_[p] (PadicAlgCl p))).Splits := IsAlgClosed.splits _
  have hxr : x ∈ (minpoly ℚ_[p] x).rootSet ℂ_[p] :=
    Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero hxi, minpoly.aeval _ _⟩
  rw [← hsp.image_rootSet ι] at hxr
  obtain ⟨x₀, hx₀r, hx₀⟩ := hxr
  subst hx₀
  set f := minpoly ℚ_[p] (ι x₀) with hf
  have hx₀i : IsIntegral ℚ_[p] x₀ := (Algebra.IsAlgebraic.isAlgebraic x₀).isIntegral
  have hmin : minpoly ℚ_[p] x₀ = f := (minpoly.algHom_eq ι ι.toRingHom.injective x₀).symm
  have hfm : f.Monic := minpoly.monic hxi
  have hd : f.natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  obtain ⟨η, hη, hηc⟩ : ∃ η > 0, ∀ r ∈ f.rootSet (PadicAlgCl p), r ≠ x₀ → η ≤ ‖x₀ - r‖ := by
    have key : ∀ s : Finset (PadicAlgCl p), ∃ η > 0, ∀ r ∈ s, r ≠ x₀ → η ≤ ‖x₀ - r‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_pos, by simp⟩
      | insert a s _ ih =>
        obtain ⟨η, hη, h⟩ := ih
        by_cases ha : a = x₀
        · refine ⟨η, hη, fun r hr hne => ?_⟩
          rcases Finset.mem_insert.mp hr with hr | hr
          · exact absurd (hr.trans ha) hne
          · exact h r hr hne
        · refine ⟨min η ‖x₀ - a‖, lt_min hη (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ha))),
            fun r hr hne => ?_⟩
          rcases Finset.mem_insert.mp hr with hr | hr
          · exact hr ▸ min_le_right _ _
          · exact (min_le_left _ _).trans (h r hr hne)
    obtain ⟨η, hη, h⟩ := key (f.rootSet (PadicAlgCl p)).toFinset
    exact ⟨η, hη, fun r hr hne => h r (Set.mem_toFinset.mpr hr) hne⟩
  set η' := min η ε with hη'def
  have hη' : 0 < η' := lt_min hη e
  set M := max ‖x₀‖ 1 with hMdef
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  set δ : ℝ := (η' / (2 * M)) ^ f.natDegree / ((f.natDegree : ℝ) + 1) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨g, hgm, hdeg, hgc⟩ :=
    Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
      (K := ℚ) (L := ℚ_[p]) (Padic.denseRange_ratCast p) hfm hδ
  have hg'm : (g.map (algebraMap ℚ ℚ_[p])).Monic := hgm.map _
  have hg'd : (g.map (algebraMap ℚ ℚ_[p])).natDegree = f.natDegree := by
    rw [hdeg]; exact hgm.natDegree_map _
  have hfx₀ : f.aeval x₀ = 0 := by rw [← hmin]; exact minpoly.aeval _ _
  obtain ⟨y₀, hy₀r, hy₀⟩ := Polynomial.exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
    (L := PadicAlgCl p) hδ hfx₀ hfm hg'm hg'd hgc (IsAlgClosed.splits _)
  have hbound : (((f.natDegree : ℝ) + 1) * δ) ^ ((f.natDegree : ℝ))⁻¹ * M = η' / 2 := by
    have h1 : ((f.natDegree : ℝ) + 1) * δ = (η' / (2 * M)) ^ f.natDegree := by
      rw [hδdef]; field_simp
    rw [h1, Real.pow_rpow_inv_natCast (by positivity) hd]
    field_simp
  have hclose : ‖x₀ - y₀‖ < η' := by
    have := hy₀.trans_eq hbound
    linarith
  have hy₀g : Polynomial.aeval y₀ (g.map (algebraMap ℚ ℚ_[p])) = 0 := (Polynomial.mem_aroots.mp hy₀r).2
  have hy₀i : IsIntegral ℚ_[p] y₀ := (Algebra.IsAlgebraic.isAlgebraic y₀).isIntegral
  have hK : x₀ ∈ (IntermediateField.adjoin ℚ_[p] {y₀}) := by
    refine IsKrasner.krasner (minpoly.irreducible hx₀i).separable (IsAlgClosed.splits _) hy₀i ?_
    intro x' hc hne
    have hr : x' ∈ f.rootSet (PadicAlgCl p) := by
      rw [← hmin]
      exact Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero hx₀i, hc.aeval_eq_zero⟩
    exact lt_of_lt_of_le hclose ((min_le_left _ _).trans (hηc x' hr (Ne.symm hne)))
  have hle : (IntermediateField.adjoin ℚ_[p] {x₀}) ≤ (IntermediateField.adjoin ℚ_[p] {y₀}) := IntermediateField.adjoin_simple_le_iff.mpr hK
  have hfin : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {y₀}) := IntermediateField.adjoin.finiteDimensional hy₀i
  have heq : (IntermediateField.adjoin ℚ_[p] {x₀}) = (IntermediateField.adjoin ℚ_[p] {y₀}) := by
    refine IntermediateField.eq_of_le_of_finrank_le hle ?_
    rw [IntermediateField.adjoin.finrank hy₀i, IntermediateField.adjoin.finrank hx₀i, hmin, ← hg'd]
    exact Polynomial.natDegree_le_natDegree (minpoly.min ℚ_[p] y₀ hg'm hy₀g)
  have hy₀x : y₀ ∈ (IntermediateField.adjoin ℚ_[p] {x₀}) := heq ▸ IntermediateField.mem_adjoin_simple_self ℚ_[p] y₀
  refine ⟨ι y₀, ?_, ?_, ?_⟩
  · have hm : ι y₀ ∈ ((IntermediateField.adjoin ℚ_[p] {x₀})).map ι := ⟨y₀, hy₀x, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at hm
    exact IntermediateField.adjoin_simple_le_iff.mpr hx hm
  · refine ⟨g, hgm.ne_zero, ?_⟩
    have h0 : Polynomial.aeval y₀ g = 0 := by
      rw [← Polynomial.aeval_map_algebraMap ℚ_[p]]; exact hy₀g
    rw [hιdef, Polynomial.aeval_algebraMap_apply, h0, map_zero]
  · rw [← map_sub, hι, norm_sub_rev]
    exact lt_of_lt_of_le hclose (min_le_right _ _)
end MumfordTateTateForms.LU
