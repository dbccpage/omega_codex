import Gln.ArtinConjecture.GaloisFields.LocalFields.KrasnerGlobalization.WeilGroupDegrees
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Polynomial
open scoped IntermediateField Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.KrasnerLocalFields
open LocalCorrespondence LocalCorrespondence.LF

theorem krasner_exists_root_adjoin_eq (x : LF) (a : x.Kb) : ∃ g₀ : x.F[X], g₀.Monic ∧ g₀.natDegree = (minpoly x.K a).natDegree ∧
    ∃ β : x.Kb, aeval β (g₀.map (algebraMap x.F x.K)) = 0 ∧ x.K⟮a⟯ = x.K⟮β⟯ := by
  have := LocalCorrespondence.KrasnerRootRange.charZero x
  let K := x.K
  let Ω := x.Kb
  let _ : NontriviallyNormedField Ω := spectralNorm.nontriviallyNormedField K Ω
  let _ : NormedAlgebra K Ω := spectralNorm.normedAlgebra K Ω
  have : IsKrasner K Ω := IsKrasner.of_completeSpace K Ω
  have hi : ∀ u : Ω, IsIntegral K u := fun u => Algebra.IsIntegral.isIntegral u
  set P := minpoly K a with hPdef
  have hm : P.Monic := minpoly.monic (hi a)
  have hP : Irreducible P := minpoly.irreducible (hi a)
  have hn : 0 < P.natDegree := minpoly.natDegree_pos (hi a)
  have hα : aeval a P = 0 := minpoly.aeval K a
  let R := (P.aroots Ω).toFinset.erase a
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ α' ∈ R, δ ≤ ‖a - α'‖ := by
    by_cases hR : R.Nonempty
    · refine ⟨R.inf' hR fun α' => ‖a - α'‖, (Finset.lt_inf'_iff hR).2 fun α' h => norm_pos_iff.2
        (sub_ne_zero.2 (Finset.ne_of_mem_erase h).symm), fun α' h => Finset.inf'_le _ h⟩
    · exact ⟨1, one_pos, fun α' h => (hR ⟨α', h⟩).elim⟩
  obtain ⟨ε, hε0, hε⟩ := SimpleTraceFormula.BrauerLocalSplitting.small_eps (d := P.natDegree) hn hδ0 (lt_max_of_lt_right one_pos : (0:ℝ) < max ‖a‖ 1)
  obtain ⟨g₀, hg₀m, hg₀d, hg₀c⟩ := Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
    (K := x.F) (L := K) (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap x.F x.v) hm hε0
  set g := g₀.map (algebraMap x.F K)
  have hgm : g.Monic := hg₀m.map _
  have hgd : g.natDegree = P.natDegree := by rw [natDegree_map, hg₀d]
  obtain ⟨β, hβ, hαβ⟩ := Polynomial.exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε0 hα hm hgm hgd hg₀c
    (IsAlgClosed.splits _)
  have hβg : aeval β g = 0 := (mem_aroots.1 hβ).2
  have hαK : a ∈ K⟮β⟯ := IsKrasner.krasner (by rw [← hPdef]; exact hP.separable) (IsAlgClosed.splits _) (hi β)
    fun α' hc hne => by
      have h1 : aeval α' P = 0 := by rw [hPdef, hc]; exact minpoly.aeval K α'
      have h2 : α' ∈ R := Finset.mem_erase.2 ⟨Ne.symm hne, Multiset.mem_toFinset.2 (mem_aroots.2 ⟨hm.ne_zero, h1⟩)⟩
      exact (hαβ.trans hε).trans_le (hδ α' h2)
  refine ⟨g₀, hg₀m, hg₀d.symm, β, hβg, ?_⟩
  have := IntermediateField.adjoin.finiteDimensional (hi β)
  refine IntermediateField.eq_of_le_of_finrank_le (IntermediateField.adjoin_simple_le_iff.2 hαK) ?_
  rw [IntermediateField.adjoin.finrank (hi _), IntermediateField.adjoin.finrank (hi _), ← hPdef, ← hgd]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ hβg) hgm.ne_zero

section
variable {x y : LF}

def conj (e : Ext x y) : (y.Kb ≃ₐ[y.K] y.Kb) →* (x.Kb ≃ₐ[x.K] x.Kb) where
  toFun c :=
    { e.b.trans (c.toRingEquiv.trans e.b.symm) with
      commutes' := fun a => by
        show e.b.symm (c (e.b (algebraMap x.K x.Kb a))) = algebraMap x.K x.Kb a
        rw [e.comm, c.commutes, ← e.comm, RingEquiv.symm_apply_apply] }
  map_one' := by ext z; show e.b.symm (e.b z) = z; exact e.b.symm_apply_apply z
  map_mul' c d := by
    ext z
    show e.b.symm ((c * d) (e.b z)) = e.b.symm (c (e.b (e.b.symm (d (e.b z)))))
    rw [RingEquiv.apply_symm_apply]; rfl

theorem conj_apply (e : Ext x y) (c : y.Kb ≃ₐ[y.K] y.Kb) (z : x.Kb) : conj e c z = e.b.symm (c (e.b z)) := rfl

theorem conj_cont (e : Ext x y) : Continuous (conj e) := by
  have := LocalCorrespondence.KrasnerRootRange.charZero x
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro A hA
  obtain ⟨E, hE, hEA⟩ := (krullTopology_mem_nhds_one_iff x.K x.Kb A).1 hA
  obtain ⟨γ, hγ⟩ := Field.exists_primitive_element x.K E
  have hE' : E = x.K⟮(γ : x.Kb)⟯ := by
    rw [← IntermediateField.lift_adjoin_simple, hγ, IntermediateField.lift_top]
  have hint : IsIntegral y.K (e.b γ) := Algebra.IsIntegral.isIntegral _
  have : FiniteDimensional y.K y.K⟮e.b γ⟯ := IntermediateField.adjoin.finiteDimensional hint
  refine Filter.mem_map.2 (Filter.mem_of_superset ((IntermediateField.fixingSubgroup_isOpen y.K⟮e.b γ⟯).mem_nhds (one_mem _)) ?_)
  intro c hc
  show conj e c ∈ A
  apply hEA
  have hc' : c (e.b γ) = e.b γ :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hc _ (IntermediateField.mem_adjoin_simple_self _ _)
  have hfix : conj e c γ = γ := by rw [conj_apply, hc', RingEquiv.symm_apply_apply]
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => ?_
  rw [hE'] at hz
  exact fix_adjoin (conj e c) _ hfix hz

end
end ArtinGaloisProofs.KrasnerLocalFields
