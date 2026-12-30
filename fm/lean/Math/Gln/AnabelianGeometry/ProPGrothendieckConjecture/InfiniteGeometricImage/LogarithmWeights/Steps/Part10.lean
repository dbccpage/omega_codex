import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LeafStatements

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
theorem logarithmWeights_ph_holds : WeightSignsExist := by
  intro k _ _ _ α β _ a0 b0 h
  have f : ∀ {I : Type} (v : I → k) (w : I → ℝ), LinearIndependent ℚ v → ∃ φ : k →+ ℝ, (∀ i, φ (v i) = w i) ∧ ∀ (q : ℚ) x, φ (q * x) = q * φ x := fun v w i =>
    (((Module.Basis.span i).constr ℚ w).exists_extend).elim fun φ e => ⟨φ.toAddMonoidHom, fun j => ((congrArg φ (Module.Basis.coe_span_apply i j).symm).trans (LinearMap.congr_fun e _)).trans (Module.Basis.constr_basis ..),
      fun q x => by simpa [Rat.smul_def] using φ.map_smul q x⟩
  by_cases o : ∃ q : ℚ, q • α = β
  · obtain ⟨q, rfl⟩ := o
    obtain ⟨φ, u, v⟩ := f (fun _ : Unit => α) (fun _ => -1) (linearIndependent_unique_iff.2 a0)
    rw [Rat.smul_def] at *
    refine ⟨φ, by simp [u ()], ?_⟩
    rw [v, u ()]
    rcases lt_trichotomy q 0 with l | rfl | l
    · exact .inl (by simpa using l)
    · simp at b0
    refine .inr ⟨by simpa using l, (lt_trichotomy q 1).elim (fun l => .inr (by simpa using (Rat.cast_lt (K := ℝ)).2 l)) (·.elim (fun e => .inl (by simp [e])) fun l => (h (q - 1)⁻¹ (inv_nonneg.2 (sub_nonneg.2 l.le)) ?_).elim)⟩
    have : (q - 1 : k) ≠ 0 := by exact_mod_cast sub_ne_zero.2 l.ne'
    push_cast
    field_simp
  obtain ⟨φ, u, -⟩ := f ![α, β] ![-1, 1] ((LinearIndependent.pair_iff' a0).2 (not_exists.1 o))
  exact ⟨φ, (u 0).trans_lt (by simp), .inl (one_pos.trans_eq (u 1).symm)⟩
end ProPGrothendieck.SO.P
