import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical

theorem isAlgClosed_of_denseRange_of_complete {K L : Type} [Field K] [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [Algebra K L]
    (hi : DenseRange (algebraMap K L)) [IsAlgClosed K] : IsAlgClosed L := by
  apply IsAlgClosed.of_exists_root
  intro f fmon firr
  have f0 : f.natDegree ≠ 0 := (Irreducible.natDegree_pos firr).ne'
  let F := f.SplittingField
  let : NormedField F := spectralNorm.normedField L F
  let : NormedAlgebra L F := spectralNorm.normedAlgebra L F
  obtain ⟨a, fa0⟩ : ∃ a : F, f.aeval a = 0 := by
    refine ⟨rootOfSplits (SplittingField.splits f) (by simpa using degree_ne_of_natDegree_ne f0), ?_⟩
    rw [← eval_map_algebraMap]
    exact eval_rootOfSplits (Polynomial.SplittingField.splits f) (by simpa using degree_ne_of_natDegree_ne f0)
  have hc : IsClosed (Set.range (algebraMap L F)) := (algebraMap_isometry L F).isClosedEmbedding.isClosed_range
  have ha : a ∈ Set.range (algebraMap L F) := by
    rw [← hc.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    have hε : (δ / (max ‖a‖ 1)) ^ f.natDegree / (f.natDegree + 1) > 0 := by positivity
    obtain ⟨g, gmon, gdeg, gc⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hi fmon hε
    obtain ⟨b, hb, hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
      hε fa0 fmon (gmon.map _) (gdeg ▸ (g.natDegree_map _)) gc
      (by simpa [Polynomial.map_map] using (IsAlgClosed.splits g).map ((algebraMap L F).comp _))
    refine ⟨b, ?_, ?_⟩
    · rw [Polynomial.aroots_def, Splits.roots_map ((IsAlgClosed.splits g).map _), Multiset.mem_map] at hb
      obtain ⟨c, _, hc⟩ := hb
      exact ⟨c, hc⟩
    · rw [dist_eq_norm]
      rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
        ← Real.rpow_mul (div_pos hδ (by positivity)).le, mul_inv_cancel₀] at hab
      · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : (max ‖a‖ 1) > 0).ne'] using hab
      · simp [f0]
      · positivity
  obtain ⟨c, rfl⟩ := ha
  refine ⟨c, (algebraMap L F).injective ?_⟩
  rw [aeval_algebraMap_apply] at fa0
  simpa using fa0

theorem isUltrametricDist_completion₃ (K : Type) [NormedField K] [IsUltrametricDist K] : IsUltrametricDist (UniformSpace.Completion K) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  refine UniformSpace.Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) fun a b => ?_
  rw [← UniformSpace.Completion.coe_add]
  simpa using IsUltrametricDist.norm_add_le_max a b

theorem exists_isometry_complete_isAlgClosed (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    ∃ (F : Type) (_ : NormedField F) (_ : IsUltrametricDist F) (_ : CompleteSpace F) (_ : IsAlgClosed F) (e : K →+* F), ∀ x, ‖e x‖ = ‖x‖ := by
  let A := AlgebraicClosure K
  let : NormedField A := spectralNorm.normedField K A
  let : NormedAlgebra K A := spectralNorm.normedAlgebra K A
  have : IsUltrametricDist A := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (isNonarchimedean_spectralNorm (K := K) (L := A))
  let F := UniformSpace.Completion A
  have := isUltrametricDist_completion₃ A
  let e : K →+* F := (UniformSpace.Completion.coeRingHom (α := A)).comp (algebraMap K A)
  have he : ∀ x, ‖e x‖ = ‖x‖ := fun x => by
    show ‖((algebraMap K A x : A) : F)‖ = _
    rw [UniformSpace.Completion.norm_coe, norm_algebraMap']
  have hc : IsAlgClosed F := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    let : NontriviallyNormedField F := ⟨⟨e x, by rwa [he]⟩⟩
    let : Algebra A F := (UniformSpace.Completion.coeRingHom (α := A)).toAlgebra
    exact isAlgClosed_of_denseRange_of_complete (K := A) UniformSpace.Completion.denseRange_coe
  exact ⟨F, inferInstance, inferInstance, inferInstance, hc, e, he⟩

theorem exists_complete_isAlgClosed_of_nontrivial_norm (K : Type) [NormedField K] [IsUltrametricDist K] (w : K) (h0 : 0 < ‖w‖) (h1 : ‖w‖ < 1) :
    ∃ (F : Type) (_ : NormedField F) (_ : IsUltrametricDist F) (_ : CompleteSpace F) (_ : IsAlgClosed F) (e : K →+* F), ∀ x, ‖e x‖ = ‖x‖ := by
  have := isUltrametricDist_completion₃ K
  let : NontriviallyNormedField (UniformSpace.Completion K) := ⟨⟨((w⁻¹ : K) : UniformSpace.Completion K), by
    rw [UniformSpace.Completion.norm_coe, norm_inv]; exact (one_lt_inv₀ h0).2 h1⟩⟩
  obtain ⟨F, a, b, c, d, e, he⟩ := exists_isometry_complete_isAlgClosed (UniformSpace.Completion K)
  exact ⟨F, a, b, c, d, e.comp UniformSpace.Completion.coeRingHom, fun x => (he _).trans (UniformSpace.Completion.norm_coe x)⟩
end ProPGrothendieck.SurfaceActionLimitTower.A
