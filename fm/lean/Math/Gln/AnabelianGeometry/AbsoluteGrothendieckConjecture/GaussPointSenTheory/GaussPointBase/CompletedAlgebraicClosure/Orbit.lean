import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedAlgebraicClosure.Construction

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.GaussPointSenTheory.Stmt UniformSpace

noncomputable section

section Orbit

variable (H : Type) [NontriviallyNormedField H] [IsUltrametricDist H] [CompleteSpace H]
  [CharZero H]

theorem finiteDimensional_adjoin_ultrametricAlgClosure (z : ultrametricAlgClosure H) : FiniteDimensional H (IntermediateField.adjoin H {z}) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)

theorem continuous_orbit_ultrametricAlgClosure (x : ultrametricAlgClosure H) : Continuous fun σ : ultrametricAbsGaloisGroup H => σ x := by
  have := finiteDimensional_adjoin_ultrametricAlgClosure H x
  have hU := (IntermediateField.adjoin H {x}).fixingSubgroup_isOpen
  refine continuous_iff_continuousAt.2 fun σ => ?_
  have hmem : ∀ᶠ τ in nhds σ, τ x = σ x := by
    refine Filter.mem_of_superset ((hU.leftCoset σ).mem_nhds ?_) ?_
    · rw [mem_leftCoset_iff, inv_mul_cancel]; exact one_mem _
    · intro τ hτ
      have h := (IntermediateField.mem_fixingSubgroup_iff _ _).1 ((mem_leftCoset_iff σ).1 hτ) x
        (IntermediateField.mem_adjoin_simple_self H x)
      calc τ x = σ ((σ⁻¹ * τ) x) := by
            rw [AlgEquiv.mul_apply]; exact (AlgEquiv.apply_symm_apply σ (τ x)).symm
        _ = σ x := by rw [h]
  exact (continuousAt_const (y := σ x)).congr (hmem.mono fun τ h => h.symm)

theorem completedAlgClosure_smul_sub (σ : ultrametricAbsGaloisGroup H) (x y : ultrametricAlgClosureCompletion H) : σ • x - σ • y = σ • (x - y) :=
  (map_sub (completedGaloisAction H σ) x y).symm

theorem completedAlgClosure_continuous_orbit (x : ultrametricAlgClosureCompletion H) : Continuous fun σ : ultrametricAbsGaloisGroup H => σ • x := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt x hε
  refine ⟨fun σ => ((σ y : ultrametricAlgClosure H) : ultrametricAlgClosureCompletion H),
    (Completion.continuous_coe (ultrametricAlgClosure H)).comp (continuous_orbit_ultrametricAlgClosure H y), fun σ => hεu ?_⟩
  show dist (σ • x) ((σ y : ultrametricAlgClosure H) : ultrametricAlgClosureCompletion H) < ε
  rw [← completedAlgClosure_smul_coe, dist_eq_norm, completedAlgClosure_smul_sub, completedAlgClosure_norm_smul, ← dist_eq_norm]
  exact hy

theorem isAlgebraic_coe_ultrametricAlgClosure (z : ultrametricAlgClosure H) :
    IsAlgebraic (toCompletedAlgClosure H).fieldRange ((z : ultrametricAlgClosure H) : ultrametricAlgClosureCompletion H) := by
  obtain ⟨q, hq0, hqz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := H) z
  refine ⟨q.map (toCompletedAlgClosure H).rangeRestrictField,
    (Polynomial.map_ne_zero_iff (toCompletedAlgClosure H).rangeRestrictField.injective).2 hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have e1 : (algebraMap (toCompletedAlgClosure H).fieldRange (ultrametricAlgClosureCompletion H)).comp (toCompletedAlgClosure H).rangeRestrictField =
      (Completion.coeRingHom : ultrametricAlgClosure H →+* ultrametricAlgClosureCompletion H).comp (algebraMap H (ultrametricAlgClosure H)) :=
    RingHom.ext fun _ => rfl
  rw [e1]
  change Polynomial.eval₂ _ (Completion.coeRingHom z) q = 0
  rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hqz, map_zero]

theorem exists_isAlgebraic_norm_sub_lt (x : ultrametricAlgClosureCompletion H) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : ultrametricAlgClosureCompletion H, IsAlgebraic (toCompletedAlgClosure H).fieldRange y ∧ ‖x - y‖ < ε := by
  obtain ⟨z, hz⟩ := Completion.denseRange_coe.exists_dist_lt x hε
  exact ⟨_, isAlgebraic_coe_ultrametricAlgClosure H z, by rw [← dist_eq_norm]; exact hz⟩

theorem exists_coe_eq_of_isAlgebraic (y : ultrametricAlgClosureCompletion H) (hy : IsAlgebraic (toCompletedAlgClosure H).fieldRange y) :
    ∃ z : ultrametricAlgClosure H, (z : ultrametricAlgClosureCompletion H) = y := by
  set R := (Completion.coeRingHom : ultrametricAlgClosure H →+* ultrametricAlgClosureCompletion H).fieldRange with hR
  have hKR : (toCompletedAlgClosure H).fieldRange ≤ R := by
    rintro _ ⟨a, rfl⟩; exact ⟨algebraMap H (ultrametricAlgClosure H) a, rfl⟩
  have : IsAlgClosed R := IsAlgClosed.of_ringEquiv (ultrametricAlgClosure H) R
    (Completion.coeRingHom : ultrametricAlgClosure H →+* ultrametricAlgClosureCompletion H).rangeRestrictFieldEquiv
  have hyR : IsAlgebraic R y := by
    obtain ⟨q, hq0, hqy⟩ := hy
    refine ⟨q.map (Subfield.inclusion hKR),
      (Polynomial.map_ne_zero_iff (Subfield.inclusion hKR).injective).2 hq0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hqy
  have hdeg : (minpoly R y).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible R (minpoly.irreducible hyR.isIntegral))
  obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.1 hdeg
  obtain ⟨z, hz⟩ := r.2
  exact ⟨z, hz.trans hr⟩

theorem isOpen_setOf_smul_eq_of_isAlgebraic_completedAlgClosure (y : ultrametricAlgClosureCompletion H) (hy : IsAlgebraic (toCompletedAlgClosure H).fieldRange y) :
    IsOpen {σ : ultrametricAbsGaloisGroup H | σ • y = y} := by
  obtain ⟨z, rfl⟩ := exists_coe_eq_of_isAlgebraic H y hy
  have := finiteDimensional_adjoin_ultrametricAlgClosure H z
  have := Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin H {z}).fixingSubgroup)
    (H₂ := MulAction.stabilizer (ultrametricAbsGaloisGroup H) (z : ultrametricAlgClosureCompletion H)) (fun σ hσ => (completedAlgClosure_smul_coe H σ z).trans (congrArg _
      ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ z
          (IntermediateField.mem_adjoin_simple_self H z))))
    (IntermediateField.fixingSubgroup_isOpen _)
  exact this

end Orbit

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
