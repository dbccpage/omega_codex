import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.StableSubspaceBasis

namespace AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_basis_adapted_to_subspace {K V : Type} [Field K] [AddCommGroup V] [Module K V] {m1 m2 : ℕ} (P : ℤ → V → Prop)
    (u : Fin m1 → V) (v : Fin m2 → V) (ku : Fin m1 → ℤ) (kv : Fin m2 → ℤ) (hu : LinearIndependent K u)
    (hPu : ∀ i, P (ku i) (u i)) (hPv : ∀ i, P (kv i) (v i))
    (hle : Submodule.span K (Set.range u) ≤ Submodule.span K (Set.range v)) :
    ∃ (m : ℕ) (f : Fin m → V) (k : Fin m → ℤ) (I : Finset (Fin m)), (∀ i, P (k i) (f i)) ∧ LinearIndependent K f ∧
      Submodule.span K (Set.range f) = Submodule.span K (Set.range v) ∧
      Submodule.span K (f '' I) = Submodule.span K (Set.range u) := by
  classical
  have h0 : LinearIndepOn K (Sum.elim u v) (Set.range Sum.inl) :=
    (linearIndepOn_range_iff Sum.inl_injective _).2 hu
  obtain ⟨b, -, h1, h2, h3⟩ := exists_linearIndepOn_extension h0 (Set.subset_univ _)
  let e := (Fintype.equivFin b).symm
  refine ⟨_, fun i => Sum.elim u v (e i), fun i => Sum.elim ku kv (e i),
    Finset.univ.filter fun i => (e i).1 ∈ Set.range Sum.inl, fun i => ?_,
    h3.linearIndependent.comp e e.injective, le_antisymm ?_ ?_, ?_⟩
  · show P (Sum.elim ku kv (e i).1) (Sum.elim u v (e i).1)
    rcases (e i).1 with j | j
    · exact hPu j
    · exact hPv j
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    show Sum.elim u v (e i).1 ∈ _
    rcases (e i).1 with j | j
    · exact hle (Submodule.subset_span ⟨j, rfl⟩)
    · exact Submodule.subset_span ⟨j, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_mono ?_ (h2 ⟨Sum.inr i, trivial, rfl⟩)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨e.symm ⟨j, hj⟩, by simp⟩
  · congr 1
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hi).2
      exact ⟨j, by show _ = Sum.elim u v (e i).1; rw [← hj]; rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨e.symm ⟨Sum.inl j, h1 ⟨j, rfl⟩⟩, by simp, by simp⟩

theorem exists_weight_basis_adapted_to_stable_subspace (X : Type) (a : padicInertiaSubgroup p → X → X) (H : Subgroup (padicInertiaSubgroup p))
    (E E' : Submodule ℂ_[p] (X → ℂ_[p])) (hfd : FiniteDimensional ℂ_[p] E) (hE : E ≤ WeightFunctionSpan p a H Set.univ)
    (hle : E' ≤ E) (hs : ∀ σ ∈ H, ∀ f ∈ E, (fun y : X => σ⁻¹ • f (a σ y)) ∈ E)
    (hs' : ∀ σ ∈ H, ∀ f ∈ E', (fun y : X => σ⁻¹ • f (a σ y)) ∈ E') :
    ∃ (m : ℕ) (f : Fin m → X → ℂ_[p]) (k : Fin m → ℤ) (I : Finset (Fin m)),
      (∀ i, AbsoluteGrothendieck.SenOperatorOnFunctions.WtA p a H (k i) (f i)) ∧ LinearIndependent ℂ_[p] f ∧
      Submodule.span ℂ_[p] (Set.range f) = E ∧ Submodule.span ℂ_[p] (f '' I) = E' := by
  obtain ⟨m2, v, kv, hv, -, rfl⟩ := WeightLinearAlgebra.stableSubspaceWeightBasis_holds p X a H _ E hfd hE hs
  obtain ⟨m1, u, ku, hu, hu', rfl⟩ := WeightLinearAlgebra.stableSubspaceWeightBasis_holds p X a H _ E' (Submodule.finiteDimensional_of_le hle)
    (hle.trans hE) hs'
  exact exists_basis_adapted_to_subspace (fun k f => AbsoluteGrothendieck.SenOperatorOnFunctions.WtA p a H k f) u v ku kv hu' (fun i => (hu i).2) (fun i => (hv i).2) hle

theorem mem_span_image_iff_exists_supported_coeffs {K V : Type} [Field K] [AddCommGroup V] [Module K V] {m : ℕ} (f : Fin m → V)
    (I : Finset (Fin m)) (x : V) :
    x ∈ Submodule.span K (f '' I) ↔ ∃ c : Fin m → K, (∀ i ∉ I, c i = 0) ∧ x = ∑ i, c i • f i := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).1 hx
    refine ⟨fun i => if i ∈ I then c i else 0, fun i hi => if_neg hi, ?_⟩
    rw [← hc]
    simp [ite_smul, Finset.sum_ite_mem]
  · rintro ⟨c, hc, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ I
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · simp [hc i hi]

end
end AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
