import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.UnitaryTraceFormula.CocompactLatticeTrace
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.UnitaryTraceFormula.AdmissibleUnitary
noncomputable section
open Filter Topology MeasureTheory Submodule
open scoped Pointwise ComplexConjugate
set_option linter.unusedSectionVars false
namespace ArtinSoluble.X.A12.DefiniteUnitaryTraceFormula
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Γ K : Subgroup G}

variable (Γ) in
def rep : Representation ℂ G (aut Γ) := rt.subrepresentation (aut Γ) fun g _ m =>
  ⟨⟨(rt_mem_fins m.2 g).1, fun γ x => by simpa [mul_assoc] using m.1.2 γ (x * g)⟩, rt_mem_fins m.2 g⟩

variable (H : Good Γ K)
include H

theorem Good.finiteDim (a : aut Γ) : FiniteDimensional ℂ (span ℂ (.range fun u : K => rep Γ u a)) :=
  Module.Finite.iff_fg.2 (fg_of_fg_map_injective _ (aut Γ).injective_subtype (by rw [map_span, ← Set.range_comp]; exact fg_span_rt_of_isCompact a.2.2 H.compact))

theorem Good.classes : ∃ t : Finset G, ∀ g : G, ∃ (γ : Γ) (x : t) (u : K), x.1 * u = γ * g := by
  obtain ⟨C, c, h⟩ := H.cocompact
  obtain ⟨t, -, ht⟩ := c.elim_nhds_subcover (· • (K : Set G)) fun x _ => (H.isOpen.smul x).mem_nhds ⟨1, K.one_mem, mul_one x⟩
  exact ⟨t, fun g => let ⟨γ, m⟩ := h g; let ⟨x, a, u, b, e⟩ := Set.mem_iUnion₂.1 (ht m); ⟨γ, ⟨x, a⟩, ⟨u, b⟩, e⟩⟩

theorem Good.admissible (a : aut Γ) : ∃ B : Submodule ℂ (aut Γ), FiniteDimensional ℂ B ∧
    ∀ L : aut Γ →ₗ[ℂ] aut Γ, (∀ (u : K) b, L (rep Γ u b) = rep Γ u (L b)) → L a ∈ B := by
  obtain ⟨t, h⟩ := H.classes
  choose γ x u e using h
  have := H.finiteDim a
  set W := span ℂ (.range fun u : K => rep Γ u a)
  let Ψ : (t → Module.Dual ℂ W) →ₗ[ℂ] G → ℂ := ⟨⟨fun l g => l (x g) ⟨_, subset_span ⟨u g, rfl⟩⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨Ψ.range.comap (aut Γ).subtype, Module.Finite.iff_fg.2 (fg_of_fg_map_injective _ (aut Γ).injective_subtype
    ((fg_range Ψ).of_le (Submodule.map_comap_le _ _))), fun L h => ⟨fun y => LinearMap.proj y.1 ∘ₗ (aut Γ).subtype ∘ₗ L ∘ₗ W.subtype, funext fun g => ?_⟩⟩
  show (L (rep Γ (u g) a)).1 (x g) = (L a).1 g
  rw [h, ← (L a).2.1.2 (γ g) g, ← e]; rfl

variable [T2Space G]
theorem Good.discrete : DiscreteTopology Γ := discreteTopology_of_isOpen_singleton_one
  (isOpen_singleton_of_finite_mem_nhds (1 : Γ) ((H.isOpen.preimage continuous_subtype_val).mem_nhds K.one_mem) (H.finite _ H.compact))

variable [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] {D : Set G}
  [Countable Γ] (hD : IsFundamentalDomain Γ D μ)
include hD

theorem Good.integral_mul_right_eq {φ : G → ℂ} (m : φ ∈ conts Γ) (u : G) : ∫ g in D, φ (g * u) ∂μ = ∫ g in D, φ g ∂μ := by
  obtain ⟨c, e⟩ : ∃ c : NNReal, μ.map (· * u) = c • μ := ⟨_, Measure.isMulLeftInvariant_eq_smul _ μ⟩
  have hD' : IsFundamentalDomain Γ ((· * u) ⁻¹' D) μ :=
    hD.preimage_of_equiv (quasiMeasurePreserving_mul_right μ u) Function.bijective_id fun γ g => mul_assoc γ.1 g u
  have key (φ : G → ℂ) (m : φ ∈ conts Γ) : ∫ g in D, φ (g * u) ∂μ = (c : ℝ) * ∫ g in D, φ g ∂μ := by
    rw [hD.setIntegral_eq hD' (f := fun g => φ (g * u)) fun γ g => (congrArg φ (mul_assoc γ.1 g u)).trans (m.2 γ _),
      ← (measurableEmbedding_mulRight u).setIntegral_map φ, e, Measure.restrict_smul, integral_smul_nnreal_measure]; rfl
  rw [key φ m, (mul_eq_right₀ ?_).1 (key 1 (one_mem _)).symm, one_mul]
  simp [measureReal_eq_zero_iff (H.volume hD), hD.measure_ne_zero (NeZero.ne μ)]

theorem Good.semisimple : ComplementedLattice (Subrepresentation (rep Γ)) := by
  have m (a b : aut Γ) : (fun g => conj (a.1 g) * b.1 g) ∈ conts Γ := ⟨a.2.1.1.star.mul b.2.1.1, fun γ g => by simp only [a.2.1.2, b.2.1.2]⟩
  have I (a b) := H.integrable hD (m a b)
  have sq (z : ℂ) : RCLike.re (conj z * z) = Complex.normSq z := by simp [Complex.normSq_apply]
  have pos (a : aut Γ) (g) : 0 ≤ RCLike.re (conj (a.1 g) * a.1 g) := sq _ ▸ Complex.normSq_nonneg _
  refine complemented _ K
    { inner a b := ∫ g in D, conj (a.1 g) * b.1 g ∂μ
      conj_inner_symm a b := by simp [← integral_conj, mul_comm]
      re_inner_nonneg a := (integral_nonneg (pos a)).trans_eq (integral_re (I a a))
      add_left a b d := by simpa [add_mul] using integral_add (I a d) (I b d)
      smul_left a b z := by simp [mul_assoc, integral_const_mul]
      definite a z := ?_ } (fun u a b => H.integral_mul_right_eq hD (m a b) u) H.finiteDim H.admissible
  have e := ae_iff.1 ((integral_eq_zero_iff_of_nonneg (pos a) (I a a).re).1 ((integral_re (I a a)).trans (congrArg RCLike.re z)))
  simp only [sq, Pi.zero_apply, map_eq_zero] at e
  have o : IsOpen {g | ¬ a.1 g = 0} := a.2.1.1.isOpen_support
  rw [Measure.restrict_apply o.measurableSet] at e
  exact Subtype.ext (Function.support_eq_empty_iff.1 (o.eq_empty_of_measure_zero (hD.measure_zero_of_invariant _
    (fun γ => Set.ext fun g => Set.mem_smul_set_iff_inv_smul_mem.trans (not_congr (a.2.1.2 γ⁻¹ g).congr_left)) e)))

end ArtinSoluble.X.A12.DefiniteUnitaryTraceFormula
