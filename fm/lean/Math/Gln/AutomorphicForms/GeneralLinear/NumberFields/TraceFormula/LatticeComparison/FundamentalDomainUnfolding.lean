import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.Statement

open MeasureTheory Topology Filter
open scoped ComplexConjugate ENNReal InnerProductSpace Classical Pointwise

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
variable {G Λ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group Λ] [Countable Λ]
  {j : Λ →* G} {m : Measure G} {D : Set G} {h : G → ℂ}

theorem Exact.unfold [m.IsMulLeftInvariant] (hD : Exact j D) :
    (∀ f : G → ℝ≥0∞, ∫⁻ x, f x ∂m = ∑' γ, ∫⁻ x in D, f (j γ * x) ∂m) ∧
    (∀ f : G → ℂ, Integrable f m → ∫ x, f x ∂m = ∑' γ, ∫ x in D, f (j γ * x) ∂m) ∧
    (∀ D' A, Exact j D' → MeasurableSet A → (∀ γ x, j γ * x ∈ A ↔ x ∈ A) → m (A ∩ D) = m (A ∩ D')) ∧
    ∀ p : G → Prop, (∀ γ x, p (j γ * x) ↔ p x) → (∀ᵐ x ∂m.restrict D, p x) → ∀ᵐ x ∂m, p x := by
  let := MulAction.compHom G j
  have : MeasurableConstSMul Λ G := ⟨fun γ => measurable_const_mul (j γ)⟩
  have : SMulInvariantMeasure Λ G m := ⟨fun γ s _ => measure_preimage_mul m (j γ) s⟩
  have F : ∀ D, Exact j D → IsFundamentalDomain Λ D m := fun D hD => .mk' hD.1.nullMeasurableSet hD.2
  refine ⟨(F D hD).lintegral_eq_tsum'', (F D hD).integral_eq_tsum'', fun D' A h' hA hi =>
    (F D hD).measure_set_eq (F D' h') hA fun γ => Set.ext (hi γ), fun p hp h0 => ?_⟩
  rw [ae_iff] at h0 ⊢
  rw [Measure.restrict_apply' hD.1] at h0
  refine (F D hD).measure_zero_of_invariant _ (fun γ => Set.ext fun x => ?_) h0
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  exact not_congr (hp γ⁻¹ x)

theorem Exact.retract (hD : Exact j D) : ∃ r : G → G, Measurable r ∧ (∀ g, ∃ γ, r g = j γ * g) ∧
    (∀ γ g, r (j γ * g) = r g) ∧ ∀ g ∈ D, r g = g := by
  choose c hc hu using hD.2
  have key : ∀ γ g, j γ * g ∈ D → j (c g) * g = j γ * g := fun γ g hg => by rw [hu g γ hg]
  refine ⟨fun g => j (c g) * g, fun A hA => ?_, fun g => ⟨_, rfl⟩, fun γ g => ?_, fun g hg => ?_⟩
  · have : (fun g => j (c g) * g) ⁻¹' A = ⋃ γ, (j γ * ·) ⁻¹' (D ∩ A) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun hg => ⟨_, hc g, hg⟩, fun ⟨γ, h1, h2⟩ => key γ g h1 ▸ h2⟩
    rw [this]
    exact .iUnion fun γ => measurable_const_mul _ (hD.1.inter hA)
  · have := key (c (j γ * g) * γ) g (by simpa [mul_assoc] using hc (j γ * g))
    simpa [mul_assoc] using this.symm
  · simpa using key 1 g (by simpa using hg)

def Rep (j : Λ →* G) (u : Lp ℂ 2 (m.restrict D)) (f : G → ℂ) : Prop :=
  Measurable f ∧ (∀ γ g, f (j γ * g) = f g) ∧ u =ᵐ[m.restrict D] f

theorem Rep.ext {u v : Lp ℂ 2 (m.restrict D)} {f : G → ℂ} (hu : Rep j u f) (hv : Rep j v f) : u = v :=
  Lp.ext (hu.2.2.trans hv.2.2.symm)

theorem Exact.rep (hD : Exact j D) (u : Lp ℂ 2 (m.restrict D)) : ∃ f, Rep j u f := by
  obtain ⟨r, r1, -, r3, r4⟩ := hD.retract
  exact ⟨u ∘ r, (Lp.stronglyMeasurable u).measurable.comp r1, fun γ g => by simp [r3],
    (ae_restrict_mem hD.1).mono fun g hg => by simp [r4 g hg]⟩

theorem Exact.rho [m.IsMulLeftInvariant] [m.IsMulRightInvariant] (hD : Exact j D) :
    ∃ ρ : G →* (Lp ℂ 2 (m.restrict D) →L[ℂ] Lp ℂ 2 (m.restrict D)), (∀ y, star (ρ y) = ρ y⁻¹) ∧
      ∀ y u f, Rep j u f → Rep j (ρ y u) fun x => f (x * y) := by
  obtain ⟨r, r1, r2, r3, r4⟩ := hD.retract
  have mp : ∀ y, MeasurePreserving (fun x => r (x * y)) (m.restrict D) (m.restrict D) := fun y => by
    have hm : Measurable fun x => r (x * y) := r1.comp (measurable_mul_const y)
    refine ⟨hm, Measure.ext fun A hA => ?_⟩
    have hD' : Exact j ((· * y) ⁻¹' D) := ⟨measurable_mul_const y hD.1, fun g => by simpa [mul_assoc] using hD.2 (g * y)⟩
    rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA,
      hD.unfold.2.2.1 _ _ hD' (hm hA) fun γ x => by simp [mul_assoc, r3], ← measure_preimage_mul_right m y (A ∩ D)]
    congr 1
    ext x
    exact and_congr_left fun hx => by simp [r4 _ hx]
  let T := fun y => Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (mp y)
  have hT : ∀ y u f, Rep j u f → Rep j (T y u) fun x => f (x * y) := fun y u f hf => by
    refine ⟨hf.1.comp (measurable_mul_const y), fun γ g => by simp [mul_assoc, hf.2.1], ?_⟩
    refine (Lp.coeFn_compMeasurePreserving u (mp y)).trans (((mp y).quasiMeasurePreserving.ae hf.2.2).mono fun x hx => ?_)
    obtain ⟨γ, e⟩ := r2 (x * y)
    exact hx.trans (by rw [e, hf.2.1])
  have T1 : ∀ u, T 1 u = u := fun u => by
    obtain ⟨f, hf⟩ := hD.rep u
    exact Rep.ext (by simpa using hT 1 u f hf) hf
  have T2 : ∀ y z u, T (y * z) u = T y (T z u) := fun y z u => by
    obtain ⟨f, hf⟩ := hD.rep u
    exact (hT _ u f hf).ext (by simpa [mul_assoc] using hT y _ _ (hT z u f hf))
  refine ⟨⟨⟨fun y => (T y).toContinuousLinearMap, ContinuousLinearMap.ext T1⟩, fun y z => ContinuousLinearMap.ext (T2 y z)⟩,
    fun y => ?_, hT⟩
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v => ?_).symm
  change ⟪T y⁻¹ u, v⟫_ℂ = ⟪u, T y v⟫_ℂ
  rw [← (T y).inner_map_map, ← T2, mul_inv_cancel, T1]

end GeneralLinearForms.JacquetLanglandsSteinberg
