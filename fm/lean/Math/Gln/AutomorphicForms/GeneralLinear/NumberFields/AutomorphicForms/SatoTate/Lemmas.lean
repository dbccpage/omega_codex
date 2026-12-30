import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Defs

open NumberField Filter Matrix ComplexConjugate MeasureTheory TopologicalSpace
open ModelCorollaries.Statement (HasMean CuspFormAnyRank Rep Corresponds Forward mat mat_inv mat_apply)
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean)
open scoped ComplexOrder

noncomputable section
namespace GeneralLinearForms.Link.ST

section
variable {d : ℕ} (U : unitaryGroup (Fin d) ℂ)

theorem trace_sub_scalar (c : ℂ) : ((U.1 - c • 1) * (U.1 - c • 1)ᴴ).trace = d - conj c * U.1.trace - c * conj U.1.trace + c * conj c * d := by
  have h : U.1 * U.1ᴴ = 1 := U.2.2
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, h, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, trace_sub, trace_smul, trace_one, trace_conjTranspose, Fintype.card_fin, smul_eq_mul, RCLike.star_def]
  ring

theorem eq_one_of_trace (h : U.1.trace = d) : U = 1 := by
  have := trace_sub_scalar U 1
  rw [h] at this
  simp only [map_one, map_natCast, one_mul, one_smul] at this
  have z : ((U.1 - 1) * (U.1 - 1)ᴴ).trace = 0 := by rw [this]; ring
  exact Subtype.ext (sub_eq_zero.1 (trace_mul_conjTranspose_self_eq_zero_iff.1 z))

theorem scalar_iff_traceNormSq_eq : Scalar U.1 ↔ traceNormSq U = (d : ℂ) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun _ => by simp [traceNormSq, Matrix.trace], fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  have ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · rintro ⟨c, e⟩
    have h : U.1 * U.1ᴴ = 1 := U.2.2
    have k : c * conj c = 1 := by
      have := congr(($h).trace)
      simp only [e, conjTranspose_smul, conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul, trace_one, Fintype.card_fin,
        smul_eq_mul, RCLike.star_def] at this
      apply mul_right_cancel₀ ne; linear_combination this
    simp only [traceNormSq, e, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, map_mul, map_natCast]
    linear_combination (d : ℂ) ^ 2 * k
  · intro h
    refine ⟨U.1.trace / d, sub_eq_zero.1 (trace_mul_conjTranspose_self_eq_zero_iff.1 ?_)⟩
    rw [trace_sub_scalar]
    simp only [map_div₀, map_natCast]
    unfold traceNormSq at h
    field_simp
    linear_combination -h

theorem roots_smul (z : ℂ) : (z • U.1).charpoly.roots = U.1.charpoly.roots.map (z * ·) := by
  obtain ⟨V, x, e⟩ := LanglandsGroupTheory.Forms.exists_diagonal U.2
  have : z • U.1 = V.1 * diagonal (fun i => z * x i) * star V.1 := by
    rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]; rfl
  rw [this, e, LanglandsGroupTheory.Forms.roots_conj V.2.1, LanglandsGroupTheory.Forms.roots_conj V.2.1, Multiset.map_map]; rfl

theorem scalar_iff_roots : Scalar U.1 ↔ ∀ z ∈ U.1.charpoly.roots, ∀ w ∈ U.1.charpoly.roots, z = w := by
  constructor
  · rintro ⟨c, e⟩
    have : U.1.charpoly.roots = Finset.univ.val.map fun _ : Fin d => c := by
      rw [← LanglandsGroupTheory.Forms.roots_conj (V := 1) (by simp), e]; simp [smul_one_eq_diagonal]
    rw [this]
    intro z hz w hw
    obtain ⟨_, _, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨_, _, rfl⟩ := Multiset.mem_map.1 hw
    rfl
  · intro h
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, Subsingleton.elim ..⟩
    obtain ⟨V, x, e⟩ := LanglandsGroupTheory.Forms.exists_diagonal U.2
    rw [e, LanglandsGroupTheory.Forms.roots_conj V.2.1] at h
    obtain ⟨c, rfl⟩ : ∃ c, x = fun _ => c := ⟨x ⟨0, hd⟩, funext fun i => h _ (by simp) _ (by simp)⟩
    refine ⟨c, ?_⟩
    rw [e, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, show V.1 * star V.1 = 1 from V.2.2]

theorem traceNormSq_eq_norm_trace_sq : traceNormSq U = (‖U.1.trace‖ : ℂ) ^ 2 := Complex.mul_conj' _

theorem eq_roots : traceNormSq U = (‖U.1.charpoly.roots.sum‖ : ℂ) ^ 2 := by rw [traceNormSq_eq_norm_trace_sq, trace_eq_sum_roots_charpoly]

theorem roots_conj' (V : unitaryGroup (Fin d) ℂ) : (V * U * V⁻¹).1.charpoly = U.1.charpoly := by
  have : (V * U * V⁻¹).1.charpoly = (V⁻¹ * (V * U)).1.charpoly := charpoly_mul_comm ..
  simp only [this, inv_mul_cancel_left]

theorem traceNormSq_conj (V : unitaryGroup (Fin d) ℂ) : traceNormSq (V * U * V⁻¹) = traceNormSq U := by rw [eq_roots, roots_conj', eq_roots]

theorem continuous_traceNormSq : Continuous (traceNormSq (d := d)) := by unfold traceNormSq; fun_prop
end

section
variable {Γ : Type} [Group Γ]

theorem mean_schur {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {ρ : Γ →* Matrix ι ι ℂ} (w : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) (h : Automorphic.Curve.Schur ρ) :
    Mean (fun g => (ρ g).trace * conj (ρ g).trace) 1 := by
  obtain ⟨V, mem, m⟩ := SteinbergRankThree.Full.Input.mean_mul w w
  obtain rfl : V = ℂ ∙ (1 : Matrix ι ι ℂ) := by
    ext M
    rw [mem, Submodule.mem_span_singleton]
    refine ⟨fun k => (h M fun g => ?_).imp fun _ => Eq.symm, ?_⟩
    · show M * ρ g = ρ g * M
      simpa [Matrix.mul_assoc, ← map_mul] using congr($((k g).symm) * ρ g)
    · rintro ⟨c, rfl⟩ g; simp [← map_mul]
  rwa [finrank_span_singleton one_ne_zero, Nat.cast_one] at m

variable [TopologicalSpace Γ] {d : ℕ} {ρ : Rep Γ d}

theorem Irr.mean (h : Irr ρ) : Mean (fun u => traceNormSq (ρ u)) 1 := by
  have := NeZero.of_pos h.1
  have k := mean_schur (ρ := mat ρ) (mat_inv ρ) (ModelCorollaries.Statement.IsIrreducible.schur (ρ := ρ) h)
  simpa only [mat_apply, traceNormSq] using k

variable (ρ) in
theorem isChar_traceNormSq : IsChar (d * d) fun u => traceNormSq (ρ u) :=
  ((ModelCorollaries.Statement.isChar_mat ρ).mul (ModelCorollaries.Statement.isChar_mat ρ).star).of_eq rfl fun _ => rfl

theorem exists_rep {f : Γ → ℂ} (h : IsChar d f) : ∃ σ : Rep Γ d, ∀ x, (σ x).1.trace = f x :=
  have ⟨σ, c, unitary, trace⟩ := h; ⟨⟨σ.codRestrict _ unitary, c.subtype_mk _⟩, trace⟩
end

section
variable (d : ℕ)
instance metrizable_U : MetrizableSpace (unitaryGroup (Fin d) ℂ) :=
  have : MetrizableSpace (Matrix (Fin d) (Fin d) ℂ) := inferInstanceAs (MetrizableSpace (Fin d → Fin d → ℂ))
  Topology.IsEmbedding.subtypeVal.metrizableSpace
instance metrizableSpaceSpecialUnitaryGroup : MetrizableSpace (specialUnitaryGroup (Fin d) ℂ) :=
  have : MetrizableSpace (Matrix (Fin d) (Fin d) ℂ) := inferInstanceAs (MetrizableSpace (Fin d → Fin d → ℂ))
  Topology.IsEmbedding.subtypeVal.metrizableSpace
instance compactSpaceSpecialUnitaryGroup : CompactSpace (specialUnitaryGroup (Fin d) ℂ) := isCompact_iff_compactSpace.1 <|
  (isCompact_iff_compactSpace.2 (ModelCorollaries.Statement.compactSpace_unitary d)).of_isClosed_subset
    (isClosed_unitary.inter (isClosed_eq (f := Matrix.det) (g := fun _ => 1) (by fun_prop) continuous_const)) fun _ h => h.1
instance isTopologicalGroupSpecialUnitaryGroup : IsTopologicalGroup (specialUnitaryGroup (Fin d) ℂ) where
  continuous_inv := continuous_subtype_val.star.subtype_mk _
example : IsTopologicalGroup (unitaryGroup (Fin d) ℂ) := inferInstance
example {J : Type} [Fintype J] (n : J → ℕ) (G : Subgroup (UnitaryGroupProduct₂ n)) : MetrizableSpace G := inferInstance
example {J : Type} [Fintype J] (n : J → ℕ) : SecondCountableTopology (SpecialUnitaryProduct n) := inferInstance
end

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (G) in
theorem exists_haar : ∃ μ : Measure G, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ :=
  ⟨Measure.haarMeasure ⊤, inferInstance, ⟨by simpa using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩⟩

theorem eq_zero_of_integral (μ : Measure G) [μ.IsHaarMeasure] {F : G → ℝ} (c : Continuous F) (p : ∀ g, 0 ≤ F g) (z : ∫ g, F g ∂μ = 0) (g : G) : F g = 0 := by
  by_contra ne
  exact (c.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (.of_compactSpace F) p ne).ne' z
end

end GeneralLinearForms.Link.ST
