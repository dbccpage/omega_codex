import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.IsometricExtension

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

theorem exists_isometric_extension_algebraic {p : ℕ} [Fact p.Prime] {CC CC' : Type} [NontriviallyNormedField CC]
    [IsUltrametricDist CC] [CompleteSpace CC] [NontriviallyNormedField CC'] [IsUltrametricDist CC']
    [CompleteSpace CC'] [IsAlgClosed CC'] (K : Subfield CC) (φ : K →+* CC')
    (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hKc : IsClosed (K : Set CC))
    (hdK : closure {s : CC | isAlgebraicOverSubfield K s} = Set.univ) (hiso : ∀ a : K, ‖φ a‖ = ‖(a : CC)‖) :
    ∃ σ : CC →+* CC', (∀ c : CC, ‖σ c‖ = ‖c‖) ∧ ∀ z : K, σ (z : CC) = φ z := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnt : ∃ k : K, 1 < ‖(k : CC)‖ := ⟨(p : K)⁻¹, by
    have : (((p : K)⁻¹ : K) : CC) = (p : CC)⁻¹ := by simp
    rw [this, norm_inv, hp, inv_inv]; exact hp1⟩
  let _ : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with
      non_trivial := by obtain ⟨k, hk⟩ := hnt; exact ⟨k, hk⟩ }
  have : CompleteSpace K := hKc.completeSpace_coe
  set A := algebraicClosure K CC
  let j : K →+* A := algebraMap K A
  have hi : ∀ a : A, ∃ q : K[X], q ≠ 0 ∧ q.eval₂ j a = 0 := by
    intro a
    obtain ⟨q, hq0, hq⟩ := mem_algebraicClosure_iff.1 a.2
    refine ⟨q, hq0, ?_⟩
    apply Subtype.val_injective
    have h1 := Polynomial.hom_eval₂ q j (algebraMap A CC) a
    have h2 : (algebraMap A CC).comp j = algebraMap K CC := by ext; rfl
    rw [h2] at h1
    change algebraMap A CC _ = algebraMap A CC 0
    rw [h1, map_zero]; rw [aeval_def] at hq; exact hq
  obtain ⟨g, hg⟩ := AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.exists_ringHom_extension_of_algebraic₂ j hi φ
  let f1 : AbsoluteValue A ℝ :=
    { toFun := fun b => ‖(b : CC)‖
      map_mul' := fun a b => by simp
      nonneg' := fun a => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (a : CC) b }
  let f2 : AbsoluteValue A ℝ :=
    { toFun := fun b => ‖g b‖
      map_mul' := fun a b => by simp
      nonneg' := fun a => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (g a) (g b) }
  have h1 : ∀ k : K, f1 (algebraMap K A k) = ‖k‖ := fun k => rfl
  have h2 : ∀ k : K, f2 (algebraMap K A k) = ‖k‖ := fun k => by
    change ‖g (j k)‖ = ‖(k : CC)‖
    rw [hg]; exact hiso k
  have hgn : ∀ b : A, ‖g b‖ = ‖(b : CC)‖ := fun b => by
    have e1 := spectralNorm_unique_field_norm_ext (K := K) (L := A) h1 b
    have e2 := spectralNorm_unique_field_norm_ext (K := K) (L := A) h2 b
    change f2 b = f1 b; rw [e1, e2]
  let i : A →+* CC := algebraMap A CC
  have ue : IsUniformInducing i := isUniformEmbedding_subtype_val.isUniformInducing
  have dr : DenseRange i := by
    have hd : Dense {s : CC | isAlgebraicOverSubfield K s} := dense_iff_closure_eq.2 hdK
    refine hd.mono ?_
    intro s hs
    exact ⟨⟨s, mem_algebraicClosure_iff.2 (AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.isAlgebraic_of_isAlgebraicOverSubfield K s hs)⟩, rfl⟩
  have u0 : UniformContinuous g := (AddMonoidHomClass.isometry_of_norm g hgn).uniformContinuous
  let σ0 : CC →+* CC' := IsDenseInducing.extendRingHom ue dr u0
  have e0 : ∀ a : A, σ0 (a : CC) = g a := fun a =>
    (ue.isDenseInducing dr).extend_eq u0.continuous a
  have c0 : Continuous σ0 := (uniformContinuous_uniformly_extend ue dr u0).continuous
  have hσn : ∀ c, ‖σ0 c‖ = ‖c‖ := by
    intro c
    refine DenseRange.induction_on dr c
      (isClosed_eq (continuous_norm.comp c0) continuous_norm) ?_
    intro a
    change ‖σ0 (a : CC)‖ = ‖(a : CC)‖
    rw [e0, hgn]
  refine ⟨σ0, hσn, fun z => ?_⟩
  change σ0 ((j z : A) : CC) = φ z
  rw [e0, hg]

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings
