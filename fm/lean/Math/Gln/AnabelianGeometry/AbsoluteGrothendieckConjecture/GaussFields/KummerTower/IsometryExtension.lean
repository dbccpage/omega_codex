import Mathlib

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

variable {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [IsAlgClosed CC]

theorem exists_isometry_extension_algebraicClosure (K : Subfield CC) (hK : IsClosed (K : Set CC)) (hnt : ∃ k : K, 1 < ‖(k : CC)‖)
    (τ : K ≃+* K) (hτ : ∀ b : K, ‖((τ b : K) : CC)‖ = ‖(b : CC)‖) :
    ∃ ρ : algebraicClosure K CC ≃+* algebraicClosure K CC,
      (∀ b, ‖((ρ b : algebraicClosure K CC) : CC)‖ = ‖(b : CC)‖) ∧
      ∀ k : K, ((ρ (algebraMap K (algebraicClosure K CC) k) : algebraicClosure K CC) : CC) =
        ((τ k : K) : CC) := by
  let _ : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with
      non_trivial := by obtain ⟨k, hk⟩ := hnt; exact ⟨k, hk⟩ }
  have : CompleteSpace K := hK.completeSpace_coe
  set A := algebraicClosure K CC
  let ρ : A ≃+* A := IsAlgClosure.equivOfEquiv A A τ
  have hρK : ∀ k : K, ρ (algebraMap K A k) = algebraMap K A (τ k) := fun k =>
    IsAlgClosure.equivOfEquiv_algebraMap A A τ k
  refine ⟨ρ, ?_, fun k => by rw [hρK]; rfl⟩
  let f1 : AbsoluteValue A ℝ :=
    { toFun := fun b => ‖(b : CC)‖
      map_mul' := fun a b => by simp
      nonneg' := fun a => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (a : CC) b }
  let f2 : AbsoluteValue A ℝ :=
    { toFun := fun b => ‖((ρ b : A) : CC)‖
      map_mul' := fun a b => by simp
      nonneg' := fun a => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le ((ρ a : A) : CC) (ρ b : A) }
  have h1 : ∀ k : K, f1 (algebraMap K A k) = ‖k‖ := fun k => rfl
  have h2 : ∀ k : K, f2 (algebraMap K A k) = ‖k‖ := fun k => by
    change ‖((ρ (algebraMap K A k) : A) : CC)‖ = ‖(k : CC)‖
    rw [hρK]; exact hτ k
  intro b
  have e1 := spectralNorm_unique_field_norm_ext (K := K) (L := A) h1 b
  have e2 := spectralNorm_unique_field_norm_ext (K := K) (L := A) h2 b
  change f2 b = f1 b
  rw [e1, e2]

theorem exists_isometric_ringEquiv_extension (K : Subfield CC) (hK : IsClosed (K : Set CC)) (hnt : ∃ k : K, 1 < ‖(k : CC)‖)
    (hd : Dense {s : CC | IsAlgebraic K s})
    (τ : K ≃+* K) (hτ : ∀ b : K, ‖((τ b : K) : CC)‖ = ‖(b : CC)‖) :
    ∃ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) ∧ ∀ b : K, σ b = ((τ b : K) : CC) := by
  let A := algebraicClosure K CC
  obtain ⟨ρ, hρn, hρK⟩ : ∃ ρ : A ≃+* A, (∀ b, ‖((ρ b : A) : CC)‖ = ‖(b : CC)‖) ∧
      ∀ k : K, ((ρ (algebraMap K A k) : A) : CC) = ((τ k : K) : CC) :=
    exists_isometry_extension_algebraicClosure K hK hnt τ hτ
  let i : A →+* CC := (algebraMap A CC)
  have hi : ∀ a : A, i a = (a : CC) := fun a => rfl
  have ue : IsUniformInducing i := isUniformEmbedding_subtype_val.isUniformInducing
  have dr : DenseRange i := by
    refine hd.mono ?_
    intro s hs
    exact ⟨⟨s, mem_algebraicClosure_iff.2 hs⟩, rfl⟩
  have iso : ∀ ψ : A ≃+* A, (∀ b, ‖((ψ b : A) : CC)‖ = ‖(b : CC)‖) →
      UniformContinuous (i.comp ψ.toRingHom) := by
    intro ψ hψ
    exact (AddMonoidHomClass.isometry_of_norm (i.comp ψ.toRingHom) (fun a => hψ a)).uniformContinuous
  have hρn' : ∀ b, ‖((ρ.symm b : A) : CC)‖ = ‖(b : CC)‖ := fun b => by
    rw [← hρn (ρ.symm b), RingEquiv.apply_symm_apply]
  have u0 := iso ρ hρn
  have u1 := iso ρ.symm hρn'
  let σ0 : CC →+* CC := IsDenseInducing.extendRingHom ue dr u0
  let σ1 : CC →+* CC := IsDenseInducing.extendRingHom ue dr u1
  have e0 : ∀ a : A, σ0 (a : CC) = ((ρ a : A) : CC) := fun a =>
    (ue.isDenseInducing dr).extend_eq u0.continuous a
  have e1 : ∀ a : A, σ1 (a : CC) = ((ρ.symm a : A) : CC) := fun a =>
    (ue.isDenseInducing dr).extend_eq u1.continuous a
  have c0 : Continuous σ0 := (uniformContinuous_uniformly_extend ue dr u0).continuous
  have c1 : Continuous σ1 := (uniformContinuous_uniformly_extend ue dr u1).continuous
  have l10 : ∀ c, σ1 (σ0 c) = c := by
    intro c
    refine DenseRange.induction_on dr c (isClosed_eq (c1.comp c0) continuous_id) ?_
    intro a
    rw [hi, e0, e1, RingEquiv.symm_apply_apply]
  have l01 : ∀ c, σ0 (σ1 c) = c := by
    intro c
    refine DenseRange.induction_on dr c (isClosed_eq (c0.comp c1) continuous_id) ?_
    intro a
    rw [hi, e1, e0, RingEquiv.apply_symm_apply]
  let σ : CC ≃+* CC :=
    { toFun := σ0
      invFun := σ1
      left_inv := l10
      right_inv := l01
      map_mul' := σ0.map_mul
      map_add' := σ0.map_add }
  refine ⟨σ, ?_, ?_⟩
  · intro c
    change ‖σ0 c‖ = ‖c‖
    refine DenseRange.induction_on dr c
      (isClosed_eq (continuous_norm.comp c0) continuous_norm) ?_
    intro a
    rw [hi, e0, hρn]
  · intro b
    change σ0 (b : CC) = _
    have := e0 (algebraMap K A b)
    rw [hρK] at this
    exact this

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
