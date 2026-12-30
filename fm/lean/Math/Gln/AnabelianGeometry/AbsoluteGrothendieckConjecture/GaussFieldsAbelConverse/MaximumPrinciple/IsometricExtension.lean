import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial
open scoped IntermediateField

theorem exists_ringHom_extension_of_algebraic₂ {L A M : Type*} [Field L] [Field A] [Field M] [IsAlgClosed M] (i : L →+* A)
    (hi : ∀ a : A, ∃ q : L[X], q ≠ 0 ∧ q.eval₂ i a = 0) (f : L →+* M) :
    ∃ g : A →+* M, ∀ l, g (i l) = f l := by
  letI : Algebra L A := i.toAlgebra
  letI : Algebra L M := f.toAlgebra
  haveI : Algebra.IsAlgebraic L A := ⟨fun a => by
    obtain ⟨q, hq0, hq⟩ := hi a
    exact ⟨q, hq0, by rw [aeval_def]; exact hq⟩⟩
  exact ⟨(IsAlgClosed.lift : A →ₐ[L] M).toRingHom, fun l =>
    (IsAlgClosed.lift : A →ₐ[L] M).commutes l⟩

theorem isAlgebraic_of_isAlgebraicOverSubfield {CC : Type*} [Field CC] (K : Subfield CC) (s : CC) (h : isAlgebraicOverSubfield K s) :
    IsAlgebraic K s := by
  obtain ⟨q, hq0, hqc, hqs⟩ := h
  have hl : q ∈ Polynomial.lifts (algebraMap K CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n; exact ⟨⟨_, hqc n⟩, rfl⟩
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).mp hl
  refine ⟨q', ?_, ?_⟩
  · rintro rfl; apply hq0; rw [← hq', Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq']; exact hqs

theorem isometric_embedding_extension : ExtensionStatement := by
  intro p _ CC _ _ _ _ _ K K' L φ hp hKL hKc hdK hdK' halgL hiso hK'
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnt : ∃ k : K, 1 < ‖(k : CC)‖ := ⟨(p : K)⁻¹, by
    have : (((p : K)⁻¹ : K) : CC) = (p : CC)⁻¹ := by simp
    rw [this, norm_inv, hp, inv_inv]; exact hp1⟩
  let _ : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with
      non_trivial := by obtain ⟨k, hk⟩ := hnt; exact ⟨k, hk⟩ }
  have : CompleteSpace K := hKc.completeSpace_coe
  set A := algebraicClosure K CC
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have hLA : ∀ z : L, (z : CC) ∈ A := fun z =>
    mem_algebraicClosure_iff.2 (isAlgebraic_of_isAlgebraicOverSubfield K _ (halgL _ z.2))
  let j : L →+* A :=
    { toFun := fun z => ⟨z, hLA z⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hi : ∀ a : A, ∃ q : L[X], q ≠ 0 ∧ q.eval₂ j a = 0 := by
    intro a
    obtain ⟨q, hq0, hq⟩ := mem_algebraicClosure_iff.1 a.2
    refine ⟨q.map (Subfield.inclusion hKL),
      (Polynomial.map_ne_zero_iff (Subfield.inclusion hKL).injective).2 hq0, ?_⟩
    apply Subtype.val_injective
    rw [eval₂_map]
    have h1 := Polynomial.hom_eval₂ q (j.comp (Subfield.inclusion hKL)) (algebraMap A CC) a
    have h2 : (algebraMap A CC).comp (j.comp (Subfield.inclusion hKL)) = algebraMap K CC := by
      ext; rfl
    rw [h2] at h1
    change algebraMap A CC _ = algebraMap A CC 0
    rw [h1, map_zero]; rw [aeval_def] at hq; exact hq
  obtain ⟨g, hg⟩ := exists_ringHom_extension_of_algebraic₂ j hi φ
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
    change ‖g (j ⟨k, hKL k.2⟩)‖ = ‖(k : CC)‖
    rw [hg]; exact hiso _ k.2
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
    exact ⟨⟨s, mem_algebraicClosure_iff.2 (isAlgebraic_of_isAlgebraicOverSubfield K s hs)⟩, rfl⟩
  have u0 : UniformContinuous g := (AddMonoidHomClass.isometry_of_norm g hgn).uniformContinuous
  let σ0 : CC →+* CC := IsDenseInducing.extendRingHom ue dr u0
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
  have hrg : ∀ s, isAlgebraicOverSubfield K' s → ∃ a : A, g a = s := by
    rintro s ⟨q, hq0, hqc, hqs⟩
    have hl : q ∈ Polynomial.lifts g := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      obtain ⟨a, _, ha⟩ := hK' _ (hqc n)
      exact ⟨j a, by rw [hg, ha]⟩
    obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).mp hl
    have hq'0 : q' ≠ 0 := by rintro rfl; apply hq0; rw [← hq', Polynomial.map_zero]
    have hr := Splits.mem_range_of_isRoot (IsAlgClosed.splits q') hq'0 (i := g)
      (by rw [hq']; exact hqs)
    exact RingHom.mem_range.1 hr
  have hsurj : Function.Surjective σ0 := by
    have hcl : IsClosed (Set.range σ0) :=
      (AddMonoidHomClass.isometry_of_norm σ0 hσn).isClosedEmbedding.isClosed_range
    have hsub : {s : CC | isAlgebraicOverSubfield K' s} ⊆ Set.range σ0 := fun s hs => by
      obtain ⟨a, ha⟩ := hrg s hs
      exact ⟨a, by rw [e0, ha]⟩
    have hall : Set.range σ0 = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      rw [← hdK', ← hcl.closure_eq]; exact closure_mono hsub
    intro c
    have hc : c ∈ Set.range σ0 := by rw [hall]; trivial
    exact hc
  refine ⟨RingEquiv.ofBijective σ0 ⟨σ0.injective, hsurj⟩, hσn, fun z => ?_⟩
  change σ0 ((j z : A) : CC) = φ z
  rw [e0, hg]

theorem exists_isometric_aut_conj_roots {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
    [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (K : Subfield CC)
    (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hKc : IsClosed (K : Set CC))
    (hdK : closure {s : CC | isAlgebraicOverSubfield K s} = Set.univ)
    (q : Polynomial CC) (hq0 : q ≠ 0) (hqK : ∀ n, q.coeff n ∈ K) (z z' : CC)
    (hqz : q.eval z = 0)
    (hmin : ∀ q' : Polynomial CC, q' ≠ 0 → (∀ n, q'.coeff n ∈ K) → q'.eval z = 0 →
      q.natDegree ≤ q'.natDegree)
    (hz' : q.eval z' = 0) :
    ∃ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) ∧ (∀ a ∈ K, σ a = a) ∧ σ z = z' := by
  have hl : q ∈ Polynomial.lifts (algebraMap K CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n; exact ⟨⟨_, hqK n⟩, rfl⟩
  obtain ⟨q0, hq0'⟩ := (Polynomial.mem_lifts q).mp hl
  have hq00 : q0 ≠ 0 := by rintro rfl; apply hq0; rw [← hq0', Polynomial.map_zero]
  have hev : ∀ w : CC, aeval w q0 = q.eval w := fun w => by
    rw [aeval_def, eval₂_eq_eval_map, hq0']
  have hint : IsIntegral K z := (show IsAlgebraic K z from ⟨q0, hq00, by rw [hev]; exact hqz⟩).isIntegral
  set m := minpoly K z
  have hm := minpoly.monic hint
  have hdvd : m ∣ q0 := minpoly.dvd K z (by rw [hev]; exact hqz)
  have hdeg : q0.natDegree ≤ m.natDegree := by
    have := hmin (m.map (algebraMap K CC))
      ((Polynomial.map_ne_zero_iff (algebraMap K CC).injective).2 hm.ne_zero)
      (fun n => by rw [coeff_map]; exact (m.coeff n).2)
      (by rw [eval_map, ← aeval_def]; exact minpoly.aeval K z)
    rwa [← hq0', natDegree_map, natDegree_map] at this
  have hq0e := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hm hdvd hdeg
  have hmz' : aeval z' m = 0 := by
    have h := hev z'
    rw [hz', hq0e, map_mul, aeval_C] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd ((algebraMap K CC).injective (h.trans (map_zero _).symm))
        (leadingCoeff_ne_zero.2 hq00)
    · exact h
  have hmem : z' ∈ m.aroots CC := mem_aroots.2 ⟨hm.ne_zero, hmz'⟩
  let ψ : K⟮z⟯ →ₐ[K] CC := (IntermediateField.algHomAdjoinIntegralEquiv K hint).symm ⟨z', hmem⟩
  have hψz : ψ (IntermediateField.AdjoinSimple.gen K z) = z' :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K hint ⟨z', hmem⟩
  haveI := IntermediateField.adjoin.finiteDimensional hint
  have hKz : ∀ a ∈ K, a ∈ K⟮z⟯ := fun a ha => (K⟮z⟯).algebraMap_mem ⟨a, ha⟩
  let φ : (K⟮z⟯).toSubfield →+* CC :=
    { toFun := fun w => ψ ⟨w, w.2⟩
      map_one' := ψ.map_one
      map_mul' := fun a b => ψ.map_mul ⟨a, a.2⟩ ⟨b, b.2⟩
      map_zero' := ψ.map_zero
      map_add' := fun a b => ψ.map_add ⟨a, a.2⟩ ⟨b, b.2⟩ }
  have hφK : ∀ a : (K⟮z⟯).toSubfield, (a : CC) ∈ K → φ a = a := fun a ha => by
    have := ψ.commutes ⟨a, ha⟩
    exact this
  obtain ⟨σ, hσn, hσ⟩ := isometric_embedding_extension p CC K K (K⟮z⟯).toSubfield φ hp hKz hKc hdK hdK
    (fun w hw => by
      obtain ⟨r, hrm, hr⟩ := (IntermediateField.isIntegral_iff).mp
        (IsIntegral.of_finite K (⟨w, hw⟩ : K⟮z⟯))
      exact ⟨r.map (algebraMap K CC), (hrm.map _).ne_zero,
        fun n => by rw [coeff_map]; exact (r.coeff n).2, by rw [eval_map]; exact hr⟩)
    (fun a ha => by rw [hφK a ha])
    (fun b hb => ⟨⟨b, hKz b hb⟩, hb, hφK _ hb⟩)
  refine ⟨σ, hσn, fun a ha => ?_, ?_⟩
  · rw [show a = ((⟨a, hKz a ha⟩ : (K⟮z⟯).toSubfield) : CC) from rfl, hσ]; exact hφK _ ha
  · rw [show z = ((⟨z, IntermediateField.mem_adjoin_simple_self K z⟩ : (K⟮z⟯).toSubfield) : CC)
      from rfl, hσ]
    exact hψz

end AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

end
