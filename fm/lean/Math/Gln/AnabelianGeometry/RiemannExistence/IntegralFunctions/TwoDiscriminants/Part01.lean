import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical

theorem mv_clear {n : ℕ} (K0 : Subfield ℂ) (T : Set ℂ)
    (p : MvPolynomial (Fin n) (IntermediateField.adjoin K0 T).toSubfield) :
    ∃ D : Algebra.adjoin K0 T, (D : ℂ) ≠ 0 ∧ ∃ q : MvPolynomial (Fin n) (Algebra.adjoin K0 T),
      ∀ μ, ((q.coeff μ : Algebra.adjoin K0 T) : ℂ) = (D : ℂ) * ((p.coeff μ : _) : ℂ) := by
  refine MvPolynomial.induction_on' p ?_ ?_
  · intro u c
    obtain ⟨r, hr, t, ht, hc⟩ := IntermediateField.mem_adjoin_iff_div.mp c.2
    by_cases ht0 : t = 0
    · refine ⟨1, one_ne_zero, 0, fun μ => ?_⟩
      have hc0 : (c : ℂ) = 0 := by rw [hc, ht0, div_zero]
      rw [CompatibilityTheory.MvPolynomial.coeff_zero, CompatibilityTheory.MvPolynomial.coeff_monomial]
      split_ifs <;> simp [hc0]
    · refine ⟨⟨t, ht⟩, ht0, MvPolynomial.monomial u ⟨r, hr⟩, fun μ => ?_⟩
      rw [CompatibilityTheory.MvPolynomial.coeff_monomial, CompatibilityTheory.MvPolynomial.coeff_monomial]
      split_ifs
      · change r = t * (c : ℂ)
        rw [hc]
        field_simp
      · simp
  · rintro p q ⟨D1, hD1, q1, h1⟩ ⟨D2, hD2, q2, h2⟩
    refine ⟨D1 * D2, by simpa using mul_ne_zero hD1 hD2,
      MvPolynomial.C D2 * q1 + MvPolynomial.C D1 * q2, fun μ => ?_⟩
    simp only [CompatibilityTheory.MvPolynomial.coeff_add, CompatibilityTheory.MvPolynomial.coeff_C_mul, Subalgebra.coe_add,
      Subalgebra.coe_mul, h1, h2]
    push_cast
    ring

theorem algInd_field {n : ℕ} (K0 : Subfield ℂ) (T : Set ℂ) (s : Fin n → ℂ)
    (h : AlgebraicIndependent (Algebra.adjoin K0 T) s) :
    AlgebraicIndependent (IntermediateField.adjoin K0 T).toSubfield s := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  obtain ⟨D, hD, q, hq⟩ := mv_clear K0 T p
  have hmap : MvPolynomial.map (algebraMap (Algebra.adjoin K0 T) ℂ) q =
      MvPolynomial.C (D : ℂ) * MvPolynomial.map (algebraMap (IntermediateField.adjoin K0 T).toSubfield ℂ) p := by
    ext μ
    simp only [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_C_mul]
    exact hq μ
  have hq0 : MvPolynomial.aeval s q = 0 := by
    rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, hmap, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_map, ← MvPolynomial.aeval_def, hp, mul_zero]
  have hq1 := h q hq0
  ext μ
  have h2 := hq μ
  rw [hq1, CompatibilityTheory.MvPolynomial.coeff_zero] at h2
  rw [CompatibilityTheory.MvPolynomial.coeff_zero]
  have h3 : (D : ℂ) * ((p.coeff μ : _) : ℂ) = 0 := by rw [← h2]; rfl
  simpa [hD] using h3

theorem basis_infinite (K0 : Subfield ℂ) (hK0 : Cardinal.mk K0 ≤ Cardinal.aleph0) (B : Set ℂ)
    (hB : IsTranscendenceBasis K0 (Subtype.val : B → ℂ)) : Infinite B := by
  have hlt : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  rcases isEmpty_or_nonempty B with hE | hN
  · have : Algebra.IsAlgebraic K0 ℂ := hB.isEmpty_iff_isAlgebraic.mp hE
    exact absurd ((Algebra.IsAlgebraic.cardinalMk_le_max K0 ℂ).trans (max_le hK0 le_rfl))
      (not_le.mpr hlt)
  · have h1 := hB.lift_cardinalMk_eq_max_lift
    simp only [Cardinal.lift_id] at h1
    have hBc : Cardinal.mk B ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    rw [h1] at hlt
    exact absurd hlt (not_lt.mpr (max_le (max_le hK0 hBc) le_rfl))

theorem mem_of_adjoin {K0 : Subfield ℂ} (S : Set ℂ) (L : Subfield ℂ) (hK : ∀ c : K0, (c : ℂ) ∈ L)
    (hS : S ⊆ L) {y : ℂ} (hy : y ∈ IntermediateField.adjoin K0 S) : y ∈ L := by
  have hle : IntermediateField.adjoin K0 S ≤ L.toIntermediateField hK :=
    IntermediateField.adjoin_le_iff.mpr hS
  exact hle hy

theorem isAlgebraic_of_sub {K0 kk : Subfield ℂ} (K1 : IntermediateField K0 ℂ) (L : IntermediateField kk ℂ)
    (h : ∀ y ∈ K1, y ∈ L) (hK : Algebra.IsAlgebraic K1 ℂ) : Algebra.IsAlgebraic L ℂ := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp0, hpx⟩ := hK.isAlgebraic x
  let φ : K1 →+* L :=
    { toFun := fun y => ⟨y, h y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun a b hab => Subtype.ext (congrArg (fun y : L => (y : ℂ)) hab)
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp0, ?_⟩
  have hcomp : (algebraMap L ℂ).comp φ = algebraMap K1 ℂ := RingHom.ext fun _ => rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  exact hpx

theorem exists_generic (n : ℕ) (F : Set ℂ) (hF : F.Finite) :
    ∃ k : Subfield ℂ, F ⊆ k ∧ ∃ s : Fin n → ℂ, AlgebraicIndependent k s ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range s)) ℂ := by
  have hK0 : Cardinal.mk (Subfield.closure F) ≤ Cardinal.aleph0 :=
    (Subfield.cardinalMk_closure_le_max F).trans
      (max_le (Cardinal.mk_le_aleph0_iff.mpr hF.countable.to_subtype) le_rfl)
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis (Subfield.closure F) ℂ
  have hBinf := basis_infinite _ hK0 B hB
  obtain ⟨e⟩ : Nonempty (Fin n ↪ B) := ⟨Fin.valEmbedding.trans (Infinite.natEmbedding B)⟩
  have hind := (AlgebraicIndependent.iff_adjoin_image_compl (x := (Subtype.val : B → ℂ))
    (R := Subfield.closure F) (Set.range e)).mp hB.1
  have hind2 : AlgebraicIndependent (Algebra.adjoin (Subfield.closure F) (Subtype.val '' (Set.range e)ᶜ))
      (fun j => (e j : ℂ)) :=
    hind.2.comp (fun j => ⟨e j, Set.mem_range_self j⟩)
      (fun a b hab => e.injective (congrArg Subtype.val hab))
  refine ⟨(IntermediateField.adjoin (Subfield.closure F) (Subtype.val '' (Set.range e)ᶜ)).toSubfield,
    fun c hc => (IntermediateField.adjoin (Subfield.closure F) (Subtype.val '' (Set.range e)ᶜ)).algebraMap_mem
      ⟨c, Subfield.subset_closure hc⟩,
    fun j => (e j : ℂ), algInd_field _ _ _ hind2, ?_⟩
  apply isAlgebraic_of_sub _ _ ?_ hB.isAlgebraic_field
  intro y hy
  refine mem_of_adjoin _ (IntermediateField.adjoin
      (IntermediateField.adjoin (Subfield.closure F) (Subtype.val '' (Set.range e)ᶜ)).toSubfield
      (Set.range fun j => (e j : ℂ))).toSubfield
    (fun c => (IntermediateField.adjoin
      (IntermediateField.adjoin (Subfield.closure F) (Subtype.val '' (Set.range e)ᶜ)).toSubfield
      (Set.range fun j => (e j : ℂ))).algebraMap_mem
      ⟨c, (IntermediateField.adjoin (Subfield.closure F) (Subtype.val '' (Set.range e)ᶜ)).algebraMap_mem c⟩) ?_ hy
  rintro _ ⟨b, rfl⟩
  by_cases hb : b ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hb
    exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  · exact (IntermediateField.adjoin
      (IntermediateField.adjoin (Subfield.closure F) (Subtype.val '' (Set.range e)ᶜ)).toSubfield
      (Set.range fun j => (e j : ℂ))).algebraMap_mem
      ⟨b, IntermediateField.subset_adjoin (Subfield.closure F) _ ⟨b, hb, rfl⟩⟩

end NonPolarizableAndCovers

end
