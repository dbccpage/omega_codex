import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.SimpleExtensionLemmas

namespace PadicSections
namespace G

variable {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

theorem placesConjugateSimpleExt_of_approximation (hAp : FinitePlaceApproximation p ka E A) : PlacesConjugateSimpleExt p ka E A := by
  intro hS K a W W' hW hW' hag
  classical
  have hcl : IsAlgClosure E A := hS.2.2.2.2
  have : IsAlgClosed A := hcl.isAlgClosed
  have : Algebra.IsAlgebraic E A := hcl.isAlgebraic
  have : Algebra.IsAlgebraic K A := Algebra.IsAlgebraic.tower_top (K := E) K
  have hintK : ∀ s : A, IsIntegral K s :=
    fun s => (Algebra.IsAlgebraic.isAlgebraic (R := K) s).isIntegral
  by_contra hno
  have hno' : ∀ σ : A ≃ₐ[K] A, ∃ y ∈ IntermediateField.adjoin E ((K : Set A) ∪ {a}),
      ¬ (y ∈ W' ↔ σ y ∈ W) := by
    intro σ
    by_contra hc
    apply hno
    refine ⟨σ.restrictScalars E, fun x hx => σ.commutes ⟨x, hx⟩, fun y hy => ?_⟩
    by_contra hh
    exact hc ⟨y, hy, hh⟩
  have hlift : ∀ r : A, ∃ σ : A ≃ₐ[K] A, Polynomial.aeval r (minpoly K a) = 0 → σ a = r := by
    intro r
    by_cases hr : Polynomial.aeval r (minpoly K a) = 0
    · obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_of_aeval_minpoly_eq_zero hS K hr
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h => absurd h hr⟩
  choose ρ hρ using hlift
  let f : A → (A →+* A) := fun r => ((ρ r).toRingEquiv : A →+* A)
  have hf : ∀ r z, f r z = ρ r z := fun _ _ => rfl
  have hfi : ∀ r, Function.Injective (f r) := fun r => (ρ r).injective
  let R := ((minpoly K a).aroots A).toFinset
  let S1 := R.image (fun r => W.comap (f r))
  let S2 := (R.image (fun r => W'.comap (f r))).filter
    (fun U => ∃ x ∈ IntermediateField.adjoin E ((K : Set A) ∪ {a}), ¬ (x ∈ W' ↔ x ∈ U))
  have hne : ∀ V ∈ S1 ∪ S2, V ≠ ⊤ := by
    intro V hV
    rcases Finset.mem_union.1 hV with h | h
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 h
      exact valuationSubring_comap_ringEquiv_ne_top W hW (ρ r).toRingEquiv
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 h).1
      exact valuationSubring_comap_ringEquiv_ne_top W' hW' (ρ r).toRingEquiv
  have hdiff : ∀ V ∈ S1 ∪ S2, ∃ x ∈ IntermediateField.adjoin E ((K : Set A) ∪ {a}),
      ¬ (x ∈ W' ↔ x ∈ V) := by
    intro V hV
    rcases Finset.mem_union.1 hV with h | h
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨x, hxM, hx⟩ := hno' (ρ r)
      exact ⟨x, hxM, fun h => hx (h.trans ValuationSubring.mem_comap)⟩
    · exact (Finset.mem_filter.1 h).2
  obtain ⟨y, hyM, hy', hyS⟩ := hAp hS _ W' (S1 ∪ S2) hW' hne hdiff
  have hyW' : y ∈ W' := (ValuationSubring.valuation_le_one_iff W' y).1 hy'.le
  have hone : ∀ (V : ValuationSubring A) (r : A), V.comap (f r) ∈ S1 ∪ S2 →
      V.valuation (ρ r y) = 1 := by
    intro V r hV
    have h1 := (comap_valuation_lt_one_iff_of_injective V (f r) (hfi r) (y - 1)).1 (hyS _ hV)
    rw [map_sub, map_one, hf] at h1
    have h2 := V.valuation.map_one_add_of_lt h1
    rwa [add_sub_cancel] at h2
  have hconj : ∀ σ : A ≃ₐ[K] A, W.valuation (σ y) = 1 ∧ W'.valuation (σ y) ≤ 1 := by
    intro σ
    have hr : Polynomial.aeval (σ a) (minpoly K a) = 0 := by
      rw [Polynomial.aeval_algHom_apply σ, minpoly.aeval, map_zero]
    have hrR : σ a ∈ R :=
      Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨minpoly.ne_zero (hintK a), hr⟩)
    have hσρ : σ y = ρ (σ a) y := algEquiv_eq_on_adjoin_union_singleton K a σ (ρ (σ a)) (hρ _ hr).symm y hyM
    rw [hσρ]
    refine ⟨hone W _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hrR)), ?_⟩
    by_cases hd : ∃ x ∈ IntermediateField.adjoin E ((K : Set A) ∪ {a}),
        ¬ (x ∈ W' ↔ x ∈ W'.comap (f (σ a)))
    · exact (hone W' _ (Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem _ hrR, hd⟩))).le
    · have hd' : y ∈ W'.comap (f (σ a)) := by
        by_contra hc
        exact hd ⟨y, hyM, fun h => hc (h.1 hyW')⟩
      exact (ValuationSubring.valuation_le_one_iff W' _).2 ((ValuationSubring.mem_comap).1 hd')
  set P := minpoly K y with hP
  have hQs : (P.map (algebraMap K A)).Splits := IsAlgClosed.splits _
  have hQm : (P.map (algebraMap K A)).Monic := (minpoly.monic (hintK y)).map _
  have hc0 := hQs.coeff_zero_eq_prod_roots_of_monic hQm
  rw [Polynomial.coeff_map] at hc0
  have hroot : ∀ z ∈ (P.map (algebraMap K A)).roots,
      W.valuation z = 1 ∧ W'.valuation z ≤ 1 := by
    intro z hz
    have hz' : Polynomial.aeval z P = 0 := (Polynomial.mem_aroots.1 hz).2
    obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_of_aeval_minpoly_eq_zero hS K hz'
    rw [← hσ]
    exact hconj σ
  have hyr : y ∈ (P.map (algebraMap K A)).roots :=
    Polynomial.mem_aroots.2 ⟨minpoly.ne_zero (hintK y), minpoly.aeval K y⟩
  have hsign : ∀ V : ValuationSubring A,
      V.valuation ((-1 : A) ^ (P.map (algebraMap K A)).natDegree) = 1 := by
    intro V; rw [map_pow, Valuation.map_neg, map_one, one_pow]
  have hvW : W.valuation (algebraMap K A (P.coeff 0)) = 1 := by
    rw [hc0, map_mul, hsign, one_mul]
    exact valuation_multiset_prod_eq_one W _ (fun z hz => (hroot z hz).1)
  have hvW' : W'.valuation (algebraMap K A (P.coeff 0)) < 1 := by
    rw [hc0, map_mul, hsign, one_mul, ← Multiset.prod_erase hyr, map_mul]
    calc W'.valuation y * W'.valuation (((P.map (algebraMap K A)).roots.erase y).prod)
        ≤ W'.valuation y * 1 := by
          gcongr
          exact valuation_multiset_prod_le_one W' _
            (fun z hz => (hroot z (Multiset.mem_of_mem_erase hz)).2)
      _ < 1 := by rw [mul_one]; exact hy'
  set c := algebraMap K A (P.coeff 0) with hc
  have hc0' : c ≠ 0 := by
    intro h; rw [h, map_zero] at hvW; exact zero_ne_one hvW
  have hcK : c⁻¹ ∈ K := K.inv_mem (P.coeff 0).2
  have hcW : c⁻¹ ∈ W := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hvW, inv_one]
  exact ((valuation_lt_one_iff_mem_and_inv_not_mem₂ W' c hc0').1 hvW').2 ((hag _ hcK).1 hcW)

end G
end PadicSections
