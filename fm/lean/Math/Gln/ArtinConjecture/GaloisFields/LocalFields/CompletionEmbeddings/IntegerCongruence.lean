import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ResidueDegreeOne
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.Frobenius
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.ResidueDegreeOne
open DworkFamily.St (Fld Qb Zb)

lemma fixed_in_range {k R : Type*} [Field k] [Fintype k] [Field R] (f : k →+* R) (r : R)
    (h : r ^ Fintype.card k = r) : ∃ t, f t = r := by
  classical
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  have hp0 : (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial R) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero R hq
  have hdeg : (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial R).natDegree = Fintype.card k :=
    FiniteField.X_pow_card_sub_X_natDegree_eq R hq
  have hsub : Finset.univ.image f ⊆ (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial R).roots.toFinset := by
    intro y hy
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    simp [← map_pow, FiniteField.pow_card]
  have hcard : (Finset.univ.image f).card = Fintype.card k := by
    rw [Finset.card_image_of_injective _ f.injective]; rfl
  have hle : (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial R).roots.toFinset.card ≤ Fintype.card k :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg.le)
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hr : r ∈ (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial R).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    simp [h]
  rw [← heq] at hr
  obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hr
  exact ⟨t, ht⟩

lemma dens {K : Type*} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (X : w.adicCompletion K)
    (hX : Valued.v X ≤ 1) : ∃ a : 𝓞 K, Valued.v (X - algebraMap K (w.adicCompletion K) (a : K)) < 1 := by
  have hU : IsOpen {Y : w.adicCompletion K | Valued.v (X - Y) < 1} := by
    have h0 := Valued.isOpen_ball (w.adicCompletion K) 1
    simp only [Valuation.restrict_lt_one_iff] at h0
    exact h0.preimage (continuous_const.sub continuous_id)
  obtain ⟨k, hk⟩ : ∃ k : K, Valued.v (X - algebraMap K (w.adicCompletion K) k) < 1 :=
    (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 K) (K := K) w).exists_mem_open hU ⟨X, by simp⟩
  have hk1 : w.valuation K k ≤ 1 := by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have e : (k : w.adicCompletion K) = X - (X - algebraMap K (w.adicCompletion K) k) := by
      rw [sub_sub_cancel]; rfl
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le hX hk.le)
  obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer w hk1 1
  refine ⟨a, ?_⟩
  have e : X - algebraMap K (w.adicCompletion K) (a : K) =
      (X - algebraMap K (w.adicCompletion K) k) - algebraMap K (w.adicCompletion K) (algebraMap (𝓞 K) K a - k) := by
    rw [map_sub]; ring_nf
  rw [e]
  refine (Valuation.map_sub _ _ _).trans_lt (max_lt hk ?_)
  rw [show algebraMap K (w.adicCompletion K) (algebraMap (𝓞 K) K a - k) =
      ((algebraMap (𝓞 K) K a - k : K) : w.adicCompletion K) from rfl,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact lt_of_lt_of_le ha (by simp)

lemma res1 {B : ArtinGalois.Fam.Base} (D : ArtinGalois.Fam.Datum B) (j : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl D.K)
    (hw : ArtinGalois.Fam.PlaceLiesAbove w (D.q j n)) (a : 𝓞 D.K) :
    ∃ y : 𝓞 D.F, ∃ b : 𝓞 D.K, b ∈ w.asIdeal ∧
      (a : D.K) - IntermediateField.inclusion D.hFK (y : D.F) = (b : D.K) := by
  obtain ⟨P, hPm, hPK, hPF⟩ := hw
  haveI := hPm
  obtain ⟨φ, hφF, hφ⟩ := ArtinSoluble.FrobeniusInertiaGalois₂.exists_frob D.F P
  have hD : φ ∈ ArtinSoluble.FrobeniusInertiaGalois₂.Dec P := ArtinSoluble.FrobeniusInertiaGalois₂.frob_Dec ⟨hφF, hφ⟩
  have hK : φ ∈ DworkFamily.St.Gal D.K := D.q_splitsCompletely j n P hPm hPF ⟨hD, hφF⟩
  have hfix : φ • algebraMap (𝓞 D.K) Zb a = algebraMap (𝓞 D.K) Zb a := ArtinSoluble.FrobeniusInertiaGalois₂.smul_alg hK a
  have h1 := hφ (algebraMap (𝓞 D.K) Zb a)
  rw [hfix] at h1
  letI : Field (Zb ⧸ P) := Ideal.Quotient.field P
  haveI : Finite (𝓞 D.F ⧸ P.under (𝓞 D.F)) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (ArtinSoluble.FrobeniusInertiaGalois₂.under_ne_bot D.F P)
  letI : Fintype (𝓞 D.F ⧸ P.under (𝓞 D.F)) := Fintype.ofFinite _
  letI : Field (𝓞 D.F ⧸ P.under (𝓞 D.F)) := Ideal.Quotient.field _
  let f : (𝓞 D.F ⧸ P.under (𝓞 D.F)) →+* Zb ⧸ P := Ideal.quotientMap P (algebraMap (𝓞 D.F) Zb) le_rfl
  have hr : (Ideal.Quotient.mk P (algebraMap (𝓞 D.K) Zb a)) ^ Fintype.card (𝓞 D.F ⧸ P.under (𝓞 D.F)) =
      Ideal.Quotient.mk P (algebraMap (𝓞 D.K) Zb a) := by
    rw [← map_pow, eq_comm, Ideal.Quotient.eq, ← Nat.card_eq_fintype_card]
    exact h1
  obtain ⟨t, ht⟩ := fixed_in_range f _ hr
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective t
  have hm : algebraMap (𝓞 D.K) Zb a - algebraMap (𝓞 D.F) Zb y ∈ P := by
    rw [← Ideal.Quotient.eq, ← ht]
    rfl
  let y' : 𝓞 D.K := ⟨IntermediateField.inclusion D.hFK (y : D.F),
    (NumberField.RingOfIntegers.isIntegral_coe y).map
      ((IntermediateField.inclusion D.hFK).restrictScalars ℤ)⟩
  have hy : algebraMap (𝓞 D.F) Zb y = algebraMap (𝓞 D.K) Zb y' := NumberField.RingOfIntegers.ext rfl
  refine ⟨y, a - y', ?_, ?_⟩
  · rw [← hPK]
    show algebraMap (𝓞 D.K) Zb (a - y') ∈ P
    rw [map_sub, ← hy]
    exact hm
  · rfl

end ArtinGaloisProofs.ResidueDegreeOne
