import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.LocalSelections
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.NormalizedDiagonalPreservesLattice
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.EmbeddingCount
import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.Main
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FiniteFactors
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrdinaryPartLine
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K}

theorem basic_a (τ : D.F →+* Ql B.p) (k : Fin D.N) :
    (basic D).a τ k = B.κ * ((B.b : ℤ) - k.val) := by
  simp only [RegularWeightTuple.a, ArtinGalois.Fam.basic]
  ring

def fw (w : RamanujanSelberg.Pl D.K) : ℕ := w.asIdeal.inertiaDeg (𝓞 ℚ)

def ew (w : RamanujanSelberg.Pl D.K) : ℕ := w.asIdeal.ramificationIdx ℤ

theorem residue_degree_above_p_pos (w : RamanujanSelberg.Pl D.K) : 0 < fw w := Ideal.inertiaDeg_pos _ _
theorem zero_lt_ew (w : RamanujanSelberg.Pl D.K) : 0 < ew w := Ideal.ramificationIdx_pos _ _

theorem ramification_index_eq_multiplicity (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) :
    ew w = multiplicity w.asIdeal (Ideal.span {(B.p : 𝓞 D.K)}) ∧
      w.asIdeal.ramificationIdx (𝓞 ℚ) = multiplicity w.asIdeal (Ideal.span {(B.p : 𝓞 D.K)}) := by
  have key : ∀ (R : Type) [CommRing R] [Algebra R (𝓞 D.K)], (Ideal.span {(B.p : R)}).IsMaximal →
      w.asIdeal.ramificationIdx R = multiplicity w.asIdeal (Ideal.span {(B.p : 𝓞 D.K)}) := by
    intro R _ _ hm
    have hmap : (Ideal.span {(B.p : R)}).map (algebraMap R (𝓞 D.K)) = Ideal.span {(B.p : 𝓞 D.K)} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    haveI : w.asIdeal.LiesOver (Ideal.span {(B.p : R)}) := ⟨hm.eq_of_le
      (fun h => w.isPrime.ne_top (by
        rw [Ideal.eq_top_iff_one, Ideal.under_def, Ideal.mem_comap, map_one] at h
        exact (Ideal.eq_top_iff_one _).2 h))
      (by rw [Ideal.span_le, Set.singleton_subset_iff]; simpa [Ideal.under_def] using hp)⟩
    haveI := w.isPrime
    have h0 : (Ideal.span {(B.p : R)}).map (algebraMap R (𝓞 D.K)) ≠ ⊥ := by
      rw [hmap, Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast B.fp.out.ne_zero
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ h0, hmap]
  refine ⟨key ℤ ?_, key (𝓞 ℚ) ?_⟩
  · exact Int.ideal_span_isMaximal_of_prime B.p
  · have h := Ideal.map_isMaximal_of_equiv Rat.ringOfIntegersEquiv.symm (p := Ideal.span {(B.p : ℤ)})
      (hp := Int.ideal_span_isMaximal_of_prime B.p)
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

theorem v_p (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) :
    Valued.v (B.p : w.adicCompletion D.K) = WithZero.exp (-(ew w : ℤ)) := by
  rw [← map_natCast (algebraMap D.K (w.adicCompletion D.K))]
  refine (w.valuedAdicCompletion_eq_valuation' _).trans ?_
  rw [← map_natCast (algebraMap (𝓞 D.K) D.K), Algebra.algebraMap_self, RingHom.id_apply,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast B.fp.out.ne_zero), (ramification_index_eq_multiplicity hp).1]

theorem valuation_norm_eq_one_transfer {x : w.adicCompletion D.K} (h : Valued.v x = 1) : ‖x‖ = 1 := by
  refine le_antisymm (Valued.toNormedField.norm_le_one_iff.2 h.le) ?_
  exact not_lt.1 fun hl => absurd (Valued.toNormedField.norm_lt_one_iff.1 hl) (by rw [h]; exact lt_irrefl _)

theorem norm_unit {σ : w.adicCompletion D.K →+* Ql B.p} (hσ : Continuous σ) {π : w.adicCompletion D.K}
    (hπ : IsUnif π) {x : w.adicCompletion D.K} (h : Valued.v x = 1) : ‖σ x‖ = 1 := by
  refine ArtinGaloisProofs.LocalNormPrimesOver.norm_map_eq_one σ hσ (t := π) ?_ ?_ (valuation_norm_eq_one_transfer h)
  · intro h0
    rw [IsUnif, h0, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  · refine Valued.toNormedField.norm_lt_one_iff.2 ?_
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num

theorem p_split (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) {π : w.adicCompletion D.K} (hπ : IsUnif π) :
    π ≠ 0 ∧ ∃ u, Valued.v u = 1 ∧ (B.p : w.adicCompletion D.K) = π ^ ew w * u := by
  have h0 : π ≠ 0 := fun h0 => by
    rw [IsUnif, h0, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  refine ⟨h0, (B.p : w.adicCompletion D.K) / π ^ ew w, ?_, (mul_div_cancel₀ _ (pow_ne_zero _ h0)).symm⟩
  rw [map_div₀, map_pow, v_p hp, hπ, ← WithZero.exp_nsmul, div_eq_one_iff_eq WithZero.exp_ne_zero]
  simp

theorem norm_pi {σ : w.adicCompletion D.K →+* Ql B.p} (hσ : Continuous σ) (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal)
    {π : w.adicCompletion D.K} (hπ : IsUnif π) :
    ‖σ π‖ = (B.p : ℝ) ^ (-(1 / (ew w : ℝ))) := by
  obtain ⟨-, u, hu, he⟩ := p_split hp hπ
  have h := congrArg (fun z => ‖σ z‖) he
  simp only [map_natCast, map_mul, map_pow, norm_mul, norm_pow, norm_unit hσ hπ hu, mul_one] at h
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap', Padic.norm_p] at h
  have he0 : (ew w : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_ew w).ne'
  rw [Real.rpow_neg (Nat.cast_nonneg _), one_div, ← Real.inv_rpow (Nat.cast_nonneg _), h,
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ he0, Real.rpow_one]

theorem q_eq (hL : LocalCorrespondence.LLC) (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) : (LocalCorrespondence.lf w).q = B.p ^ fw w := by
  obtain ⟨⟨e, he⟩, hd⟩ := ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hL ℚ D.K w
  rw [(hd e he).2]
  congr 1
  have hu : (w.under (𝓞 ℚ)).asIdeal = Ideal.span {(B.p : 𝓞 ℚ)} := by
    have h := Ideal.map_isMaximal_of_equiv Rat.ringOfIntegersEquiv.symm (p := Ideal.span {(B.p : ℤ)})
      (hp := Int.ideal_span_isMaximal_of_prime B.p)
    rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
    refine (h.eq_of_le (w.under (𝓞 ℚ)).isPrime.ne_top ?_).symm
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show (B.p : 𝓞 ℚ) ∈ w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 D.K))
    rw [Ideal.mem_comap, map_natCast]
    exact hp
  show Ideal.absNorm (w.under (𝓞 ℚ)).asIdeal = B.p
  rw [hu, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]

theorem card_ind' (hL : LocalCorrespondence.LLC) (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) :
    Nat.card {ι : D.K →+* Ql B.p // Ind ι w} = ew w * fw w := by
  rw [ArtinGaloisProofs.PlaceEmbeddingCount.card_ind]
  obtain ⟨⟨e, he⟩, hd⟩ := ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hL ℚ D.K w
  have hdeg := (hd e he).1
  rw [(ramification_index_eq_multiplicity hp).2, ← (ramification_index_eq_multiplicity hp).1] at hdeg
  have hpos : 0 < e.deg := hdeg ▸ Nat.mul_pos (zero_lt_ew w) (residue_degree_above_p_pos w)
  letI : NontriviallyNormedField ((w.under (𝓞 ℚ)).adicCompletion ℚ) := Valued.toNontriviallyNormedField _ _
  have hfd : letI := e.f.toAlgebra
      FiniteDimensional ((w.under (𝓞 ℚ)).adicCompletion ℚ) (w.adicCompletion D.K) := by
    letI := e.f.toAlgebra
    exact Module.finite_of_finrank_pos hpos
  have hsub : Subsingleton (ArtinGaloisProofs.PlaceEmbeddingCount.CompletionContinuousEmbedding ℚ (w.under (𝓞 ℚ)) B.p) :=
    ⟨fun a b => ArtinGaloisProofs.PlaceEmbeddingCount.cres_injective _ (Subsingleton.elim _ _)⟩
  obtain ⟨τ, hτ⟩ := ArtinGaloisProofs.LocalNormPrimesOver.exists_emb B.p w hp
  haveI : Nonempty (ArtinGaloisProofs.PlaceEmbeddingCount.CompletionContinuousEmbedding ℚ (w.under (𝓞 ℚ)) B.p) := ⟨⟨τ.comp e.f, hτ.comp e.cont⟩⟩
  have h1 : Nat.card (ArtinGaloisProofs.PlaceEmbeddingCount.CompletionContinuousEmbedding ℚ (w.under (𝓞 ℚ)) B.p) = 1 := Nat.card_eq_one_iff_unique.2 ⟨hsub, inferInstance⟩
  rw [ArtinGaloisProofs.PlaceEmbeddingCount.card_fib (p := B.p) e.f e.cont hfd, h1, mul_one]
  exact hdeg

theorem val_q (hL : LocalCorrespondence.LLC) (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) :
    ArtinGalois.ParahoricJacquetModule.val B.iC ((LocalCorrespondence.lf w).q : ℂ) = fw w := by
  rw [ArtinGalois.ParahoricJacquetModule.val, q_eq hL hp, Nat.cast_pow, map_pow, map_natCast, norm_pow,
    ← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap', Padic.norm_p, Real.logb_pow, Real.logb_inv,
    Real.logb_self_eq_one (by exact_mod_cast B.fp.out.one_lt)]
  ring

theorem s_eq (hL : LocalCorrespondence.LLC) (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) (k : Fin D.N) :
    -(1 / (w.asIdeal.ramificationIdx ℤ : ℝ)) *
      ∑ᶠ ι : {ι : D.K →+* Ql B.p // Ind ι w}, ((basic D).a (rs D.hFK ι.1) k : ℝ) =
        -((fw w : ℝ) * ((B.κ : ℝ) * ((B.b : ℝ) - k.val))) := by
  have := Fintype.ofFinite {ι : D.K →+* Ql B.p // Ind ι w}
  rw [finsum_eq_sum_of_fintype]
  simp only [basic_a, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, card_ind' hL hp]
  have he0 : ((w.asIdeal.ramificationIdx ℤ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_ew w).ne'
  push_cast [ew]
  field_simp

theorem ex_eq (D : Datum B) : ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.ex D = (1 - B.κ) * B.b := by
  have hN : D.N = 2 * B.b + 1 := B.hp
  have key : ∀ M : ℕ, (∑ i ∈ Finset.range M, ((B.b : ℤ) - i)) * 2 = M * (2 * (B.b : ℤ) + 1 - M) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  have h2 : (∑ i : Fin D.N, ((B.b : ℤ) - i.val)) = 0 := by
    have := key D.N
    rw [Fin.sum_univ_eq_sum_range (fun i => ((B.b : ℤ) - i))]
    rw [hN] at this ⊢
    push_cast at this
    linarith
  have h3 : ∀ i : Fin D.N, (if i = lastIndex₂ D then 0 else (B.b : ℤ) - i.val - B.κ * ((B.b : ℤ) - i.val)) =
      (1 - B.κ) * ((B.b : ℤ) - i.val) - if i = lastIndex₂ D then (1 - B.κ) * ((B.b : ℤ) - i.val) else 0 := by
    intro i; split_ifs <;> ring
  rw [ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.ex, Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_sub_distrib, ← Finset.mul_sum, h2,
    Finset.sum_ite_eq' Finset.univ (lastIndex₂ D)]
  have h4 : ((lastIndex₂ D).val : ℤ) = 2 * B.b := by
    have : (lastIndex₂ D).val = D.N - 1 := rfl
    omega
  simp only [Finset.mem_univ, if_true, h4]
  ring

theorem norm_lowestWeightEigenvalue (hL : LocalCorrespondence.LLC) (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) {π : w.adicCompletion D.K} (hπ : IsUnif π) :
    ‖lowestWeightEigenvalue (basic D) ⟨w, hp⟩ π‖ = (B.p : ℝ) ^ (-((fw w : ℝ) * ((1 - B.κ) * B.b))) := by
  have : Finite (PlP D) := ArtinGaloisProofs.LatticeIntegralStability.finite_placesAboveP₂
  have : ∀ v : PlP D, Finite (ArtinGaloisProofs.PlaceEmbeddingCount.CompletionContinuousEmbedding D.K v.1 B.p) := fun v => ArtinGaloisProofs.PlaceEmbeddingCount.finite_completionContinuousEmbedding v.1 B.p
  have := Fintype.ofFinite (PlP D)
  letI hF := fun v : PlP D => Fintype.ofFinite (ArtinGaloisProofs.PlaceEmbeddingCount.CompletionContinuousEmbedding D.K v.1 B.p)
  letI : Fintype {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ} := hF ⟨w, hp⟩
  rw [ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.lowestWeightEigenvalue_eq, Fintype.prod_sigma, Finset.prod_eq_single (⟨w, hp⟩ : PlP D)
    (fun v _ hv => Finset.prod_eq_one fun σ _ => by simp [ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.tv, hv]) (by simp)]
  simp only [ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.tv_apply_self, norm_prod, norm_zpow]
  rw [Finset.prod_congr rfl fun σ _ => by rw [norm_pi σ.2 hp hπ], Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  have hc : Nat.card {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ} = ew w * fw w := by
    rw [← card_ind' hL hp, ArtinGaloisProofs.PlaceEmbeddingCount.card_ind]
  rw [hc, ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), ex_eq]
  congr 1
  have he0 : (ew w : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_ew w).ne'
  push_cast
  field_simp

end ArtinGaloisProofs.OrdinaryPartLine
