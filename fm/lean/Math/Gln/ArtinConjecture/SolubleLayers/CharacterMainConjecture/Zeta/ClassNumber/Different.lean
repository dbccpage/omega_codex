import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.SelfDuality
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.Gauss
namespace ArtinSoluble.C.Zeta.TateFactorsClassNumber.Lat
open Rec Rec.LF Function NumberField IsLocalRing IsDedekindDomain WithZero
open scoped nonZeroDivisors
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {F K : Type} [Field F] [NumberField F] [NormedField K] [NormedAlgebra ℚ_[p] K]
  [IsUltrametricDist K] [FiniteDimensional ℚ_[p] K] {v : Pl F} {j : F →+* K}

theorem mem_inv_pow {ϖ : 𝓞 F} (hϖ : v.valuation F ϖ = exp (-1)) (k : ℕ) (t : F) :
    t ∈ ((v.asIdeal ^ k : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ↔
      v.valuation F (ϖ ^ k * t) ≤ 1 ∧ ∀ w ≠ v, w.valuation F t ≤ 1 := by
  have mem : ∀ y : 𝓞 F, y ∈ v.asIdeal ^ k ↔ v.valuation F y ≤ v.valuation F (ϖ ^ k) := fun y => by
    rw [← v.intValuation_le_pow_iff_mem, map_pow, hϖ, ← exp_nsmul, ← v.valuation_of_algebraMap (K := F)]; simp
  have int : ∀ x : F, x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ↔ ∀ w : Pl F, w.valuation F x ≤ 1 := fun x =>
    (FractionalIdeal.mem_one_iff _).trans ⟨fun ⟨y, e⟩ w => e ▸ HeckeSeries₂.val_int w y, HeightOneSpectrum.mem_integers_of_valuation_le_one F x⟩
  rw [FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.2 (pow_ne_zero k v.ne_bot))]
  simp only [int, FractionalIdeal.mem_coeIdeal, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, map_mul]
  refine ⟨fun h => ⟨by simpa [mul_comm] using h (ϖ ^ k) ((mem _).2 le_rfl) v, fun w ne => ?_⟩, fun h y hy w => ?_⟩
  · obtain ⟨x, a, b⟩ := SetLike.not_le_iff_exists.1 fun l : v.asIdeal ≤ w.asIdeal =>
      ne (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top l).symm)
    have e : w.valuation F (algebraMap _ F x) = 1 := (HeckeSeries₂.val_int w x).eq_of_not_lt (mt (w.valuation_lt_one_iff_mem x).1 b)
    simpa only [map_pow, e, one_pow, mul_one] using h _ (Ideal.pow_mem_pow a k) w
  obtain rfl | ne := eq_or_ne w v
  · rw [mul_comm]; exact (mul_le_mul' ((mem y).1 hy) le_rfl).trans h.1
  · exact mul_le_one' (h.2 w ne) (HeckeSeries₂.val_int w y)

variable (p v j) in
structure IsCompl : Prop where
  dense : DenseRange j
  le : ∀ x y, ‖j x‖ ≤ ‖j y‖ ↔ v.valuation F x ≤ v.valuation F y
  emb : ∀ σ : F →ₐ[ℚ] PadicAlgCl p, (∃ τ : K →ₐ[ℚ_[p]] PadicAlgCl p, ∀ x, τ (j x) = σ x) ∨
    ∃ w ≠ v, ∀ x, w.valuation F x ≤ 1 → ‖σ x‖ ≤ 1

namespace IsCompl
variable (h : IsCompl p v j)
include h

theorem le_one {x} : ‖j x‖ ≤ 1 ↔ v.valuation F x ≤ 1 := by simpa using h.le x 1
theorem lt_one {x} : ‖j x‖ < 1 ↔ v.valuation F x < 1 := by simpa using (h.le 1 x).not

theorem approx (y : K) : ∃ t, ‖j t - y‖ < 1 ∧ ∀ w ≠ v, w.valuation F t ≤ 1 := by
  obtain ⟨x, hx⟩ := h.dense.exists_dist_lt y one_pos
  obtain ⟨t, a, b⟩ := HeckeSeries₂.approx' (Set.finite_singleton v) (fun _ => 1) (by simp) fun _ => x
  exact ⟨t, (norm_sub_le_max _ (j x) _).trans_lt (max_lt (by rw [← map_sub]; exact h.lt_one.2 (a ⟨v, rfl⟩))
    (by rwa [← dist_eq_norm'])), b⟩

theorem absNorm : v.asIdeal.absNorm = Nat.card (ResidueField (O K)) := by
  let o : 𝓞 F →+* O K := (j.comp (algebraMap _ F)).codRestrict (O K) fun x => mem_O.2 (h.le_one.2 (HeckeSeries₂.val_int v x))
  have ker : RingHom.ker ((residue _).comp o) = v.asIdeal :=
    Ideal.ext fun x => (residue_eq_zero (o x)).trans (h.lt_one.trans (v.valuation_lt_one_iff_mem x))
  rw [← ker]
  refine Nat.card_congr (RingHom.quotientKerEquivOfSurjective (residue_surjective.forall.2 fun y => ?_)).toEquiv
  obtain ⟨t, a, b⟩ := h.approx y
  obtain ⟨x, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F t fun w =>
    (eq_or_ne w v).elim (fun e => e ▸ h.le_one.1 (norm_le_of_near (mem_O.1 y.2) (by rwa [norm_sub_rev]))) (b w)
  exact ⟨x, (residue_eq (o x) y).2 a⟩

theorem trace {t : F} (ht : ∀ w ≠ v, w.valuation F t ≤ 1) :
    ‖(Algebra.trace ℚ F t : ℚ_[p])‖ ≤ 1 ↔ ‖Algebra.trace ℚ_[p] K (j t)‖ ≤ 1 := by
  classical
  have mem : ∀ x : ℚ_[p], ‖x‖ ≤ 1 ↔ algebraMap _ _ x ∈ B (1 : PadicAlgCl p) := fun x => by rw [mem_B, norm_one, norm_algebraMap']
  obtain ⟨r, hr⟩ : ∃ r : (K →ₐ[ℚ_[p]] PadicAlgCl p) → F →ₐ[ℚ] PadicAlgCl p, ∀ τ x, r τ x = τ (j x) :=
    ⟨fun τ => (τ.toRingHom.comp j).toRatAlgHom, fun _ _ => rfl⟩
  have inj : Injective r := fun σ τ e => DFunLike.ext' (h.dense.equalizer σ.toLinearMap.continuous_of_finiteDimensional
    τ.toLinearMap.continuous_of_finiteDimensional (funext fun x => by simp [← hr, e]))
  rw [mem, mem, map_ratCast, ← eq_ratCast (algebraMap ℚ (PadicAlgCl p)), trace_eq_sum_embeddings, trace_eq_sum_embeddings,
    ← Finset.sum_add_sum_compl (Finset.univ.image r), Finset.sum_image inj.injOn]
  simp only [hr]
  refine add_mem_cancel_right (sum_mem fun σ hσ => ?_)
  obtain ⟨τ, e⟩ | ⟨w, ne, le⟩ := h.emb σ
  · exact (Finset.mem_compl.1 hσ (Finset.mem_image.2 ⟨τ, Finset.mem_univ _, AlgHom.ext fun x => (hr _ _).trans (e x)⟩)).elim
  · simpa using le t (ht w ne)

theorem different : rootDisc p K ^ 2 * v.asIdeal.absNorm ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = 1 := by
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : 𝓞 F, v.valuation F ϖ = exp (-1) :=
    v.intValuation_exists_uniformizer.imp fun x e => (v.valuation_of_algebraMap x).trans e
  obtain ⟨U, hU⟩ := LF.exists_unif (p := p) (π := j ϖ) (h.lt_one.2 (by rw [hϖ]; decide)) fun a => by
    refine h.dense.induction_on a (isClosed_imp (isOpen_lt continuous_norm continuous_const) (isClosed_le continuous_norm continuous_const))
      fun x => ?_
    rw [h.lt_one, h.le, hϖ]
    obtain rfl | ne := eq_or_ne x 0
    · simp
    rw [HeckeSeries₂.val_eq v ne, ← exp_zero, exp_lt_exp, exp_le_exp]; omega
  obtain ⟨m, hm, dual⟩ := exists_different U
  have pos := norm_pos_iff.2 U.ne
  suffices ∀ k, v.asIdeal ^ k ∣ differentIdeal ℤ (𝓞 F) ↔ k ≤ m by
    rwa [multiplicity_eq_of_dvd_of_not_dvd ((this m).2 le_rfl) (by rw [this]; omega), h.absNorm, card_residue U, Nat.cast_pow]
  intro k
  have mem := mem_inv_pow hϖ k
  simp only [← h.le_one] at mem
  simp only [map_mul, map_pow, ← hU] at mem
  rw [Ideal.dvd_iff_le, differentialIdeal_le_iff (K := ℚ) (L := F) (pow_ne_zero k v.ne_bot)]
  refine ⟨fun H => ?_, ?_⟩
  · have := (dual (U.π ^ k)⁻¹).1 fun a ha => by
      obtain ⟨t, near, off⟩ := h.approx (a * (U.π ^ k)⁻¹)
      obtain ⟨n, hn⟩ := Submodule.mem_one.1 <| H ⟨t, (mem t).2 ⟨norm_le_of_near ha (by
        rw [show a - U.π ^ k * j t = -(U.π ^ k * (j t - a * (U.π ^ k)⁻¹)) by have := U.ne; field_simp; ring, norm_neg, norm_mul, norm_pow]
        exact mul_lt_one_of_nonneg_of_lt_one_right (pow_le_one₀ pos.le U.lt.le) (norm_nonneg _) near), off⟩, rfl⟩
      have t₁ := (h.trace off).1 (by rw [← show (n : ℚ) = Algebra.trace ℚ F t from hn]; exact_mod_cast Padic.norm_int_le_one n)
      have t₂ := (dual _).2 (mul_le_one₀ (pow_le_one₀ pos.le U.lt.le) (norm_nonneg _) near.le) 1 (by simp)
      rw [one_mul, map_sub, norm_sub_rev] at t₂
      simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le t₂ t₁)
    rwa [norm_inv, norm_pow, mul_inv_le_iff₀ (pow_pos pos k), one_mul, pow_le_pow_iff_right_of_lt_one₀ pos U.lt] at this
  rintro le _ ⟨t, ht, rfl⟩
  obtain ⟨small, off⟩ := (mem t).1 ht
  have := (dual (j t)).2 (le_trans (by
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one pos.le U.lt.le le) (norm_nonneg _)) small) 1 (by simp)
  rw [one_mul, ← h.trace off] at this
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F (p ^ k • t) fun w => by
    obtain rfl | ne := eq_or_ne w v
    · refine h.le_one.1 (le_trans ?_ small)
      simp only [nsmul_eq_mul, map_mul, map_natCast, Nat.cast_pow, map_pow, norm_mul, norm_pow]
      gcongr; exact U.max _ (norm_p_lt p K)
    · rw [nsmul_eq_mul, map_mul]; exact mul_le_one' (HeckeSeries₂.val_nat w _) (off w ne)
  have e : (Algebra.trace ℤ _ x : ℚ) = p ^ k • Algebra.trace ℚ F t := by rw [Algebra.coe_trace_int, ← map_nsmul, ← hx]
  obtain ⟨n, hn⟩ := (Padic.norm_int_le_pow_iff_dvd (p := p) (Algebra.trace ℤ _ x) k).1 (by
    rw [← Rat.cast_intCast, e, nsmul_eq_mul]; push_cast
    rw [norm_mul, Padic.norm_p_pow]; exact mul_le_of_le_one_right (by positivity) this)
  exact Submodule.mem_one.2 ⟨n, by simpa [hn, hp.out.ne_zero] using e⟩

end IsCompl
end ArtinSoluble.C.Zeta.TateFactorsClassNumber.Lat
