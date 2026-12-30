import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.EulerProductFactorisation.FrobeniusNormStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.IdeleRoots
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology ArtinAllFieldsProofs.Z
open scoped Classical
namespace ArtinAllFieldsLemmas.FrobeniusNorm
open ArtinAllFieldsLemmas.KatzArtinCriticality (ev ext mul_apply pow_apply cut cut_apply principalIdele₅ principalIdele_apply)

variable {K : Type} [Field K] [NumberField K] {K₁ : Type} [Field K₁] [NumberField K₁] [Algebra K K₁]

theorem cls_congr (S : Set (FinitePlaceType K)) (a b : (FiniteAdeles₆ K)ˣ) (h : ∀ v, v ∈ S → a.val v = b.val v)
    (hv : ∀ v, Valued.v (a.val v) = Valued.v (b.val v)) : cls K S a = cls K S b := by
  refine QuotientGroup.eq.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.subset_closure ?_)))
  intro v
  have ne : a.val v ≠ 0 := (a.isUnit.map (ev v)).ne_zero
  have e : a.val v * (a⁻¹ * b).val v = b.val v := by
    rw [← mul_apply, mul_inv_cancel_left]
  refine ⟨fun m => mul_left_cancel₀ ne ?_, fun _ => ?_⟩
  · exact e.trans ((mul_one _).trans (h v m)).symm
  · have e' := congrArg Valued.v e
    rw [map_mul, ← hv v] at e'
    exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).2 ne) (e'.trans (mul_one _).symm)

omit [NumberField K] [NumberField K₁] in
theorem over_unique {Q : FinitePlaceType K₁} {v w : FinitePlaceType K} (h : Over K K₁ Q v) (h' : Over K K₁ Q w) : v = w :=
  HeightOneSpectrum.ext (h.symm.trans h')

omit [NumberField K] in
theorem finite_over (w : FinitePlaceType K) : {Q : FinitePlaceType K₁ | Over K K₁ Q w}.Finite := by
  obtain ⟨t, ht, ht0⟩ : ∃ t : 𝓞 K, t ∈ w.asIdeal ∧ t ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  refine (Ideal.finite_factors (I := Ideal.span {algebraMap (𝓞 K) (𝓞 K₁) t}) ?_).subset fun Q hQ => ?_
  · rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 ht0
  · refine Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    rw [← Ideal.mem_comap, (show Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K₁)) = w.asIdeal from hQ)]
    exact ht

theorem v_algebraMap (v : FinitePlaceType K) (r : 𝓞 K) :
    Valued.v (algebraMap K (v.adicCompletion K) (r : K)) = v.intValuation r := by
  exact (v.valuedAdicCompletion_eq_valuation' (r : K)).trans (v.valuation_of_algebraMap r)

theorem intValuation_eq (v : FinitePlaceType K) {r : 𝓞 K} {n : ℕ} (h : v.asIdeal ^ n ∣ Ideal.span {r})
    (h' : ¬ v.asIdeal ^ (n + 1) ∣ Ideal.span {r}) : v.intValuation r = WithZero.exp (-(n : ℤ)) := by
  have hr : r ≠ 0 := by
    rintro rfl
    exact h' (by simp)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, v.intValuation r = WithZero.exp m :=
    ⟨_, (WithZero.exp_log (v.intValuation_ne_zero _ hr)).symm⟩
  rw [← v.intValuation_le_pow_iff_dvd, hm, WithZero.exp_le_exp] at h h'
  rw [hm, WithZero.exp_inj]
  omega

theorem not_dvd_relNorm (w : FinitePlaceType K) {Q : FinitePlaceType K₁} (hQ : Over K K₁ Q w) (J : Ideal (𝓞 K₁))
    (h : ∀ Q', Over K K₁ Q' w → ¬ Q'.asIdeal ∣ J) : ¬ w.asIdeal ∣ Ideal.relNorm (𝓞 K) J := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (h Q hQ (dvd_zero _)).elim
  | h₂ J hJ =>
    exact fun d => w.prime.not_isUnit (isUnit_of_dvd_unit d (hJ.map (Ideal.relNorm (𝓞 K))))
  | h₃ J P _ hP ih =>
    intro d
    rw [map_mul] at d
    rcases w.prime.dvd_or_dvd d with d | d
    · have hp : P.IsPrime := Ideal.isPrime_of_prime hP
      have : P.IsMaximal := hp.isMaximal hP.ne_zero
      have : (P.under (𝓞 K)).IsMaximal := inferInstance
      rw [Ideal.relNorm_eq_pow_of_isMaximal P (P.under (𝓞 K))] at d
      have le := Ideal.dvd_iff_le.1 (w.prime.dvd_of_dvd_pow d)
      exact h ⟨P, hp, hP.ne_zero⟩ (Ideal.IsMaximal.eq_of_le ‹(P.under (𝓞 K)).IsMaximal› w.isPrime.ne_top le)
        (dvd_mul_right _ _)
    · exact ih (fun Q' hQ' d' => h Q' hQ' (d'.trans (dvd_mul_left _ _))) d

theorem exists_uniformiser_valuation_norm {Q : FinitePlaceType K₁} {w : FinitePlaceType K} (hQ : Over K K₁ Q w) :
    ∃ b : 𝓞 K₁, b ≠ 0 ∧ Q.intValuation b = WithZero.exp (-1 : ℤ) ∧
      (∀ Q', Over K K₁ Q' w → Q' ≠ Q → Q'.intValuation b = 1) ∧
      w.intValuation (Algebra.intNorm (𝓞 K) (𝓞 K₁) b) = WithZero.exp (-(Q.asIdeal.inertiaDeg (𝓞 K) : ℤ)) := by
  obtain ⟨t, ht, ht'⟩ : ∃ t, t ∈ Q.asIdeal ∧ t ∉ Q.asIdeal ^ 2 :=
    SetLike.exists_of_lt (by
      simpa using Ideal.pow_right_strictAnti Q.asIdeal Q.ne_bot Q.isPrime.ne_top (by norm_num : 1 < 2))
  obtain ⟨b, hb⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := (finite_over w).toFinset)
    (fun Q' : FinitePlaceType K₁ => Q'.asIdeal) (fun _ => 2) (fun i _ => i.prime)
    (fun i _ j _ n e => n (HeightOneSpectrum.ext e)) (fun i => if i.1 = Q then t else 1)
  have hbQ : b - t ∈ Q.asIdeal ^ 2 := by simpa using hb Q (by simpa using hQ)
  have bQ : b ∈ Q.asIdeal := by
    simpa using Q.asIdeal.add_mem (Ideal.pow_le_self (by norm_num) hbQ) ht
  have bQ' : b ∉ Q.asIdeal ^ 2 := fun m => ht' (by simpa using (Q.asIdeal ^ 2).sub_mem m hbQ)
  have bne : b ≠ 0 := fun e => bQ' (e ▸ zero_mem _)
  have bo : ∀ Q', Over K K₁ Q' w → Q' ≠ Q → b ∉ Q'.asIdeal := by
    intro Q' h' n m
    have hb' : b - 1 ∈ Q'.asIdeal ^ 2 := by simpa [n] using hb Q' (by simpa using h')
    exact Q'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      simpa using Q'.asIdeal.sub_mem m (Ideal.pow_le_self (by norm_num) hb')))
  refine ⟨b, bne, ?_, fun Q' h' n => HeightOneSpectrum.intValuation_eq_one_iff.2 (bo Q' h' n), ?_⟩
  · exact intValuation_eq (n := 1) Q (by rwa [pow_one, Ideal.dvd_span_singleton]) (by rwa [Ideal.dvd_span_singleton])
  obtain ⟨J, hJ⟩ := Ideal.dvd_span_singleton.2 bQ
  have hJ' : ∀ Q', Over K K₁ Q' w → ¬ Q'.asIdeal ∣ J := by
    intro Q' h' d
    by_cases n : Q' = Q
    · subst n
      apply bQ'
      rw [← Ideal.dvd_span_singleton, hJ, sq]
      exact mul_dvd_mul_left _ d
    · exact bo Q' h' n (Ideal.dvd_span_singleton.1 (hJ ▸ d.mul_left _))
  have : Q.asIdeal.IsMaximal := Q.isMaximal
  have : w.asIdeal.IsMaximal := w.isMaximal
  have : Q.asIdeal.LiesOver w.asIdeal := ⟨hQ.symm⟩
  have e : Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 K₁) b} =
      w.asIdeal ^ Q.asIdeal.inertiaDeg (𝓞 K) * Ideal.relNorm (𝓞 K) J := by
    rw [← Ideal.relNorm_singleton, hJ, map_mul, Ideal.relNorm_eq_pow_of_isMaximal Q.asIdeal w.asIdeal]
  refine intValuation_eq w (e ▸ dvd_mul_right _ _) fun d => not_dvd_relNorm w hQ J hJ' ?_
  rw [e, pow_succ] at d
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ w.ne_bot)).1 d

theorem frob_norm (S : Set (FinitePlaceType K)) (N : Gal K₁ (above K K₁ S) →ₜ* Gal K S) (hN : IsNorm K K₁ S N)
    (w : FinitePlaceType K) (hw : w ∉ S) (Q : FinitePlaceType K₁) (hQ : Over K K₁ Q w) (y₁ : (FiniteAdeles₆ K₁)ˣ) (hy₁ : IsUnif K₁ Q y₁)
    (y : (FiniteAdeles₆ K)ˣ) (hy : IsUnif K w y) : N (cls K₁ _ y₁) = cls K S y ^ Q.asIdeal.inertiaDeg (𝓞 K) := by
  obtain ⟨b, bne, bv, bv', nv⟩ := exists_uniformiser_valuation_norm hQ
  have bne' : (b : K₁) ≠ 0 := by simpa using bne
  let P := (finite_over (K₁ := K₁) w).toFinset
  let z₁ : (FiniteAdeles₆ K₁)ˣ := cut P (principalIdele₅ (Units.mk0 (b : K₁) bne'))
  let z : (FiniteAdeles₆ K)ˣ := cut {w} (principalIdele₅ (Units.mk0 _ (Algebra.norm_ne_zero_iff.2 bne' : Algebra.norm K (b : K₁) ≠ 0)))
  have z₁in : ∀ R, Over K K₁ R w → z₁.val R = algebraMap K₁ (R.adicCompletion K₁) b := fun R hR => by
    rw [cut_apply, if_pos (by simpa [P] using hR)]
    rfl
  have z₁out : ∀ R, ¬ Over K K₁ R w → z₁.val R = 1 := fun R hR => by
    rw [cut_apply, if_neg (by simpa [P] using hR)]
  have zw : z.val w = algebraMap K (w.adicCompletion K) (Algebra.norm K (b : K₁)) := by
    rw [cut_apply, if_pos (Finset.mem_singleton_self w)]
    rfl
  have zout : ∀ v, v ≠ w → z.val v = 1 := fun v hv => by
    rw [cut_apply, if_neg (by simpa using hv)]
  have e₁ : cls K₁ (above K K₁ S) y₁ = cls K₁ (above K K₁ S) z₁ := by
    refine cls_congr _ _ _ (fun R hR => ?_) fun R => ?_
    · obtain ⟨v, hv, hR⟩ := hR
      have no : ¬ Over K K₁ R w := fun h => hw (over_unique (show Over K K₁ R v from hR) h ▸ hv)
      rw [z₁out R no, hy₁.2 R fun h => no (h.symm ▸ hQ)]
    · by_cases h : R = Q
      · subst h
        rw [z₁in R hQ, v_algebraMap, hy₁.1, bv]
        rfl
      · rw [hy₁.2 R h, map_one]
        by_cases hR : Over K K₁ R w
        · rw [z₁in R hR, v_algebraMap, bv' R hR h]
        · rw [z₁out R hR, map_one]
  have e : cls K S z = cls K S (y ^ Q.asIdeal.inertiaDeg (𝓞 K)) := by
    refine cls_congr _ _ _ (fun v hv => ?_) fun v => ?_
    · have n : v ≠ w := fun h => hw (h ▸ hv)
      rw [zout v n, pow_apply, hy.2 v n, one_pow]
    · by_cases n : v = w
      · subst n
        have en : (Algebra.intNorm (𝓞 K) (𝓞 K₁) b : K) = Algebra.norm K (b : K₁) :=
          Algebra.algebraMap_intNorm (L := K₁) b
        rw [zw, pow_apply, map_pow, hy.1, ← en, v_algebraMap, nv]
        show _ = WithZero.exp (-1 : ℤ) ^ _
        rw [← WithZero.exp_nsmul]
        simp
      · rw [zout v n, pow_apply, hy.2 v n, one_pow]
  rw [e₁, hN w (Units.mk0 (b : K₁) bne') z₁ z z₁in z₁out zw zout, e]
  rfl

theorem nrm_pow {Q : FinitePlaceType K₁} {w : FinitePlaceType K} (hQ : Over K K₁ Q w) :
    nrm K₁ Q = nrm K w ^ Q.asIdeal.inertiaDeg (𝓞 K) := by
  have : Q.asIdeal.IsMaximal := Q.isMaximal
  have : w.asIdeal.IsMaximal := w.isMaximal
  have : Q.asIdeal.LiesOver w.asIdeal := ⟨hQ.symm⟩
  rw [nrm, nrm, ← Ideal.absNorm_relNorm (R := 𝓞 K), Ideal.relNorm_eq_pow_of_isMaximal Q.asIdeal w.asIdeal, map_pow]

end ArtinAllFieldsLemmas.FrobeniusNorm

namespace ArtinAllFieldsProofs.Z.B
open ArtinAllFieldsLemmas.FrobeniusNorm

theorem headFrobNorm_holds : ArtinAllFieldsProofs.Z.B.HeadFrobNorm := by
  unfold ArtinAllFieldsProofs.Z.B.HeadFrobNorm
  intro K _ _ K₁ _ _ _ S N hN w hw Q hQ y₁ hy₁ y hy
  exact ⟨frob_norm S N hN w hw Q hQ y₁ hy₁ y hy, nrm_pow hQ⟩

end ArtinAllFieldsProofs.Z.B
