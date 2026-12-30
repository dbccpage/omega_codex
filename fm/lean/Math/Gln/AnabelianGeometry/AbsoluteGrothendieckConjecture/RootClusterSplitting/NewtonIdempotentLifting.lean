import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplitting.Basic

open Polynomial Filter Topology

namespace AbsoluteGrothendieck

noncomputable section

variable {K B : Type*} [NontriviallyNormedField K] [NormedAddCommGroup B] [NormedSpace K B]

def newtonIdempotentPoly : ℕ → ℤ[X]
  | 0 => X
  | k + 1 => 3 * newtonIdempotentPoly k ^ 2 - 2 * newtonIdempotentPoly k ^ 3

theorem newtonIdempotentPoly_sq_sub (k : ℕ) :
    ∃ h : ℤ[X], newtonIdempotentPoly k ^ 2 - newtonIdempotentPoly k = (X ^ 2 - X) ^ (2 ^ k) * h := by
  induction k with
  | zero => exact ⟨1, by simp [newtonIdempotentPoly]⟩
  | succ k ih =>
    obtain ⟨h, hh⟩ := ih
    have e : newtonIdempotentPoly (k + 1) ^ 2 - newtonIdempotentPoly (k + 1) =
        -((newtonIdempotentPoly k ^ 2 - newtonIdempotentPoly k) ^ 2 * (3 - 2 * newtonIdempotentPoly k) * (1 + 2 * newtonIdempotentPoly k)) := by
      simp only [newtonIdempotentPoly]; ring
    refine ⟨-(h ^ 2 * (3 - 2 * newtonIdempotentPoly k) * (1 + 2 * newtonIdempotentPoly k)), ?_⟩
    rw [e, hh, pow_succ 2 k, pow_mul]; ring

theorem newtonIdempotentPoly_succ_sub (k : ℕ) :
    ∃ g : ℤ[X], newtonIdempotentPoly (k + 1) - newtonIdempotentPoly k = (X ^ 2 - X) ^ (2 ^ k) * g := by
  obtain ⟨h, hh⟩ := newtonIdempotentPoly_sq_sub k
  have e : newtonIdempotentPoly (k + 1) - newtonIdempotentPoly k = -((newtonIdempotentPoly k ^ 2 - newtonIdempotentPoly k) * (2 * newtonIdempotentPoly k - 1)) := by
    simp only [newtonIdempotentPoly]; ring
  refine ⟨-(h * (2 * newtonIdempotentPoly k - 1)), ?_⟩
  rw [e, hh]; ring

theorem newtonIdempotentPoly_sub_X (k : ℕ) : ∃ g : ℤ[X], newtonIdempotentPoly k - X = (X ^ 2 - X) * g := by
  induction k with
  | zero => exact ⟨0, by simp [newtonIdempotentPoly]⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨g', hg'⟩ := newtonIdempotentPoly_succ_sub k
    obtain ⟨c, hc⟩ : (X ^ 2 - X : ℤ[X]) ∣ (X ^ 2 - X) ^ (2 ^ k) :=
      dvd_pow_self _ (pow_ne_zero _ two_ne_zero)
    refine ⟨c * g' + g, ?_⟩
    rw [show newtonIdempotentPoly (k + 1) - X = (newtonIdempotentPoly (k + 1) - newtonIdempotentPoly k) + (newtonIdempotentPoly k - X) by ring,
      hg', hg, hc]; ring

section ultra

variable [IsUltrametricDist B]

theorem zsmul_norm (c : ℤ) (T : B →L[K] B) : ‖c • T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have : (c • T) x = c • T x := by simp
  rw [this]
  exact (IsUltrametricDist.norm_zsmul_le _ _).trans (T.le_opNorm x)

theorem commute_aeval_intPolynomial {S T : B →L[K] B} (h : Commute S T) (p : ℤ[X]) : Commute S (aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add_right hq
  | monomial n a =>
    rw [aeval_monomial, algebraMap_int_eq, eq_intCast]
    exact (Int.cast_commute a S).symm.mul_right (h.pow_right n)

theorem aeval_mul_mul_idempotent {F e0 : B →L[K] B} (he0 : IsIdempotentElem e0) (hFe0 : Commute F e0)
    (p q : ℤ[X]) : aeval F (p * q) * e0 = (aeval F p * e0) * (aeval F q * e0) := by
  have hc := commute_aeval_intPolynomial hFe0.symm q
  rw [map_mul]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, hc.eq, mul_assoc, he0.eq]

theorem aeval_pow_mul_mul_idempotent {F e0 : B →L[K] B} (he0 : IsIdempotentElem e0) (hFe0 : Commute F e0)
    (m : ℕ) (p q : ℤ[X]) :
    aeval F (p ^ m * q) * e0 = (aeval F p * e0) ^ m * (aeval F q * e0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show p ^ (m + 1) * q = p * (p ^ m * q) by ring, aeval_mul_mul_idempotent he0 hFe0, ih, pow_succ',
      mul_assoc (aeval F p * e0)]

theorem aeval_mul_idempotent_pow_succ {F e0 : B →L[K] B} (he0 : IsIdempotentElem e0) (hFe0 : Commute F e0)
    (n : ℕ) (q : ℤ[X]) : (aeval F q * e0) ^ (n + 1) = aeval F (q ^ (n + 1)) * e0 := by
  rw [pow_succ, ← aeval_pow_mul_mul_idempotent he0 hFe0, pow_succ]

theorem exists_bound_norm_aeval_mul_idempotent {F e0 : B →L[K] B} (he0 : IsIdempotentElem e0) (hFe0 : Commute F e0)
    (hF : hasPowerGrowthLe (F * e0) 1) : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : ℤ[X], ‖aeval F p * e0‖ ≤ D := by
  obtain ⟨C, hC⟩ := hF
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨C * ‖e0‖, mul_nonneg hC0 (norm_nonneg _), fun p => ?_⟩
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine opNorm_sum_le_of_forall_le _ _ (mul_nonneg hC0 (norm_nonneg _)) fun i _ => ?_
  rw [smul_mul_assoc]
  refine (zsmul_norm _ _).trans ?_
  have : F ^ i * e0 = (F * e0) ^ i * e0 := by
    rw [hFe0.mul_pow, mul_assoc, ← pow_succ, he0.pow_succ_eq]
  rw [this]
  refine (norm_mul_le _ _).trans ?_
  have := hC i
  rw [one_pow, mul_one] at this
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

theorem hasPowerGrowthLe_max_zero {T : B →L[K] B} {θ : ℝ} (h : hasPowerGrowthLe T θ) : hasPowerGrowthLe T (max θ 0) := by
  obtain ⟨C, hC⟩ := h
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  rcases le_total 0 θ with hθ | hθ
  · exact ⟨C, by rwa [max_eq_left hθ]⟩
  · refine ⟨C, fun n => ?_⟩
    rw [max_eq_right hθ]
    cases n with
    | zero => simpa using hC 0
    | succ n =>
      have h1 : ‖T‖ ≤ 0 := by
        have := hC 1
        rw [pow_one, pow_one] at this
        exact this.trans (mul_nonpos_of_nonneg_of_nonpos hC0 hθ)
      have h2 : ‖T‖ = 0 := le_antisymm h1 (norm_nonneg _)
      have := norm_pow_le' T (Nat.succ_pos n)
      rw [h2, zero_pow (Nat.succ_ne_zero n)] at this
      simpa [zero_pow (Nat.succ_ne_zero n)] using this

theorem gr_idem {e : B →L[K] B} (he : IsIdempotentElem e) : hasPowerGrowthLe e 1 := by
  refine ⟨max ‖e‖ ‖(1 : B →L[K] B)‖, fun n => ?_⟩
  cases n with
  | zero => simp
  | succ n => rw [he.pow_succ_eq]; simp

end ultra

theorem exists_idempotent_lift_newton [IsUltrametricDist B] [CompleteSpace B] {F e0 : B →L[K] B}
    (he0 : IsIdempotentElem e0) (hFe0 : Commute F e0) (hF : hasPowerGrowthLe (F * e0) 1) {θ : ℝ}
    (hθ : θ < 1) (ht : hasPowerGrowthLe (F * (1 - F) * e0) θ) :
    ∃ e : B →L[K] B, IsIdempotentElem e ∧ e * e0 = e ∧
      (∀ S : B →L[K] B, Commute S F → Commute S e0 → Commute S e) ∧
      (∃ Y : B →L[K] B, (∀ S : B →L[K] B, Commute S F → Commute S e0 → Commute S Y) ∧
        Y * F * e = e ∧ hasPowerGrowthLe (Y * e) 1) ∧
      (∃ Y : B →L[K] B, (∀ S : B →L[K] B, Commute S F → Commute S e0 → Commute S Y) ∧
        Y * (1 - F) * (e0 - e) = e0 - e ∧ hasPowerGrowthLe (Y * (e0 - e)) 1) := by
  have hu : hasPowerGrowthLe ((F ^ 2 - F) * e0) (max θ 0) := by
    have h1 : (F ^ 2 - F) * e0 = (-1 : K) • (F * (1 - F) * e0) := by
      rw [neg_one_smul]; noncomm_ring
    have h2 := hasPowerGrowthLe_smul (-1 : K) ht
    rw [norm_neg, norm_one, one_mul, ← h1] at h2
    exact hasPowerGrowthLe_max_zero h2
  set θ0 := max θ 0 with hθ0def
  have hθ0 : θ0 < 1 := max_lt hθ one_pos
  have hθ00 : 0 ≤ θ0 := le_max_right _ _
  obtain ⟨Cu, hCu⟩ := hu
  have hCu0 : 0 ≤ Cu := by simpa using (norm_nonneg _).trans (hCu 0)
  obtain ⟨D, hD0, hD⟩ := exists_bound_norm_aeval_mul_idempotent he0 hFe0 hF
  have hPX2 : aeval F (X ^ 2 - X : ℤ[X]) = F ^ 2 - F := by simp
  have key : ∀ (m : ℕ) (q : ℤ[X]), ‖aeval F ((X ^ 2 - X) ^ m * q) * e0‖ ≤ Cu * θ0 ^ m * D := by
    intro m q
    rw [aeval_pow_mul_mul_idempotent he0 hFe0, hPX2]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hCu m) (hD q) (norm_nonneg _) (mul_nonneg hCu0 (pow_nonneg hθ00 m)))
  have hsmall : ∀ k : ℕ, Cu * θ0 ^ (2 ^ k) * D ≤ Cu * D * θ0 ^ k := by
    intro k
    have : θ0 ^ (2 ^ k) ≤ θ0 ^ k := pow_le_pow_of_le_one hθ00 hθ0.le (Nat.lt_two_pow_self).le
    calc Cu * θ0 ^ (2 ^ k) * D = Cu * D * θ0 ^ (2 ^ k) := by ring
      _ ≤ Cu * D * θ0 ^ k := mul_le_mul_of_nonneg_left this (mul_nonneg hCu0 hD0)
  have hlim : Tendsto (fun k : ℕ => Cu * D * θ0 ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ00 hθ0).const_mul (Cu * D)
  set E : ℕ → B →L[K] B := fun k => aeval F (newtonIdempotentPoly k) * e0 with hEdef
  have hcau : CauchySeq E := by
    refine cauchySeq_of_le_geometric θ0 (Cu * D) hθ0 fun k => ?_
    obtain ⟨g, hg⟩ := newtonIdempotentPoly_succ_sub k
    rw [dist_eq_norm']
    simp only [hEdef]
    rw [← sub_mul, ← map_sub, hg]
    exact (key _ g).trans (hsmall k)
  obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hcau
  have hidem : IsIdempotentElem e := by
    have h1 : Tendsto (fun k => E k * E k - E k) atTop (𝓝 (e * e - e)) := (he.mul he).sub he
    have h2 : Tendsto (fun k => E k * E k - E k) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) hlim
      obtain ⟨h, hh⟩ := newtonIdempotentPoly_sq_sub k
      simp only [hEdef]
      rw [← aeval_mul_mul_idempotent he0 hFe0, ← sub_mul, ← map_sub, ← sq, hh]
      exact (key _ h).trans (hsmall k)
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  have heeo : e * e0 = e := by
    have h1 : (fun k => E k * e0) = E := by
      funext k; simp only [hEdef]; rw [mul_assoc, he0.eq]
    have h2 := he.mul_const e0
    rw [h1] at h2
    exact tendsto_nhds_unique h2 he
  have hcomm : ∀ S : B →L[K] B, Commute S F → Commute S e0 → Commute S e := by
    intro S hSF hSe0
    have h1 : (fun k => E k * S) = fun k => S * E k := by
      funext k; exact (((commute_aeval_intPolynomial hSF (newtonIdempotentPoly k)).mul_right hSe0).eq).symm
    have h2 := he.mul_const S
    rw [h1] at h2
    exact tendsto_nhds_unique (he.const_mul S) h2
  have hFe : Commute F e := hcomm F (Commute.refl F) hFe0
  have he0e : Commute e0 e := hcomm e0 hFe0.symm (Commute.refl e0)
  have he0e' : e0 * e = e := he0e.eq.trans heeo
  have hnil : hasPowerGrowthLe (e - F * e0) θ0 := by
    have hb : ∀ n : ℕ, ‖(e - F * e0) ^ (n + 1)‖ ≤ Cu * θ0 ^ (n + 1) * D := by
      intro n
      have h1 : Tendsto (fun k => ‖(E k - F * e0) ^ (n + 1)‖) atTop
          (𝓝 ‖(e - F * e0) ^ (n + 1)‖) := ((he.sub_const _).pow (n + 1)).norm
      refine le_of_tendsto' h1 fun k => ?_
      obtain ⟨g, hg⟩ := newtonIdempotentPoly_sub_X k
      have h2 : E k - F * e0 = aeval F (newtonIdempotentPoly k - X) * e0 := by
        simp only [hEdef]; rw [map_sub, aeval_X, sub_mul]
      rw [h2, aeval_mul_idempotent_pow_succ he0 hFe0, hg, mul_pow]
      exact key _ _
    refine ⟨max (Cu * D) ‖(1 : B →L[K] B)‖, fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      refine (hb n).trans ?_
      calc Cu * θ0 ^ (n + 1) * D = Cu * D * θ0 ^ (n + 1) := by ring
        _ ≤ max (Cu * D) ‖(1 : B →L[K] B)‖ * θ0 ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hθ00 _)
  have hY1 : ∃ Y : B →L[K] B, (∀ S : B →L[K] B, Commute S F → Commute S e0 → Commute S Y) ∧
      Y * F * e = e ∧ hasPowerGrowthLe (Y * e) 1 := by
    have hZe : Commute (e - F) e := (Commute.refl e).sub_left hFe
    have hZ : (e - F) * e = (e - F * e0) * e := by
      rw [sub_mul, sub_mul, mul_assoc F e0 e, he0e']
    have hc : Commute (e - F * e0) e := (Commute.refl e).sub_left (hFe.mul_left he0e)
    have hgr := hasPowerGrowthLe_mul hc hnil (gr_idem hidem) hθ00 zero_le_one
    rw [mul_one, ← hZ] at hgr
    obtain ⟨Y, hYc, hYe, hYg⟩ := exists_neumann_series_on_idempotent hidem hZe hθ0 hgr
    have h1 : (1 - (e - F)) * e = F * e := by
      rw [show (1 : B →L[K] B) - (e - F) = 1 - e + F by abel, add_mul, sub_mul, one_mul,
        hidem.eq, sub_self, zero_add]
    rw [mul_assoc, h1, ← mul_assoc] at hYe
    exact ⟨Y, fun S hSF hSe0 => hYc S ((hcomm S hSF hSe0).sub_right hSF) (hcomm S hSF hSe0),
      hYe, hYg⟩
  have hY2 : ∃ Y : B →L[K] B, (∀ S : B →L[K] B, Commute S F → Commute S e0 → Commute S Y) ∧
      Y * (1 - F) * (e0 - e) = e0 - e ∧ hasPowerGrowthLe (Y * (e0 - e)) 1 := by
    have he' : IsIdempotentElem (e0 - e) := by
      rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, he0.eq, hidem.eq, he0e', heeo]; abel
    have hZe : Commute (F - e) (e0 - e) :=
      (hFe0.sub_right hFe).sub_left (he0e.symm.sub_right (Commute.refl e))
    have hZ : (F - e) * (e0 - e) = (F * e0 - e) * (e0 - e) := by
      simp only [sub_mul, mul_sub, mul_assoc, he0.eq, hidem.eq, he0e', heeo]
    have hc : Commute (F * e0 - e) (e0 - e) :=
      ((hFe0.sub_right hFe).mul_left ((Commute.refl e0).sub_right he0e)).sub_left
        (he0e.symm.sub_right (Commute.refl e))
    have hn : hasPowerGrowthLe (F * e0 - e) θ0 := by
      have h2 := hasPowerGrowthLe_smul (-1 : K) hnil
      rwa [norm_neg, norm_one, one_mul, neg_one_smul, neg_sub] at h2
    have hgr := hasPowerGrowthLe_mul hc hn (gr_idem he') hθ00 zero_le_one
    rw [mul_one, ← hZ] at hgr
    obtain ⟨Y, hYc, hYe, hYg⟩ := exists_neumann_series_on_idempotent he' hZe hθ0 hgr
    have h1 : (1 - (F - e)) * (e0 - e) = (1 - F) * (e0 - e) := by
      rw [show (1 : B →L[K] B) - (F - e) = 1 - F + e by abel, add_mul, mul_sub e, heeo,
        hidem.eq, sub_self, add_zero]
    rw [mul_assoc, h1, ← mul_assoc] at hYe
    exact ⟨Y, fun S hSF hSe0 => hYc S (hSF.sub_right (hcomm S hSF hSe0))
      (hSe0.sub_right (hcomm S hSF hSe0)), hYe, hYg⟩
  exact ⟨e, hidem, heeo, hcomm, hY1, hY2⟩

end

end AbsoluteGrothendieck
