import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedUniformWeights.TraceOfPowers

namespace AbsoluteGrothendieck.UniformWeights.CapU
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem trace_conj_eq_one_of_free {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) (hFr : IsFreeProP p (⊤ : Subgroup F))
    (N : Subgroup F) (hNn : N.Normal) (hNo : IsOpen (N : Set F)) (d : F)
    (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hdN : d ∉ N) (hc : CSpecC p N d c) :
    LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) c = 1 := by
  classical
  obtain ⟨g, a0, ha0⟩ := hFr
  have := hNn
  have : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  have hrk : ∀ V : Subgroup F, IsOpen (V : Set F) →
      Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p V) + V.index = 1 + V.index * g := by
    intro V hV
    obtain ⟨h', a', ha', he⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.schreier_exists_freeSys_rank p hP a0 ha0 V hV
    rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.finrank_hc_eq_of_freeSys p V hV a' ha']
    exact he
  have hfd : ∀ V : Subgroup F, IsOpen (V : Set F) → FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) := by
    intro V hV
    obtain ⟨h', a', ha', -⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.schreier_exists_freeSys_rank p hP a0 ha0 V hV
    exact finiteDimensional_continuousHom_of_free p V hV a' ha'
  have hMo : ∀ e : F, IsOpen ((zpowersQuotientPreimage N e : Subgroup F) : Set F) := fun e =>
    Subgroup.isOpen_mono (le_zpowersQuotientPreimage N e) hNo
  have := hfd N hNo
  have := hfd _ (hMo d)
  have := hfd _ (hMo (d ^ p))
  obtain ⟨n, hn⟩ := hP N hNo hNn
  have hdvd : orderOf (d : F ⧸ N) ∣ p ^ n := by
    rw [← hn]
    exact orderOf_dvd_natCard _
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow hp.out).1 hdvd
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [pow_zero, orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at hs
    exact hdN hs
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hs' : orderOf ((d ^ p : F) : F ⧸ N) = p ^ t := by
    rw [QuotientGroup.mk_pow, orderOf_pow_of_dvd hp.out.ne_zero
      (by rw [hs]; exact dvd_pow_self p (Nat.succ_ne_zero t)), hs, pow_succ,
      Nat.mul_div_cancel _ hp.out.pos]
  have hco : c ^ p ^ (t + 1) = 1 := by
    have hmem : d ^ p ^ (t + 1) ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hs, pow_orderOf_eq_one]
    exact conjPullback_eq_one_of_mem p N _ hmem _ (cSpecC_pow p N hNn d c hc _)
  obtain ⟨h, aN, haN, -⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.schreier_exists_freeSys_rank p hP a0 ha0 N hNo
  have hgen : ∀ k, ¬ p ∣ k →
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (c ^ k) = LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) c := fun k hk =>
    trace_pow_coprime_eq_of_free p N hNo aN haN d (fun x hx => hNn.conj_mem x hx d) c hc (t + 1) k hco
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hk))
  have S1 := sum_trace_conj_pow_eq_orderOf_mul_finrank p N hNo d c hc
  have S2 := sum_trace_conj_pow_eq_orderOf_mul_finrank p N hNo (d ^ p) (c ^ p) (cSpecC_pow p N hNn d c hc p)
  rw [hs] at S1
  rw [hs'] at S2
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p ^ (t + 1))) (fun k => p ∣ k)] at S1
  have hfil : (Finset.range (p ^ (t + 1))).filter (fun k => p ∣ k) =
      (Finset.range (p ^ t)).image (fun m => p * m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, m, rfl⟩
      refine ⟨m, ?_, rfl⟩
      rw [pow_succ'] at hk
      exact Nat.lt_of_mul_lt_mul_left hk
    · rintro ⟨m, hm, rfl⟩
      refine ⟨?_, dvd_mul_right p m⟩
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hm hp.out.pos
  have hcard : ((Finset.range (p ^ (t + 1))).filter (fun k => ¬ p ∣ k)).card = p ^ t * (p - 1) := by
    rw [← Nat.totient_prime_pow_succ hp.out, Nat.totient]
    congr 1
    apply Finset.filter_congr
    intro k _
    rw [Nat.coprime_pow_left_iff (Nat.succ_pos t), Nat.Prime.coprime_iff_not_dvd hp.out]
  have hS3 : ∑ k ∈ (Finset.range (p ^ (t + 1))).filter (fun k => ¬ p ∣ k),
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (c ^ k) =
        ((p ^ t * (p - 1) : ℕ) : ℂ_[p]) * LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) c := by
    rw [Finset.sum_congr rfl (fun k hk => hgen k (Finset.mem_filter.1 hk).2), Finset.sum_const,
      hcard, nsmul_eq_mul]
  have hS4 : ∑ k ∈ (Finset.range (p ^ (t + 1))).filter (fun k => p ∣ k),
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (c ^ k) =
        ∑ m ∈ Finset.range (p ^ t), LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) ((c ^ p) ^ m) := by
    rw [hfil, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp.out.pos hxy)]
    simp only [pow_mul]
  rw [hS4, hS3, S2] at S1
  have hI := Subgroup.relIndex_mul_index (le_zpowersQuotientPreimage N d)
  rw [relIndex_eq_orderOf_quotient N hNo d, hs] at hI
  have hI' := Subgroup.relIndex_mul_index (le_zpowersQuotientPreimage N (d ^ p))
  rw [relIndex_eq_orderOf_quotient N hNo (d ^ p), hs'] at hI'
  have rM := hrk _ (hMo d)
  have rM' := hrk _ (hMo (d ^ p))
  have hIc : ((p : ℂ_[p]) ^ (t + 1)) * ((zpowersQuotientPreimage N d).index : ℂ_[p]) = (N.index : ℂ_[p]) := by
    exact_mod_cast hI
  have hIc' : ((p : ℂ_[p]) ^ t) * ((zpowersQuotientPreimage N (d ^ p)).index : ℂ_[p]) = (N.index : ℂ_[p]) := by
    exact_mod_cast hI'
  have rMc : (Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (zpowersQuotientPreimage N d)) : ℂ_[p]) + ((zpowersQuotientPreimage N d).index : ℂ_[p]) =
      1 + ((zpowersQuotientPreimage N d).index : ℂ_[p]) * (g : ℂ_[p]) := by
    exact_mod_cast rM
  have rMc' : (Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (zpowersQuotientPreimage N (d ^ p))) : ℂ_[p]) +
      ((zpowersQuotientPreimage N (d ^ p)).index : ℂ_[p]) =
      1 + ((zpowersQuotientPreimage N (d ^ p)).index : ℂ_[p]) * (g : ℂ_[p]) := by
    exact_mod_cast rM'
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.out.one_le, Nat.cast_one] at S1
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hp1 : (p : ℂ_[p]) - 1 ≠ 0 := sub_ne_zero.2 (Nat.cast_ne_one.2 hp.out.one_lt.ne')
  have hφ : (p : ℂ_[p]) ^ t * ((p : ℂ_[p]) - 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hp0) hp1
  apply mul_left_cancel₀ hφ
  linear_combination S1 + ((p : ℂ_[p]) ^ t * p) * rMc - ((p : ℂ_[p]) ^ t) * rMc' +
    ((g : ℂ_[p]) - 1) * hIc + (1 - (g : ℂ_[p])) * hIc'

end
end AbsoluteGrothendieck.UniformWeights.CapU
