import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.AdditiveCharacterContinuity
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GaussIntegral

open scoped Classical Topology
open NumberField IsDedekindDomain LocalCorrespondence ArtinGalois.AutZ ArtinGalois.OddCardinalityValueVanishing Filter
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality
variable {K : Type} [Field K] [NumberField K]

theorem ev_natCast (v : RamanujanSelberg.Pl K) (n : ℕ) : AutomorphicRepresentationsGL.ev v (n : AutomorphicRepresentationsGL.FiniteAdeles₄ K) = AdelicSymplecticBasics.toV v (n : K) := by
  rw [map_natCast, map_natCast]

theorem exists_level (φ : AddChar (AutomorphicRepresentationsGL.FiniteAdeles₄ K) Circle) (hφ : Continuous φ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ y ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K, φ ((N : AutomorphicRepresentationsGL.FiniteAdeles₄ K) * y) = 1 := by
  by_contra H
  push Not at H
  choose y hy hne using fun k : ℕ => H ((k.factorial) ^ k) (pow_ne_zero _ k.factorial_ne_zero)
  have : ∀ k, ∃ m : ℕ, 1 ≤ ‖(φ (m • ((((k.factorial) ^ k : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ K) * y k)) : ℂ) - 1‖ := fun k => by
    by_contra h
    push Not at h
    refine hne k (Circle.ext (AdelicSymplecticBasics.no_small (Circle.norm_coe _) fun m => ?_))
    rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow]
    exact h m
  choose m hm using this
  have t : Tendsto (fun k => m k • ((((k.factorial) ^ k : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ K) * y k)) atTop (𝓝 0) := by
    refine AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.tendsto_nhds_of_unique_mapClusterPt
      (.of_forall fun k => nsmul_mem ((AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K).mul_mem (natCast_mem _ _) (hy k)) _) fun z _ hz => ?_
    refine AutomorphicRepresentationsGL.ext_ev fun v => ?_
    have a := hz.continuousAt_comp (AutomorphicRepresentationsGL.ev_cont v).continuousAt
    have hq : Ideal.absNorm v.asIdeal ≠ 0 := fun e => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    have hlt : ‖AdelicSymplecticBasics.toV v ((Ideal.absNorm v.asIdeal : ℕ) : K)‖ < 1 := by
      have h0 := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := v) ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K)).2
        (by simpa using Ideal.absNorm_mem v.asIdeal)
      simpa using h0
    have b : Tendsto (AutomorphicRepresentationsGL.ev v ∘ fun k => m k • ((((k.factorial) ^ k : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ K) * y k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt)
      filter_upwards [eventually_ge_atTop (Ideal.absNorm v.asIdeal)] with k hk
      obtain ⟨c, hc⟩ := pow_dvd_pow_of_dvd (Nat.dvd_factorial (Nat.pos_of_ne_zero hq) hk) k
      rw [Function.comp, hc, nsmul_eq_mul, map_mul, map_mul, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow,
        norm_mul, norm_mul, norm_mul, norm_pow, ev_natCast v (Ideal.absNorm v.asIdeal)]
      have e1 : ∀ n : ℕ, ‖AutomorphicRepresentationsGL.ev v (n : AutomorphicRepresentationsGL.FiniteAdeles₄ K)‖ ≤ 1 := fun n => natCast_mem (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K) n v
      calc ‖AutomorphicRepresentationsGL.ev v ((m k : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ K)‖ *
            (‖AdelicSymplecticBasics.toV v ((Ideal.absNorm v.asIdeal : ℕ) : K)‖ ^ k * ‖AutomorphicRepresentationsGL.ev v (c : AutomorphicRepresentationsGL.FiniteAdeles₄ K)‖ * ‖AutomorphicRepresentationsGL.ev v (y k)‖)
          ≤ 1 * (‖AdelicSymplecticBasics.toV v ((Ideal.absNorm v.asIdeal : ℕ) : K)‖ ^ k * 1 * 1) := by
            gcongr
            · exact e1 _
            · exact e1 _
            · exact hy k v
        _ = _ := by ring
    rw [map_zero]
    exact eq_of_nhds_neBot (a.clusterPt.mono b)
  have h1 : Tendsto (fun k => ‖(φ (m k • ((((k.factorial) ^ k : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ K) * y k)) : ℂ) - 1‖)
      atTop (𝓝 0) := by
    have hc : Continuous fun z => ‖((φ z : Circle) : ℂ) - 1‖ :=
      ((continuous_subtype_val.comp hφ).sub continuous_const).norm
    have h0 := (hc.tendsto 0).comp t
    simp only [AddChar.map_zero_eq_one, Circle.coe_one, sub_self, norm_zero] at h0
    exact h0
  obtain ⟨k, hk⟩ := (h1.eventually_lt_const one_pos).exists
  exact absurd (hm k) (not_le.2 hk)

def Away (w : RamanujanSelberg.Pl K) (r : K) : Prop := ∀ u, u ≠ w → ‖AdelicSymplecticBasics.toV u r‖ ≤ 1

theorem exists_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : mixedEmbedding.mixedSpace K,
    ∃ a : 𝓞 K, ‖x - mixedEmbedding K (a : K)‖ ≤ C := by
  refine ⟨∑ i, ‖mixedEmbedding.latticeBasis K i‖, Finset.sum_nonneg fun i _ => norm_nonneg _, fun x => ?_⟩
  have hm := (ZSpan.floor (mixedEmbedding.latticeBasis K) x).2
  rw [mixedEmbedding.mem_span_latticeBasis] at hm
  obtain ⟨a, ha⟩ := hm
  refine ⟨a, ?_⟩
  have h := ZSpan.norm_fract_le (mixedEmbedding.latticeBasis K) x
  rw [ZSpan.fract_apply] at h
  rw [← ha] at h
  exact h

theorem dense_away (w : RamanujanSelberg.Pl K) (x : mixedEmbedding.mixedSpace K) :
    x ∈ closure {z | ∃ r : K, Away w r ∧ mixedEmbedding K r = z} := by
  obtain ⟨C, C0, hC⟩ := exists_bound (K := K)
  obtain ⟨g, hg⟩ := NormedField.exists_one_lt_norm (AdelicSymplecticBasics.Fv K w)
  obtain ⟨t, ht1, ht2⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx (Pi.single (M := fun v => AdelicSymplecticBasics.Fv K v) w g)
    ((Set.finite_singleton w).eventually_cofinite_notMem.mono fun v hv => by
      rw [Pi.single_eq_of_ne hv]; simp) {w} one_pos
  have tw : 1 < ‖AdelicSymplecticBasics.toV w t‖ := by
    have h := ht1 w (Finset.mem_singleton_self w)
    rw [Pi.single_eq_same] at h
    by_contra hh
    have := SymplecticTransfer.norm_add_le_of_le_local h (not_lt.1 hh)
    rw [sub_add_cancel] at this
    exact absurd this (not_le.2 hg)
  have tA : Away w t := fun u hu => by
    have h := ht2 u (by simpa using hu)
    rw [Pi.single_eq_of_ne hu, zero_sub, norm_neg] at h
    exact h
  choose a ha using fun n : ℕ => hC (mixedEmbedding K (t ^ n))
  obtain ⟨l, -, φ, hφ, hl⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := 0) (r := C))
    (x := fun n => mixedEmbedding K (t ^ n) - mixedEmbedding K (a n : K)) fun n => by simpa using ha n
  let d : ℕ → K := fun k => (t ^ φ (k + 1) - (a (φ (k + 1)) : K)) - (t ^ φ k - (a (φ k) : K))
  have hd : Tendsto (fun k => mixedEmbedding K (d k)) atTop (𝓝 0) := by
    have := ((hl.comp (tendsto_add_atTop_nat 1)).sub hl)
    simpa [d, sub_self] using this
  have dA : ∀ k, Away w (d k) := fun k u hu => by
    have p : ∀ n, ‖AdelicSymplecticBasics.toV u (t ^ n - (a n : K))‖ ≤ 1 := fun n => by
      rw [map_sub]
      refine SymplecticTransfer.norm_sub_le_of_le_local ?_ (SymplecticTransfer.norm_toCompletion_integer_le_one _)
      rw [map_pow, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (tA u hu)
    show ‖AdelicSymplecticBasics.toV u (_ - _)‖ ≤ 1
    rw [map_sub]
    exact SymplecticTransfer.norm_sub_le_of_le_local (p _) (p _)
  have d0 : ∀ k, d k ≠ 0 := fun k e => by
    have e' : t ^ φ (k + 1) = t ^ φ k + ((a (φ (k + 1)) - a (φ k) : 𝓞 K) : K) := by
      simp only [d] at e
      push_cast
      linear_combination e
    have h1 : ‖AdelicSymplecticBasics.toV w (t ^ φ (k + 1))‖ ≤ ‖AdelicSymplecticBasics.toV w t‖ ^ φ k := by
      rw [e', map_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [map_pow, norm_pow]
      · exact (SymplecticTransfer.norm_toCompletion_integer_le_one _).trans (one_le_pow₀ tw.le)
    rw [map_pow, norm_pow] at h1
    exact absurd h1 (not_le.2 (pow_lt_pow_right₀ tw (hφ k.lt_succ_self)))
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hd' := (tendsto_zero_iff_norm_tendsto_zero.1 hd).mul_const C
  rw [zero_mul] at hd'
  obtain ⟨k, hk⟩ := (hd'.eventually_lt_const hε).exists
  obtain ⟨b, hb⟩ := hC (mixedEmbedding K (d k)⁻¹ * x)
  refine ⟨mixedEmbedding K (d k * b), ⟨_, fun u hu => ?_, rfl⟩, ?_⟩
  · rw [map_mul, norm_mul]
    exact mul_le_one₀ (dA k u hu) (norm_nonneg _) (SymplecticTransfer.norm_toCompletion_integer_le_one b)
  rw [dist_eq_norm, map_mul]
  clear hl
  calc ‖x - mixedEmbedding K (d k) * mixedEmbedding K (b : K)‖
      = ‖mixedEmbedding K (d k) * (mixedEmbedding K (d k)⁻¹ * x - mixedEmbedding K (b : K))‖ := by
        rw [mul_sub, ← mul_assoc, ← map_mul _ (d k) (d k)⁻¹, mul_inv_cancel₀ (d0 k), map_one, one_mul]
    _ ≤ ‖mixedEmbedding K (d k)‖ * C := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    _ < ε := hk

end ArtinGaloisProofs.SplitTateLocalConstantDuality
