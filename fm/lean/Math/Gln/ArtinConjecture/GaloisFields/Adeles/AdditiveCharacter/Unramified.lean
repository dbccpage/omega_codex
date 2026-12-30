import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.LocalComponents
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors
noncomputable section
namespace ArtinGaloisProofs.AdditiveCharacterLocal
variable {k : Type} [Field k] [NumberField k] {ψ : AddChar (AdeleRing (𝓞 k) k) Circle} [DecidableEq (AdelicSymplecticBasics.Pl k)]

theorem cast_c (c : ℕ) : (((c : 𝓞 k)) : k) = (c : k) := by simp

theorem fin_B (hc : Continuous ψ) (hk : ∀ a : k, ψ (algebraMap k (AdeleRing (𝓞 k) k) a) = 1) (hne : ψ ≠ 1) :
    {v : AdelicSymplecticBasics.Pl k | ∀ y : v.adicCompletion k, ‖y‖ ≤ SymplecticTransfer.qv v → ψ (mk 0 (sg v y)) = 1}.Finite := by
  by_contra hinf
  refine hne (key hc hk fun δ hδ => ?_)
  obtain ⟨c, c0, hc'⟩ := exists_c hc
  have c0' : (c : k) ≠ 0 := by exact_mod_cast c0
  set M : ℝ := 1 + ∑ w : InfinitePlace k, w (c : k) with hM
  have hM0 : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun w _ => w.1.nonneg _)
  have hwc : ∀ w : InfinitePlace k, w (c : k) ≤ M := fun w => by
    have := Finset.single_le_sum (f := fun w : InfinitePlace k => w (c : k)) (fun w _ => w.1.nonneg _)
      (Finset.mem_univ w)
    linarith
  have hε : 0 < δ / M := div_pos hδ hM0
  let f : InfinitePlace k → NNReal := fun _ => ⟨δ / M, hε.le⟩
  have hf0 : ∀ w, f w ≠ 0 := fun w => ne_of_gt (show (0 : NNReal) < ⟨δ / M, hε.le⟩ by exact_mod_cast hε)
  have hV : (0 : ENNReal) < (mixedEmbedding.convexBodyLTFactor k : ENNReal) * ∏ w, ((f w : NNReal) : ENNReal) ^ w.mult :=
    ENNReal.mul_pos (ENNReal.coe_ne_zero.2 (mixedEmbedding.convexBodyLTFactor_ne_zero k))
      (Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (ENNReal.coe_ne_zero.2 (hf0 w)))
  have hMB : ∀ v : AdelicSymplecticBasics.Pl k, mixedEmbedding.minkowskiBound k (QuaternionJacquetLanglands.QuaternionWeakApproximation.InversePrimePowerIdeal v 1) =
      ENNReal.ofReal ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) * mixedEmbedding.minkowskiBound k 1 := fun v => by
    have e := QuaternionJacquetLanglands.QuaternionWeakApproximation.absNorm_inversePrimePowerIdeal v 1
    rw [pow_one] at e
    simp only [mixedEmbedding.minkowskiBound, mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis, e]
    simp [mul_assoc]
  have t : Tendsto (fun x : ℝ => ENNReal.ofReal x⁻¹ * mixedEmbedding.minkowskiBound k 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => ENNReal.ofReal x⁻¹) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_inv_atTop_zero
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr (mixedEmbedding.minkowskiBound_lt_top k 1).ne)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (t.eventually (gt_mem_nhds hV))
  have hfin := Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 k) ⌈N0⌉₊
  obtain ⟨v, hvB, hvN⟩ := (Set.Infinite.sdiff hinf hfin).nonempty
  have hvN' : N0 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    have : ⌈N0⌉₊ < Ideal.absNorm v.asIdeal := by simpa using hvN
    exact (Nat.le_ceil N0).trans (by exact_mod_cast this.le)
  obtain ⟨a, ha, a0, hwa⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt k (QuaternionJacquetLanglands.QuaternionWeakApproximation.InversePrimePowerIdeal v 1) (f := f)
    (by rw [mixedEmbedding.convexBodyLT_volume, hMB]; convert hN0 _ hvN' using 2; push_cast; rfl)
  refine ⟨(c : k) * a, mul_ne_zero c0' a0, fun w => ?_, fun s => ?_⟩
  · rw [map_mul]
    calc w (c : k) * w a ≤ M * w a := mul_le_mul_of_nonneg_right (hwc w) (w.1.nonneg _)
      _ < M * (δ / M) := mul_lt_mul_of_pos_left (hwa w) hM0
      _ = δ := mul_div_cancel₀ δ hM0.ne'
  · have hcv : ∀ u : AdelicSymplecticBasics.Pl k, ‖AdelicSymplecticBasics.toV u (c : k)‖ ≤ 1 := fun u => by
      rw [← cast_c]; exact SymplecticTransfer.norm_toCompletion_integer_le_one _
    rw [reduce hc' v _ fun u hu => ?_]
    · refine hvB _ ?_
      rw [AutomorphicRepresentationsGL.ev_alg, map_mul, map_mul, norm_mul, norm_mul]
      calc ‖AdelicSymplecticBasics.toV v (c : k)‖ * ‖AdelicSymplecticBasics.toV v a‖ * ‖AdelicSymplecticBasics.toV v (s : k)‖ ≤ 1 * SymplecticTransfer.qv v * 1 :=
            mul_le_mul (mul_le_mul (hcv v) (le_q ha) (norm_nonneg _) zero_le_one) (SymplecticTransfer.norm_toCompletion_integer_le_one s)
              (norm_nonneg _) (by linarith [SymplecticTransfer.residueCard_pos₃ v])
        _ = SymplecticTransfer.qv v := by ring
    · rw [AutomorphicRepresentationsGL.ev_alg, map_mul, map_mul, norm_mul, norm_mul, mul_assoc]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (mul_le_one₀ (int_away ha u hu) (norm_nonneg _) (SymplecticTransfer.norm_toCompletion_integer_le_one s))

theorem unr_all (hc : Continuous ψ) (hk : ∀ a : k, ψ (algebraMap k (AdeleRing (𝓞 k) k) a) = 1) (hne : ψ ≠ 1) :
    ∃ S₀ : Finset (AdelicSymplecticBasics.Pl k), ∀ Sg : Finset (AdelicSymplecticBasics.Pl k), S₀ ⊆ Sg → ∀ v ∉ Sg, ∀ m : ℤ,
      (∀ y : v.adicCompletion k, ‖y‖ ≤ SymplecticTransfer.qv v ^ m → ψ (mk 0 (sg v y)) = 1) ↔ m ≤ 0 := by
  obtain ⟨c, c0, hc'⟩ := exists_c hc
  have c0'' : (c : 𝓞 k) ≠ 0 := by exact_mod_cast c0
  have hS : {v : AdelicSymplecticBasics.Pl k | v.asIdeal ∣ Ideal.span {(c : 𝓞 k)}}.Finite :=
    Ideal.finite_factors (by simpa using c0'')
  refine ⟨(fin_B hc hk hne).toFinset ∪ hS.toFinset, fun Sg hSg v hv m => ⟨fun h => ?_, fun hm y hy => ?_⟩⟩
  · by_contra hm
    have hm1 : (1 : ℤ) ≤ m := by omega
    refine hv (hSg (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 fun y hy => h y ?_)))
    calc ‖y‖ ≤ SymplecticTransfer.qv v := hy
      _ = SymplecticTransfer.qv v ^ (1 : ℤ) := (zpow_one _).symm
      _ ≤ SymplecticTransfer.qv v ^ m := zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ v).le hm1
  · have hvS : v ∉ hS.toFinset := fun h => hv (hSg (Finset.mem_union_right _ h))
    have hcm : (c : 𝓞 k) ∉ v.asIdeal := fun h =>
      hvS ((Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 h))
    have hcv : ‖AdelicSymplecticBasics.toV v (c : k)‖ = 1 := by
      rw [← cast_c]
      exact le_antisymm (SymplecticTransfer.norm_toCompletion_integer_le_one _) (not_lt.1 fun h => hcm ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ _).1 h))
    refine hc' _ fun u => ?_
    by_cases h : u = v
    · subst h
      rw [eval_single_self₃, hcv]
      exact hy.trans (zpow_le_one_of_nonpos₀ (SymplecticTransfer.one_lt_residueCard₇ u).le hm)
    · rw [eval_single_of_ne₃ h, norm_zero]; exact norm_nonneg _

end ArtinGaloisProofs.AdditiveCharacterLocal
