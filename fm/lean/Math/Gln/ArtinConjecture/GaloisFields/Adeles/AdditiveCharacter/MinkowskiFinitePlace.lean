import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.SmallSequence
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology NumberField.mixedEmbedding
open scoped nonZeroDivisors
noncomputable section
namespace ArtinGaloisProofs.nondeg
variable {K : Type} [Field K] [NumberField K]

theorem rho_fin (v : AdelicSymplecticBasics.Pl K) : ∃ ρ : K, ρ ≠ 0 ∧ (∀ w : InfinitePlace K, w ρ < 1) ∧
    ∀ u : AdelicSymplecticBasics.Pl K, u ≠ v → ‖AdelicSymplecticBasics.toV u ρ‖ ≤ 1 := by
  classical
  set N := Ideal.absNorm v.asIdeal with hNdef
  have hN : (1 : ℝ) < N := by
    have h1 : N ≠ 0 := by rw [hNdef, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have h2 : N ≠ 1 := by rw [hNdef, Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
    exact_mod_cast Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨h1, h2⟩
  let J : ℕ → FractionalIdeal (𝓞 K)⁰ K := fun M => ((v.asIdeal ^ M : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
  have hJ : ∀ M, J M ≠ 0 := fun M => FractionalIdeal.coeIdeal_ne_zero.2 (pow_ne_zero _ v.ne_bot)
  let I : ℕ → (FractionalIdeal (𝓞 K)⁰ K)ˣ := fun M => Units.mk0 (J M)⁻¹ (inv_ne_zero (hJ M))
  set C := minkowskiBound K 1 with hCdef
  have hmb : ∀ I' : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      minkowskiBound K I' = ENNReal.ofReal (FractionalIdeal.absNorm (I' : FractionalIdeal (𝓞 K)⁰ K)) * C := by
    intro I'
    rw [hCdef]
    unfold minkowskiBound
    rw [volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      Units.val_one, FractionalIdeal.absNorm_one]
    simp [mul_assoc]
  have hC : C ≠ ⊤ := (minkowskiBound_lt_top K 1).ne
  have hI : ∀ M, ((FractionalIdeal.absNorm ((I M : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) =
      ((N : ℝ) ^ M)⁻¹ := by
    intro M
    show ((FractionalIdeal.absNorm (J M)⁻¹ : ℚ) : ℝ) = _
    rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm, map_pow]
    push_cast
    rfl
  have t1 : Tendsto (fun M : ℕ => ((N : ℝ) ^ M)⁻¹) atTop (𝓝 0) := by
    simp_rw [← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hN)
  have t2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal t1) (Or.inr hC)
  rw [ENNReal.ofReal_zero, zero_mul] at t2
  obtain ⟨M, hM⟩ := (t2.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨ρ, hρI, h0, hw⟩ := exists_ne_zero_mem_ideal_lt K (I M) (f := 1) (by
    rw [convexBodyLT_volume]
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, ENNReal.coe_one, mul_one]
    calc minkowskiBound K (I M) = ENNReal.ofReal (((N : ℝ) ^ M)⁻¹) * C := by rw [hmb, hI]
      _ < 1 := hM
      _ ≤ ((convexBodyLTFactor K : NNReal) : ENNReal) := by exact_mod_cast one_le_convexBodyLTFactor K)
  have hρJ : ρ ∈ (J M)⁻¹ := hρI
  refine ⟨ρ, h0, fun w => by simpa using hw w, fun u hu => ?_⟩
  have hle : ¬ (v.asIdeal ^ M ≤ u.asIdeal) := fun hle => hu (by
    have h1 := u.isPrime.le_of_pow_le hle
    exact (HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isPrime.ne_top h1)).symm)
  obtain ⟨t, htv, htu⟩ := SetLike.not_le_iff_exists.1 hle
  have hm := (FractionalIdeal.mem_inv_iff (hJ M)).1 hρJ (algebraMap (𝓞 K) K t)
    ((FractionalIdeal.mem_coeIdeal _).2 ⟨t, htv, rfl⟩)
  obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff _).1 hm
  have e1 : ‖AdelicSymplecticBasics.toV u (t : K)‖ = 1 :=
    le_antisymm (SymplecticTransfer.norm_toCompletion_integer_le_one t) (not_lt.1 fun h => htu ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ t).1 h))
  have e2 : ‖AdelicSymplecticBasics.toV u ρ‖ * ‖AdelicSymplecticBasics.toV u (t : K)‖ ≤ 1 := by
    rw [← norm_mul, ← map_mul]
    have := SymplecticTransfer.norm_toCompletion_integer_le_one (v := u) o
    rwa [show ((o : 𝓞 K) : K) = ρ * t from ho] at this
  rwa [e1, mul_one] at e2

end ArtinGaloisProofs.nondeg
