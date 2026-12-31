import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B
open NumberField

theorem countable_heightOneSpectrum_ringOfIntegers (K : Type) [Field K] [NumberField K] : Countable (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := by
  have : Countable (𝓞 K) := by
    let b := NumberField.RingOfIntegers.basis K
    exact Function.Injective.countable b.equivFun.injective
  have hI : Countable (Ideal (𝓞 K)) := by
    refine Function.Surjective.countable (f := fun s : Finset (𝓞 K) => Ideal.span (s : Set (𝓞 K))) fun I => ?_
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I)
    exact ⟨s, hs⟩
  exact Function.Injective.countable (f := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => v.asIdeal)
    fun v w h => IsDedekindDomain.HeightOneSpectrum.ext h

theorem finite_above (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p ≠ 0) :
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | ((p : ℤ) : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have hne : Ideal.span {((p : ℤ) : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp
  refine (Ideal.finite_factors hne).subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq] at hv ⊢
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hv

theorem exists_over (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (p : ℕ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hv : ((p : ℤ) : 𝓞 K) ∉ v.asIdeal) :
    ∃ P : Ideal (𝓞 (AlgebraicClosure ℚ)), P.IsMaximal ∧ ((p : ℤ) : 𝓞 (AlgebraicClosure ℚ)) ∉ P ∧
      v.asIdeal = P.under (𝓞 K) := by
  have hmax : v.asIdeal.IsMaximal := v.isMaximal
  have hker : RingHom.ker (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure ℚ))) ≤ v.asIdeal := by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 (AlgebraicClosure ℚ)))]
    exact bot_le
  obtain ⟨P, hP, hc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral v.asIdeal hker
  refine ⟨P, hP, fun h => hv ?_, hc.symm⟩
  rw [← hc, Ideal.mem_comap, map_intCast]
  exact h

theorem exists_j (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[p] O]
    [Module.Finite ℤ_[p] O] : ∃ j : O →+* PadicAlgCl p,
      (∀ x : ℤ_[p], j (algebraMap ℤ_[p] O x) = algebraMap ℚ_[p] (PadicAlgCl p) (x : ℚ_[p])) ∧ Function.Injective j := by
  let _ : Algebra ℤ_[p] (PadicAlgCl p) := ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom).toAlgebra
  have hM : Function.Injective (algebraMap ℤ_[p] (PadicAlgCl p)) :=
    (algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp ((Subtype.coind_injective_iff Subtype.property).mp fun ⦃a₁ a₂⦄ a => a)
  have hO : Function.Injective (algebraMap ℤ_[p] O) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [RingHom.mem_ker] at hx
    have hu := PadicInt.unitCoeff_spec hx0
    rw [hu, map_mul, map_pow] at hx
    rcases mul_eq_zero.1 hx with h | h
    · exact (Units.map (algebraMap ℤ_[p] O).toMonoidHom (PadicInt.unitCoeff hx0)).ne_zero h
    · have h2 := pow_eq_zero_iff'.1 h
      rw [map_natCast] at h2
      exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h2.1
  have : Module.IsTorsionFree ℤ_[p] O := Module.isTorsionFree_iff_algebraMap_injective.mpr hO
  have : Module.IsTorsionFree ℤ_[p] (PadicAlgCl p) := Module.isTorsionFree_iff_algebraMap_injective.mpr hM
  let f : O →ₐ[ℤ_[p]] PadicAlgCl p := IsAlgClosed.lift
  refine ⟨f.toRingHom, fun x => f.commutes x, ?_⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  apply Ideal.eq_bot_of_comap_eq_bot (R := ℤ_[p])
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_comap, RingHom.mem_ker] at hx
  have : algebraMap ℤ_[p] (PadicAlgCl p) x = 0 := by rw [← f.commutes x]; exact hx
  rw [Ideal.mem_bot]
  exact hM (this.trans (map_zero _).symm)

theorem sqrt_zpow (q : ℝ) (hq : 0 ≤ q) (N : ℕ) : ((√q : ℝ) : ℂ) ^ (N : ℤ) = (q : ℂ) ^ ((N : ℂ) / 2) := by
  rw [zpow_natCast, ← Complex.ofReal_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq,
    Complex.ofReal_cpow hq]
  push_cast
  ring_nf

end ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B
