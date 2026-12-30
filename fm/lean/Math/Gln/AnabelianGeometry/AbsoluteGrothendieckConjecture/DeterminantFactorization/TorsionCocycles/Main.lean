import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.TorsionCocycles.WeightOfSum
namespace AbsoluteGrothendieck.DeterminantFactorization.TorsionCocycles
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem to_level (hp : p ≠ 2) (hGR : GroupElementLinearTermRules p) (hE : GroupRingEvaluationRules p) (hS : SenWeightRules p) (hL : IntegralLogarithmRules p) (hT : TraceFunctionalCongruence p)
    (hWa : HomWeightExistsUnique p) (hLT : LubinTateCharacterWeights p) {H : Subgroup (padicInertiaSubgroup p)} {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p 1}
    {γ : (Fin 1 → ℂ_[p]) → ℂ_[p]} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hν : IsAugmentationAddCocycle p H (tw p 1) ν) (hW : HasCocycleWeights p ν γ)
    (hZ : IsIntegralOnTorsionPoints p γ) {n : ℕ} (hn : 0 < n) :
    ∀ σ ∈ H, (p : ℤ_[p]) ^ n ∣ inertiaCyclotomicCharVal p σ - 1 → (p : ℤ_[p]) ^ n ∣ lin p (ν σ) 0 := by
  classical
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
  let G := H ⊓ cyclotomicKerModPow p n
  have hG : IsOpen (G : Set (padicInertiaSubgroup p)) := hH.inter (cyclotomicKerModPow_open n)
  have mem : ∀ σ, σ ∈ G ↔ σ ∈ H ∧ (p : ℤ_[p]) ^ n ∣ inertiaCyclotomicCharVal p σ - 1 := fun σ => by
    rw [Subgroup.mem_inf, cyclotomicKerModPow_iff, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  choose! g hg1 hg2 using fun ζ (h : IsPrimitiveRoot ζ (p ^ n)) => hLT n ζ hn h
  choose! k hk using fun ζ (h : IsPrimitiveRoot ζ (p ^ n)) => hZ ![ζ] ⟨n, to_lvl h.pow_eq_one⟩
  have fx : ∀ σ ∈ G, ∀ {ζ : ℂ_[p]}, IsPrimitiveRoot ζ (p ^ n) → σ • ζ = ζ := fun σ hσ _ h =>
    (to_fix hE h.pow_eq_one ((mem σ).1 hσ).2).1
  have ell := fun ζ (h : IsPrimitiveRoot ζ (p ^ n)) η (h' : IsPrimitiveRoot η (p ^ n)) =>
    to_ell hp hS hG (a := fun σ => ev p ![η] (g ζ σ)) ((hg2 ζ h η h').1.mono fun σ hσ => fx σ hσ h)
      (fun σ hσ τ hτ => (hg2 ζ h η h').2.1 σ τ (fx σ hσ h) (fx τ hτ h))
      (fun σ hσ => to_disc hE h'.pow_eq_one (hg1 ζ h σ (fx σ hσ h))) (w := if η = ζ then 1 else 0) (by
        split_ifs with e
        · exact (hg2 ζ h η h').2.2.1 e
        · exact (hg2 ζ h η h').2.2.2 e)
  let Λ : padicInertiaSubgroup p → ℂ_[p] := fun σ => ∑ η ∈ primitiveRoots (p ^ n) ℂ_[p], η * (η - 1)⁻¹ *
    (((p - 1 : ℕ) : ℂ_[p]) * ∑ i ∈ Finset.range n, ((p : ℂ_[p]) ^ i)⁻¹ * ev p ![η ^ p ^ i] (ν σ) -
      ∑ ζ ∈ primitiveRoots (p ^ n) ℂ_[p], (k ζ : ℂ_[p]) * padicLogSeries p (ev p ![η] (g ζ σ) ^ (p - 1)))
  have pr : ∀ {η : ℂ_[p]}, η ∈ primitiveRoots (p ^ n) ℂ_[p] → IsPrimitiveRoot η (p ^ n) :=
    fun h => (mem_primitiveRoots hN).1 h
  have ex : ∀ σ ∈ G, ∃ z : ℤ_[p], (p : ℤ_[p]) ^ n ∣ z + ((p - 1 : ℕ) : ℤ_[p]) * lin p (ν σ) 0 ∧ padicIntToComplexPadic p z = Λ σ :=
    fun σ hσ => by
      obtain ⟨ν', ho, hν'⟩ := to_nu hp hE hL hn (fun ζ => g ζ σ) k fun ζ h => hg1 ζ (pr h) σ (fx σ hσ (pr h))
      obtain ⟨o1, o2⟩ := ((hGR 1).2.2.2.2.2 _).1 ho
      obtain ⟨z, z1, z2⟩ := hT n ((p - 1) • ν σ - ν') hn (by
        rw [map_sub, map_nsmul, o1, hν.2.1 σ ((mem σ).1 hσ).1, smul_zero, sub_zero])
      rw [TelescopingFactorization.lin_map_sub, o2, sub_zero, ← Nat.cast_smul_eq_nsmul ℤ_[p], TelescopingFactorization.lin_map_smul] at z1
      refine ⟨z, z1, z2.trans (Finset.sum_congr rfl fun η hη => ?_)⟩
      rw [← hν' η (pr hη), Finset.mul_sum _ _ ((p - 1 : ℕ) : ℂ_[p]), ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨E, h2, -, -⟩ := ((hE 1).2.2 _ _ (to_lvl (pow_prime_pow_pow_eq_one (pr hη).pow_eq_one i))).1
      rw [← h2, ← h2, ← h2, map_sub, map_nsmul, nsmul_eq_mul]
      ring
  choose! z hz1 hz2 using ex
  have F := fun η (h : η ∈ primitiveRoots (p ^ n) ℂ_[p]) => to_F hp hE hS hν hW (pr h).pow_eq_one
  have io : ∀ σ ∈ G, algebraMap ℚ_[p] ℂ_[p] (z σ : ℚ_[p]) = Λ σ := hz2
  have zero := (hWa hp G (fun σ => (z σ : ℚ_[p])) hG (by
    rw [(algebraMap_isometry ℚ_[p] ℂ_[p]).isEmbedding.isInducing.continuousOn_iff]
    refine ContinuousOn.congr ?_ io
    exact continuousOn_finsetSum _ fun η hη => continuousOn_const.mul
      ((continuousOn_const.mul ((F η hη).1.mono inf_le_left)).sub
        (continuousOn_finsetSum _ fun ζ hζ => continuousOn_const.mul (ell ζ (pr hζ) η (pr hη)).1)))
    (fun σ hσ τ hτ => (algebraMap ℚ_[p] ℂ_[p]).injective (by
      rw [map_add, io σ hσ, io τ hτ, io _ (G.mul_mem hσ hτ), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun η hη => ?_
      rw [(F η hη).2.1 σ hσ.1 ((mem σ).1 hσ).2 τ hτ.1, Finset.sum_congr rfl fun ζ hζ =>
        congrArg ((k ζ : ℂ_[p]) * ·) ((ell ζ (pr hζ) η (pr hη)).2.1 σ hσ τ hτ)]
      simp only [mul_add, Finset.sum_add_distrib]
      ring))).2.2 (by
    refine (hS hp).2.2.1 Λ _ _ G hG (fun σ hσ => (io σ hσ).symm) ?_
    have := (hS hp).2.2.2.2.1 _ (primitiveRoots (p ^ n) ℂ_[p]) _ _ fun η hη =>
      (hS hp).2.2.2.2.2.1 _ _ (η * (η - 1)⁻¹) G hG (fun σ hσ => by
        have e : galoisExtendCompletion (σ : padicAbsGaloisGroup p) η = η := fx σ hσ (pr hη)
        show galoisExtendCompletion (σ : padicAbsGaloisGroup p) _ = _
        rw [map_mul, map_inv₀, map_sub, map_one, e])
      ((hS hp).2.2.2.1 _ _ _ _ ((hS hp).2.2.2.2.2.1 _ _ ((p - 1 : ℕ) : ℂ_[p]) ⊤ isOpen_univ
        (fun σ _ => map_natCast (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) _) (F η hη).2.2)
        ((hS hp).2.2.2.2.1 _ (primitiveRoots (p ^ n) ℂ_[p]) _ _ fun ζ hζ =>
          (hS hp).2.2.2.2.2.1 _ _ (k ζ : ℂ_[p]) ⊤ isOpen_univ
            (fun σ _ => map_intCast (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) _) (ell ζ (pr hζ) η (pr hη)).2.2)).2
    convert this using 1
    refine (Finset.sum_eq_zero fun η hη => ?_).symm
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hη, if_true, hk η (pr hη)]
    ring)
  intro σ hσ hd
  have h1 := hz1 σ ((mem σ).2 ⟨hσ, hd⟩)
  rw [show z σ = 0 from Subtype.ext (zero σ ((mem σ).2 ⟨hσ, hd⟩)), zero_add] at h1
  refine (IsUnit.dvd_mul_left ?_).1 h1
  have h2 := (Fact.out : p.Prime).two_le
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.coprime_self_sub_right (by omega)).2 (Nat.coprime_one_right p)

theorem to_tors_of (hGR : GroupElementLinearTermRules p) (hPU : GroupRingSubstitutionRules p) (hE : GroupRingEvaluationRules p) (hS : SenWeightRules p) (hL : IntegralLogarithmRules p) (hT : TraceFunctionalCongruence p)
    (hWa : HomWeightExistsUnique p) : LinearTermTorsion p := by
  intro hp hLT H ν γ hH hν hW hZ
  have k0 : ∀ σ ∈ H, inertiaCyclotomicCharVal p σ = 1 → lin p (ν σ) 0 = 0 := fun σ hσ h1 => by
    by_contra h
    have := to_level hp hGR hE hS hL hT hWa hLT hH hν hW hZ (n := (lin p (ν σ) 0).valuation + 1) (by omega) σ hσ
      (by rw [h1, sub_self]; exact dvd_zero _)
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ h] at this
    omega
  have coc : ∀ σ ∈ H, ∀ τ ∈ H, lin p (ν (σ * τ)) 0 = lin p (ν σ) 0 + inertiaCyclotomicCharVal p σ * lin p (ν τ) 0 :=
    fun σ hσ τ hτ => by
      rw [hν.2.2 σ hσ τ hτ, TelescopingFactorization.lin_map_add, TelescopingFactorization.lin_push_of_rules hPU (tw p 1 σ)]
      simp [tw, mul_comm]
  by_cases h : ∀ σ ∈ H, inertiaCyclotomicCharVal p σ = 1
  · exact ⟨0, 0, fun σ hσ => by rw [k0 σ hσ (h σ hσ), mul_zero, mul_zero]⟩
  push Not at h
  obtain ⟨τ, hτ, h1⟩ := h
  have h2 : inertiaCyclotomicCharVal p τ - 1 ≠ 0 := sub_ne_zero.2 h1
  refine ⟨(inertiaCyclotomicCharVal p τ - 1).valuation, ((PadicInt.unitCoeff h2)⁻¹ : ℤ_[p]ˣ) * lin p (ν τ) 0, fun σ hσ => ?_⟩
  have hm := H.mul_mem (H.inv_mem (H.mul_mem hτ hσ)) (H.mul_mem hσ hτ)
  have e1 := coc _ (H.mul_mem hτ hσ) _ hm
  rw [mul_inv_cancel_left, k0 _ hm (by
    rw [inertiaCyclotomicCharVal, map_mul, map_inv, map_mul, map_mul, mul_comm (inertiaCyclotomicChar p σ), inv_mul_cancel, Units.val_one]), coc σ hσ τ hτ, coc τ hτ σ hσ] at e1
  have e2 := PadicInt.unitCoeff_spec h2
  have e3 := (PadicInt.unitCoeff h2).inv_mul
  linear_combination (((PadicInt.unitCoeff h2)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (-e1 - lin p (ν σ) 0 * e2) -
    (p : ℤ_[p]) ^ (inertiaCyclotomicCharVal p τ - 1).valuation * lin p (ν σ) 0 * e3
end
end AbsoluteGrothendieck.DeterminantFactorization.TorsionCocycles
