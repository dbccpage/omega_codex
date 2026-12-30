import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.CharacterPartWeights.Averaging
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.CharacterPartWeights.Moments
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.CharacterPartWeights.CuspCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SenOperatorExistence.Main

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.U1
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenWeightsSurfaceGroups Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]

structure AdmissibleCuspCharacter (ρ : H0 →* MulAut F) {n : ℕ} (x : Fin n → F) (m : ℕ) (ζ : ℂ_[p]) where
  ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ
  τ : Fin n → ZMod (p ^ m)
  M : Subgroup F
  Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)
  hMo : IsOpen (M : Set F)
  hMn : M.Normal
  hψ : ∀ v : (⊤ : Subgroup F), (v : F) ∈ M → ψ v = 1
  hτ : ∀ c, (ψ ⟨x c, Subgroup.mem_top _⟩ : ℂ_[p]) = ζ ^ (τ c).val
  hTh : ThSpec p ρ M Th

theorem finite_int_eigenspace_inf_ne_zero (M : Subgroup F) [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M)]
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (W : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) :
    {k : ℤ | Module.finrank ℂ_[p]
      (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ W : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) ≠ 0}.Finite := by
  refine ((Module.End.finite_hasEigenvalue Th).preimage
    (f := fun k : ℤ => (k : ℂ_[p])) Int.cast_injective.injOn).subset ?_
  intro k hk h
  apply hk
  have h' : Module.End.eigenspace Th (k : ℂ_[p]) = ⊥ := h
  exact Submodule.finrank_eq_zero.2 (by rw [h', bot_inf_eq])

theorem finite_weight_multiplicity_ne_zero (M : Subgroup F) [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M)]
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) : {k : ℤ | mult p M Th k ≠ 0}.Finite := by
  refine ((Module.End.finite_hasEigenvalue Th).preimage
    (f := fun k : ℤ => (k : ℂ_[p])) Int.cast_injective.injOn).subset ?_
  intro k hk h
  apply hk
  have h' : Module.End.eigenspace Th (k : ℂ_[p]) = ⊥ := h
  exact Submodule.finrank_eq_zero.2 h'

variable [IsTopologicalGroup F]

theorem exists_distribution_moment_difference {ρ : H0 →* MulAut F} {n : ℕ} {x : Fin n → F} (hU : OneDistributionPerCusp p H0 F ρ x) (m : ℕ)
    (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ m) = 1) (e : Fin n → Multiplicative ℤ_[p] →* F)
    (he : ∀ c, Continuous (e c)) (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c) (j : ℕ)
    (hj : 1 ≤ j) : ∃ κ : Fin n → Dist p ℤ_[p], ∀ i : AdmissibleCuspCharacter p ρ x m ζ,
      pj p i.M ⊤ i.ψ i.Th j = pj p i.M ⊤ 1 i.Th j + ∑ c, κ c (rootPowerSubOne p m ζ (i.τ c)) := by
  obtain ⟨κ, hκ⟩ := hU j hj e he he1
  have hT : IsOpen ((⊤ : Subgroup F) : Set F) := by rw [Subgroup.coe_top]; exact isOpen_univ
  refine ⟨κ, fun i => hκ ⊤ i.M hT i.hMo i.hMn le_top i.ψ i.hψ i.Th i.hTh
    (fun c => rootPowerSubOne p m ζ (i.τ c)) ?_⟩
  intro c a
  have : Subsingleton (F ⧸ (⊤ : Subgroup F)) := QuotientGroup.subsingleton_quotient_top
  let _ : Unique (F ⧸ (⊤ : Subgroup F)) := Unique.mk' _
  have ec : ∀ (q z : F) (hv : q⁻¹ * z * q ∈ (⊤ : Subgroup F)),
      i.ψ ⟨q⁻¹ * z * q, hv⟩ = i.ψ ⟨z, Subgroup.mem_top z⟩ := by
    intro q z hv
    have h : (⟨q⁻¹ * z * q, hv⟩ : (⊤ : Subgroup F)) =
        (⟨q, Subgroup.mem_top q⟩)⁻¹ * ⟨z, Subgroup.mem_top z⟩ * ⟨q, Subgroup.mem_top q⟩ := rfl
    rw [h, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
  have h1 : (i.ψ ⟨e c (Multiplicative.ofAdd 1), Subgroup.mem_top _⟩ : ℂ_[p]) =
      ζ ^ (i.τ c).val := by
    simp only [he1 c]
    exact i.hτ c
  rw [finsum_unique, dif_pos (Subgroup.mem_top _), rootPowerSubOne_apply, Units.val_inv_eq_inv_val, ec,
    character_padic_pow_eq_root_pow p i.ψ i.M i.hMo i.hψ (e c) (he c) m ζ hζ (i.τ c) h1 a]
end

theorem mem_int_range_of_natCast_eq_add (a b : ℕ) (z : ℂ_[p]) (h : (a : ℂ_[p]) = b + z) :
    z ∈ (Int.castRingHom ℂ_[p]).range :=
  ⟨(a : ℤ) - b, by simp [h]⟩

theorem nonzero_weights_at_least_three_cusps : NonzeroWeightsAtLeastThreeCusps p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hZ hn m ζ hζ k hk
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hζ1 : ζ ^ (p ^ m) = 1 := hζ.pow_eq_one
  have hU := (uniformWeightsOfCuspSupport_holds p H0 F ρ g n α β x hM hZ).1
  have hT : IsOpen ((⊤ : Subgroup F) : Set F) := by rw [Subgroup.coe_top]; exact isOpen_univ
  choose e he he1 _ using hM.2.2
  choose κ hκ using fun j : ℕ => exists_distribution_moment_difference p hU m ζ hζ1 e he he1 (j + 1) (Nat.le_add_left 1 j)
  obtain ⟨Th0, hTh0⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OpenSubgroupSenOperator.th_exists p H0 F ρ hM.1 ⊤ hT
  have hfd : ∀ N : Subgroup F, IsOpen (N : Set F) → FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) :=
    fun N hN => AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd ρ hM.1 N hN
  have hres : ∀ (i : AdmissibleCuspCharacter p ρ x m ζ) (s : ℤ), Module.finrank ℂ_[p]
      (Module.End.eigenspace i.Th (s : ℂ_[p]) ⊓ Iso p i.M ⊤ 1 : Submodule ℂ_[p] (ContinuousPadicComplexHoms p i.M)) =
        mult p ⊤ Th0 s := fun i s =>
    AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.weightsOnInvariantPart_holds p H0 F ρ hM.1.2.2.2.2.2 ⊤ i.M hT i.hMo i.hMn le_top (hfd _ i.hMo) Th0 i.Th
      hTh0 i.hTh s
  have hmom : ∀ (i : AdmissibleCuspCharacter p ρ x m ζ) (j : ℕ), 1 ≤ j → pj p i.M ⊤ i.ψ i.Th j =
      (∑ᶠ s : ℤ, (s : ℂ_[p]) ^ j * (mult p ⊤ Th0 s : ℂ_[p])) +
        ∑ c, κ (j - 1) c (rootPowerSubOne p m ζ (i.τ c)) := by
    intro i j hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [hκ j i, Nat.add_sub_cancel]
    congr 1
    simp only [pj, hres i]
  obtain ⟨f, hf⟩ := exists_poly_multiplicity_eq_of_moments (K := ℂ_[p]) (fun i : AdmissibleCuspCharacter p ρ x m ζ => i.τ)
    (fun i s => Module.finrank ℂ_[p]
      (Module.End.eigenspace i.Th (s : ℂ_[p]) ⊓ Iso p i.M ⊤ i.ψ : Submodule ℂ_[p] (ContinuousPadicComplexHoms p i.M)))
    (fun s => mult p ⊤ Th0 s) (fun i => haveI := hfd _ i.hMo; finite_int_eigenspace_inf_ne_zero p i.M i.Th _)
    (haveI := hfd _ hT; finite_weight_multiplicity_ne_zero p ⊤ Th0)
    (fun j t => ∑ c, κ (j - 1) c (rootPowerSubOne p m ζ (t c))) hmom k hk
  let φ : Fin n → ZMod (p ^ m) → ℂ_[p] := fun c t =>
    f.sum fun j a => a * κ (j - 1) c (rootPowerSubOne p m ζ t)
  have hφ0 : ∀ c, φ c 0 = 0 := by
    intro c
    simp [φ, rootPowerSubOne_zero, Polynomial.sum_def]
  have hφs : ∀ τ : Fin n → ZMod (p ^ m), (f.sum fun j a => a * ∑ c, κ (j - 1) c (rootPowerSubOne p m ζ (τ c))) =
      ∑ c, φ c (τ c) := by
    intro τ
    simp only [φ, Polynomial.sum_def, Finset.mul_sum]
    exact Finset.sum_comm
  have hint : ∀ τ : Fin n → ZMod (p ^ m), ∑ c, τ c = 0 →
      ∑ c, φ c (τ c) ∈ (Int.castRingHom ℂ_[p]).range := by
    intro τ hτ
    obtain ⟨ψ, M, hMo, hMn, hψ, hx⟩ := exists_character_cusp_values_of_sum_eq_zero₂ p hM.2.1 m ζ hζ1 τ hτ
    obtain ⟨Th, hTh⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OpenSubgroupSenOperator.th_exists p H0 F ρ hM.1 M hMo
    have h := hf ⟨ψ, τ, M, Th, hMo, hMn, hψ, hx, hTh⟩
    dsimp only at h
    rw [hφs] at h
    exact mem_int_range_of_natCast_eq_add p _ _ _ h
  choose ν hν using fun c t => RingHom.mem_range.1 (natCast_mul_mem_int_range_of_sum_mem hn φ hφ0 hint c t)
  refine ⟨ν, fun c => ?_, ?_⟩
  · have h := hν c 0
    rw [hφ0, mul_zero] at h
    simpa using h
  · intro ψ τ M hMo hMn hψ hx Th Th1 hTh hTh1
    have h := hf ⟨ψ, τ, M, Th, hMo, hMn, hψ, hx, hTh⟩
    dsimp only at h
    rw [hφs] at h
    have e1 : Th1 = Th0 := (AbsoluteGrothendieck.ProcyclicUniformWeights.U1.u1_th p hM.1 ⊤ hT).2.1 _ _ hTh1 hTh0
    have hs : ∀ c, ((ν c (τ c) : ℤ) : ℂ_[p]) = (p : ℂ_[p]) ^ m * φ c (τ c) := fun c => by
      have h' := hν c (τ c)
      simpa using h'
    rw [e1]
    apply Int.cast_injective (α := ℂ_[p])
    push_cast
    simp only [hs]
    rw [← Finset.mul_sum, h]
    ring

end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.U1
