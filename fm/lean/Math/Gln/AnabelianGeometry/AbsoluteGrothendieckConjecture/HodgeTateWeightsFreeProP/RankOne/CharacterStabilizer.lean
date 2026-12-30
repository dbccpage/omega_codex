import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.CoboundaryForm

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Topology Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime]

example (σ : padicInertiaSubgroup p) (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b := smul_mul' σ a b

def cyclotomicKerModPow (p : ℕ) [Fact p.Prime] (n : ℕ) : Subgroup (padicInertiaSubgroup p) :=
  ((PadicInt.toZModPow (p := p) n).toMonoidHom.comp
    ((Units.coeHom ℤ_[p]).comp (inertiaCyclotomicChar p))).ker

theorem cyclotomicKerModPow_iff (n : ℕ) (σ : padicInertiaSubgroup p) :
    σ ∈ cyclotomicKerModPow p n ↔ ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [show σ ∈ cyclotomicKerModPow p n ↔
      PadicInt.toZModPow n ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = 1 from Iff.rfl,
    PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    map_one, sub_eq_zero]

theorem cyclotomicKerModPow_open (n : ℕ) : IsOpen (cyclotomicKerModPow p n : Set (padicInertiaSubgroup p)) := by
  have : (cyclotomicKerModPow p n : Set (padicInertiaSubgroup p)) =
      (fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1) ⁻¹'
        {u | ‖u‖ < (p : ℝ) ^ (-(n : ℤ) + 1)} := by
    ext σ
    simp only [SetLike.mem_coe, cyclotomicKerModPow_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    exact PadicInt.norm_le_pow_iff_norm_lt_pow_add_one _ _
  rw [this]
  exact (isOpen_lt continuous_norm continuous_const).preimage
    ((inertiaCyclotomicChar_cont (p := p)).sub continuous_const)

theorem cyclotomicKerModPow_fix {n : ℕ} (hn : 1 ≤ n) {σ : padicInertiaSubgroup p} (hσ : σ ∈ cyclotomicKerModPow p n) {ζ : ℂ_[p]}
    (hζ : ζ ^ (p ^ n) = 1) : σ • ζ = ζ := by
  have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  have h1 : PadicInt.toZModPow n ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    have := MonoidHom.mem_ker.1 hσ
    exact this
  rw [inertiaCyclotomicChar_cyc n ζ hζ σ, h1, ZMod.val_one, pow_one]

theorem galois_smul_add_padicComplex (τ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : τ • (a + b) = τ • a + τ • b := by
  rw [padicAbsGalois_smul_def, padicAbsGalois_smul_def, padicAbsGalois_smul_def, map_add]

theorem padicAbsGalois_smul_mul (τ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : τ • (a * b) = τ • a * τ • b := by
  rw [padicAbsGalois_smul_def, padicAbsGalois_smul_def, padicAbsGalois_smul_def, map_mul]

theorem padicAbsGalois_smul_sub (τ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : τ • (a - b) = τ • a - τ • b := by
  rw [padicAbsGalois_smul_def, padicAbsGalois_smul_def, padicAbsGalois_smul_def, map_sub]

theorem galois_smul_one_padicComplex (τ : padicAbsGaloisGroup p) : τ • (1 : ℂ_[p]) = 1 := by
  rw [padicAbsGalois_smul_def, map_one]

theorem padicAbsGalois_smul_zero (τ : padicAbsGaloisGroup p) : τ • (0 : ℂ_[p]) = 0 := by
  rw [padicAbsGalois_smul_def, map_zero]

theorem padicInertia_smul_eq_coe_smul (σ : padicInertiaSubgroup p) (a : ℂ_[p]) : σ • a = (σ : padicAbsGaloisGroup p) • a := rfl

variable {F : Type} [Group F] [TopologicalSpace F]

theorem cyclotomicKerModPow_fix_psi {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} {n : ℕ} (hn : 1 ≤ n)
    (hψn : ∀ v, ψ v ^ (p ^ n) = 1) {σ : padicInertiaSubgroup p} (hσ : σ ∈ cyclotomicKerModPow p n) (v : (⊤ : Subgroup F)) :
    σ • (ψ v : ℂ_[p]) = ψ v := by
  refine cyclotomicKerModPow_fix hn hσ ?_
  rw [← Units.val_pow_eq_pow_val, hψn v, Units.val_one]

theorem exists_pow_prime_pow_eq_one_of_isPPowerOrderChar {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p ⊤ ψ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ v, ψ v ^ (p ^ n) = 1 := by
  obtain ⟨n, hn⟩ := hψ.2
  refine ⟨n + 1, by omega, fun v => ?_⟩
  rw [pow_succ, pow_mul, hn v, one_pow]

theorem galois_smul_mem_crossedHomSubmodule (τ : padicAbsGaloisGroup p) {ψ ψ' : (⊤ : Subgroup F) →* ℂ_[p]ˣ}
    (hτ : ∀ v, τ • (ψ v : ℂ_[p]) = ψ' v) {φ : (⊤ : Subgroup F) → ℂ_[p]}
    (hφ : φ ∈ crossedHomSubmodule p ⊤ ψ) : (fun v => τ • φ v) ∈ crossedHomSubmodule p ⊤ ψ' := by
  refine ⟨(galoisExtendCompletion_continuous τ).comp hφ.1, fun v w => ?_⟩
  simp only
  rw [hφ.2 v w, galois_smul_add_padicComplex, padicAbsGalois_smul_mul, hτ v]

theorem smulH_mem (σ : padicInertiaSubgroup p) {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ}
    (hσ : ∀ v, σ • (ψ v : ℂ_[p]) = ψ v) {φ : (⊤ : Subgroup F) → ℂ_[p]}
    (hφ : φ ∈ crossedHomSubmodule p ⊤ ψ) : (fun v => σ • φ v) ∈ crossedHomSubmodule p ⊤ ψ :=
  galois_smul_mem_crossedHomSubmodule (σ : padicAbsGaloisGroup p) hσ hφ

theorem fix_psi_of_fix {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} {φ : (⊤ : Subgroup F) → ℂ_[p]}
    (hφ : φ ∈ crossedHomSubmodule p ⊤ ψ) (hne : φ ≠ 0) (σ : padicInertiaSubgroup p) (hσ : ∀ v, σ • φ v = φ v)
    (v : (⊤ : Subgroup F)) : σ • (ψ v : ℂ_[p]) = ψ v := by
  obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  have h1 := hφ.2 v w
  have h2 : σ • φ (v * w) = σ • φ v + σ • (ψ v : ℂ_[p]) * σ • φ w := by
    rw [h1, padicInertia_smul_eq_coe_smul, galois_smul_add_padicComplex, padicAbsGalois_smul_mul]
    rfl
  rw [hσ, hσ, hσ, h1, add_right_inj] at h2
  exact mul_right_cancel₀ hw h2.symm

section Stab

variable {H0 : Subgroup (padicInertiaSubgroup p)}

def characterStabilizer₂ (ρ : H0 →* MulAut F) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) : Subgroup H0 where
  carrier := {σ | ∀ v : F, ψ (toTopSubgroup (ρ σ v)) = ψ (toTopSubgroup v)}
  mul_mem' := by
    intro a b ha hb v
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, MulAut.mul_apply, ha, hb]
  one_mem' := by
    intro v
    simp
  inv_mem' := by
    intro a ha v
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have h := ha ((ρ a⁻¹) v)
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at h
    exact h.symm

theorem characterStabilizer₂_open [CompactSpace F] (ρ : H0 →* MulAut F) (hρ : isJointlyContinuousAction p H0 F ρ)
    (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (hψ : IsLocallyConstant ψ) :
    IsOpen (characterStabilizer₂ ρ ψ : Set H0) := by
  have hc : Continuous fun q : H0 × F => (toTopSubgroup (ρ q.1 q.2) : (⊤ : Subgroup F)) :=
    Continuous.subtype_mk hρ _
  have hl1 : IsLocallyConstant fun q : H0 × F => ψ (toTopSubgroup (ρ q.1 q.2)) :=
    hψ.comp_continuous hc
  have hl2 : IsLocallyConstant fun q : H0 × F => ψ (toTopSubgroup q.2) :=
    hψ.comp_continuous (Continuous.subtype_mk continuous_snd _)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hK : IsCompact (Set.univ : Set F) := isCompact_univ
  have := hK.eventually_forall_of_forall_eventually (x₀ := (1 : H0))
    (P := fun σ v => ψ (toTopSubgroup (ρ σ v)) = ψ (toTopSubgroup v)) (fun v _ => by
      filter_upwards [hl1.eventually_eq (1, v), hl2.eventually_eq (1, v)] with q h1 h2
      rw [h1, h2]
      simp)
  filter_upwards [this] with σ hσ
  exact fun v => hσ v (Set.mem_univ v)

end Stab

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
