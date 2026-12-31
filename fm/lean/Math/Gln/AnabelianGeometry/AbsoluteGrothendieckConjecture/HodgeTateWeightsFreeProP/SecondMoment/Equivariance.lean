import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem smul_root_pow_eq_smul_of_cyclotomicChar_congr {n k : ℕ} {ζ : ℂ_[p]} (hζ : ζ ^ (p ^ n) = 1) (σ τ : padicInertiaSubgroup p)
    (h : (p : ℤ_[p]) ^ n ∣ inertiaCyclotomicCharVal p τ - (k : ℤ_[p]) * inertiaCyclotomicCharVal p σ) :
    ((σ : padicAbsGaloisGroup p) • ζ) ^ k = (τ : padicAbsGaloisGroup p) • ζ := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have eσ : inertiaCyclotomicCharVal p σ = (padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]) := rfl
  have eτ : inertiaCyclotomicCharVal p τ = (padicCyclotomicChar (τ : padicAbsGaloisGroup p) : ℤ_[p]) := rfl
  rw [eσ, eτ] at h
  rw [padicCyclotomicChar_cyc n ζ hζ, padicCyclotomicChar_cyc n ζ hζ, ← pow_mul]
  have hmod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % p ^ n) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m (p ^ n), pow_add, pow_mul, hζ, one_pow, one_mul]
  have hz : PadicInt.toZModPow n ((padicCyclotomicChar (τ : padicAbsGaloisGroup p) : ℤ_[p]) -
      (k : ℤ_[p]) * (padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
    exact Ideal.mem_span_singleton.2 h
  rw [map_sub, map_mul, map_natCast, sub_eq_zero] at hz
  rw [hmod, hmod ((PadicInt.toZModPow n (padicCyclotomicChar (τ : padicAbsGaloisGroup p) : ℤ_[p])).val)]
  congr 1
  refine (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm, hz]

theorem secondMomentEquivariance_of_galoisInvariance (hC4 : weightSumGaloisInvariance p) : secondMomentEquivariance p := by
  intro H0 F _ _ _ _ _ _ x y ρ hp2 hHyp V H hK hV _ n k σ hσ τ v hdiv
  classical
  set Rσ := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)
  have hAct : Continuous fun q : H0 × F => ρ q.1 q.2 := hHyp.2.2.1
  have hcont : Continuous fun u : F => (ρ σ).symm u := by
    have h1 : Continuous fun u : F => ρ σ⁻¹ u :=
      hAct.comp (continuous_const.prodMk continuous_id)
    convert h1 using 1
    funext u
    rw [map_inv]
    rfl
  have hmemV : ∀ w : V, (ρ σ).symm (w : F) ∈ V := fun w =>
    (hK σ hσ _).1 (by rw [MulEquiv.apply_symm_apply]; exact w.2)
  let α : V →* V :=
    { toFun := fun w => ⟨(ρ σ).symm w, hmemV w⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hαc : Continuous α := (hcont.comp continuous_subtype_val).subtype_mk _
  let T0 : (V →* ℂ_[p]ˣ) → (V →* ℂ_[p]ˣ) := fun ψ =>
    (Units.map Rσ.toMonoidHom).comp (ψ.comp α)
  have hT0 : ∀ ψ : PPowerTorsionChars p V n,
      IsLocallyConstant (T0 ψ.1) ∧ ∀ w, T0 ψ.1 w ^ (p ^ n) = 1 := fun ψ =>
    ⟨(ψ.2.1.comp_continuous hαc).comp (Units.map Rσ.toMonoidHom), fun w => by
      simp only [T0, MonoidHom.comp_apply]
      rw [← map_pow, ψ.2.2, map_one]⟩
  let T : PPowerTorsionChars p V n → PPowerTorsionChars p V n := fun ψ => ⟨T0 ψ.1, hT0 ψ⟩
  have hTv : ∀ (ψ : V →* ℂ_[p]ˣ) (w : V) (hw : ρ σ (w : F) ∈ V),
      ((T0 ψ ⟨ρ σ (w : F), hw⟩ : ℂ_[p]ˣ) : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ w : ℂ_[p]) := by
    intro ψ w hw
    have : α ⟨ρ σ (w : F), hw⟩ = w := Subtype.ext (MulEquiv.symm_apply_apply _ _)
    show Rσ (ψ (α ⟨ρ σ (w : F), hw⟩) : ℂ_[p]) = _
    rw [this]
    rfl
  have hq : ∀ ψ : PPowerTorsionChars p V n, cohomologyWeightQuadratic p ρ V (T ψ).1 = cohomologyWeightQuadratic p ρ V ψ.1 := fun ψ =>
    hC4 H0 F x y ρ hHyp hp2 V hV σ (hK σ hσ) ψ.1 (T ψ).1 ⟨ψ.2.1, n, ψ.2.2⟩ (hTv ψ.1)
  have hinj : Function.Injective T := by
    intro ψ₁ ψ₂ h
    refine Subtype.ext (MonoidHom.ext fun w => Units.ext ?_)
    have hw : ρ σ (w : F) ∈ V := (hK σ hσ (w : F)).2 w.2
    have h1 := congrArg (fun ψ : PPowerTorsionChars p V n =>
      ((ψ.1 ⟨ρ σ (w : F), hw⟩ : ℂ_[p]ˣ) : ℂ_[p])) h
    simp only [T] at h1
    rw [hTv ψ₁.1 w hw, hTv ψ₂.1 w hw] at h1
    exact MulAction.injective ((σ : padicInertiaSubgroup p)) h1
  by_cases hfin : Finite (PPowerTorsionChars p V n)
  · have := Fintype.ofFinite (PPowerTorsionChars p V n)
    have hbij : Function.Bijective T := hinj.bijective_of_finite
    unfold weightQuadraticFourier
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    set Rτ := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (τ : padicAbsGaloisGroup p)
    change _ = Rτ _
    rw [map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine (Fintype.sum_bijective T hbij _ _ (fun _ => rfl)).symm.trans ?_
    refine Finset.sum_congr rfl fun ψ _ => ?_
    have hζ : (ψ.1 v : ℂ_[p]) ^ (p ^ n) = 1 := by
      have := congrArg Units.val (ψ.2.2 v)
      simpa using this
    rw [hq ψ, map_mul, map_intCast, map_pow (T ψ).1, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_inv₀]
    simp only [T]
    rw [hTv ψ.1 v]
    congr 2
    exact smul_root_pow_eq_smul_of_cyclotomicChar_congr p hζ (σ : padicInertiaSubgroup p) τ hdiv
  · rw [not_finite_iff_infinite] at hfin
    unfold weightQuadraticFourier
    rw [Nat.card_eq_zero_of_infinite]
    simp only [Nat.cast_zero, inv_zero, zero_mul]
    exact (map_zero (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (τ : padicAbsGaloisGroup p))).symm

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
