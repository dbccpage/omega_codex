import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.TateBound

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem b_HH0_chi {h : padicInertiaSubgroup p} (hh : h ∈ cyclotomicCharKer p) : inertiaCyclotomicCharVal p h = 1 := by
  have h1 : inertiaCyclotomicChar p h = 1 := MonoidHom.mem_ker.1 hh
  rw [inertiaCyclotomicCharVal, h1, Units.val_one]

theorem b_HH0_conj (σ h : padicInertiaSubgroup p) (hh : h ∈ cyclotomicCharKer p) :
    σ⁻¹ * h * σ ∈ cyclotomicCharKer p := by
  have h1 : inertiaCyclotomicChar p h = 1 := MonoidHom.mem_ker.1 hh
  show σ⁻¹ * h * σ ∈ (inertiaCyclotomicChar p).ker
  rw [MonoidHom.mem_ker, map_mul, map_mul, h1, mul_one, map_inv, inv_mul_cancel]

theorem b_HH0_comm (σ γ : padicInertiaSubgroup p) : (σ * γ)⁻¹ * (γ * σ) ∈ cyclotomicCharKer p := by
  show (σ * γ)⁻¹ * (γ * σ) ∈ (inertiaCyclotomicChar p).ker
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (inertiaCyclotomicChar p γ),
    inv_mul_cancel]

theorem b_fix_iff (x : ℂ_[p]) :
    isFixedBySubgroup p (cyclotomicCharKer p) x ↔ ∀ h : padicInertiaSubgroup p, h ∈ cyclotomicCharKer p → h • x = x := Iff.rfl

theorem b_smul_neg (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : σ • (-x) = -(σ • x) :=
  map_neg (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x

variable {E : padicInertiaSubgroup p → ℂ_[p]}

theorem twisted_cocycle_value_fixed (hE : ∀ σ τ, E (σ * τ) = E σ + (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • E τ)
    (h0 : ∀ h ∈ cyclotomicCharKer p, E h = 0) (σ : padicInertiaSubgroup p) : isFixedBySubgroup p (cyclotomicCharKer p) (E σ) := by
  rw [b_fix_iff]
  intro h hh
  have e1 := hE h σ
  rw [h0 h hh, b_HH0_chi hh, map_one, one_mul, zero_add] at e1
  have e2 := hE σ (σ⁻¹ * h * σ)
  rw [h0 _ (b_HH0_conj σ h hh), padicInertiaSubgroup_smul_zero, mul_zero, add_zero] at e2
  have e3 : σ * (σ⁻¹ * h * σ) = h * σ := by group
  rw [e3] at e2
  rw [← e1, e2]

theorem chi_mul_smul_cocycle_eq_of_eq_zero (hE : ∀ σ τ, E (σ * τ) = E σ + (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • E τ)
    (h0 : ∀ h ∈ cyclotomicCharKer p, E h = 0) (γ : padicInertiaSubgroup p) (hγ : E γ = 0) (σ : padicInertiaSubgroup p) :
    (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • E σ = E σ := by
  have e1 := hE γ σ
  rw [hγ, zero_add] at e1
  have e2 := hE σ γ
  rw [hγ, padicInertiaSubgroup_smul_zero, mul_zero, add_zero] at e2
  have e3 := hE (σ * γ) ((σ * γ)⁻¹ * (γ * σ))
  rw [h0 _ (b_HH0_comm σ γ), padicInertiaSubgroup_smul_zero, mul_zero, add_zero, mul_inv_cancel_left,
    e2] at e3
  rw [← e1, e3]

theorem b_of_solve (γ : padicInertiaSubgroup p)
    (hinj : ∀ o : ℂ_[p], isFixedBySubgroup p (cyclotomicCharKer p) o →
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • o = o → o = 0)
    (hsolve : ∀ e : ℂ_[p], isFixedBySubgroup p (cyclotomicCharKer p) e → ∃ y : ℂ_[p],
      isFixedBySubgroup p (cyclotomicCharKer p) y ∧ (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • y - y = e) :
    coboundaryOfZeroOnKerChi p := by
  intro d hd h0 _
  have hdfix := twisted_cocycle_value_fixed hd h0 γ
  obtain ⟨y, hyfix, hy⟩ := hsolve (-(d γ)) ((b_fix_iff _).2 fun h hh => by
    rw [b_smul_neg, (b_fix_iff _).1 hdfix h hh])
  refine ⟨y, ⊤, isOpen_univ, fun σ _ => ?_⟩
  set D : padicInertiaSubgroup p → ℂ_[p] := fun σ => d σ - (y - (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • y) with hD
  have hDm : ∀ σ τ, D (σ * τ) = D σ + (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • D τ := by
    intro σ τ
    simp only [hD]
    rw [hd, inertiaCyclotomicCharVal_mul, map_mul, b_mul_smul, b_smul_sub, b_smul_sub,
      b_smul_mul, b_iota_fix]
    ring
  have hD0 : ∀ h ∈ cyclotomicCharKer p, D h = 0 := by
    intro h hh
    simp only [hD]
    rw [h0 h hh, b_HH0_chi hh, map_one, one_mul, (b_fix_iff _).1 hyfix h hh]
    ring
  have hDγ : D γ = 0 := by
    simp only [hD]
    linear_combination hy
  have hfixD := twisted_cocycle_value_fixed hDm hD0 σ
  have hkill := chi_mul_smul_cocycle_eq_of_eq_zero hDm hD0 γ hDγ σ
  have h := hinj (D σ) hfixD hkill
  simp only [hD] at h
  linear_combination h

theorem b_of_bound (γ : padicInertiaSubgroup p) (C : ℝ)
    (hb : ∀ o : ℂ_[p], isFixedBySubgroup p (cyclotomicCharKer p) o →
      ‖o‖ ≤ C * ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • o - o‖)
    (hsolve : ∀ e : ℂ_[p], isFixedBySubgroup p (cyclotomicCharKer p) e → ∃ y : ℂ_[p],
      isFixedBySubgroup p (cyclotomicCharKer p) y ∧ (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • y - y = e) :
    coboundaryOfZeroOnKerChi p := by
  refine b_of_solve γ (fun o ho hT => ?_) hsolve
  have h := hb o ho
  rw [hT, sub_self, norm_zero, mul_zero] at h
  exact norm_le_zero_iff.1 h

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
