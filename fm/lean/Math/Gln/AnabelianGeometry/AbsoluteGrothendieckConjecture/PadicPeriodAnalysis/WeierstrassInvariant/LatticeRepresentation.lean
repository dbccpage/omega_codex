import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.LatticeLowerBound

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def latticeInclusion (v : Fin S.h → ℤ_[p]) : padicRationalSpace p S.h := fun k => (v k : ℚ_[p])

def latticeActionLinear (σ : G) : (Fin S.h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin S.h → ℤ_[p]) where
  toFun v := fun i => ⟨S.act σ (latticeInclusion S v) i, S.act_lat σ _ (fun k => (v k).2) i⟩
  map_add' v w := by
    funext i; apply Subtype.ext
    have : latticeInclusion S (v + w) = latticeInclusion S v + latticeInclusion S w := by
      funext k; simp [latticeInclusion]
    simp only [this, map_add, Pi.add_apply]
    rfl
  map_smul' c v := by
    funext i; apply Subtype.ext
    have : latticeInclusion S (c • v) = (c : ℚ_[p]) • latticeInclusion S v := by
      funext k; simp [latticeInclusion]
    simp only [this, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rfl

theorem latticeInclusion_rhoL (σ : G) (v : Fin S.h → ℤ_[p]) :
    latticeInclusion S (latticeActionLinear S σ v) = S.act σ (latticeInclusion S v) := rfl

theorem latticeActionLinear_mul (σ τ : G) :
    latticeActionLinear S (σ * τ) = (latticeActionLinear S σ).comp (latticeActionLinear S τ) := by
  refine LinearMap.ext fun v => funext fun i => Subtype.ext ?_
  show S.act (σ * τ) (latticeInclusion S v) i = S.act σ (latticeInclusion S (latticeActionLinear S τ v)) i
  rw [latticeInclusion_rhoL, map_mul, LinearEquiv.mul_apply]

theorem latticeActionLinear_one : latticeActionLinear S 1 = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun i => Subtype.ext ?_
  show S.act 1 (latticeInclusion S v) i = (v i : ℚ_[p])
  rw [map_one]; rfl

def latticeRepresentation : G →* ((Fin S.h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin S.h → ℤ_[p])) where
  toFun σ := LinearEquiv.ofLinearMap (latticeActionLinear S σ) (latticeActionLinear S σ⁻¹)
    (by rw [← latticeActionLinear_mul, mul_inv_cancel, latticeActionLinear_one])
    (by rw [← latticeActionLinear_mul, inv_mul_cancel, latticeActionLinear_one])
  map_one' := by
    apply LinearEquiv.ext; intro v
    show latticeActionLinear S 1 v = v
    rw [latticeActionLinear_one]; rfl
  map_mul' σ τ := by
    apply LinearEquiv.ext; intro v
    show latticeActionLinear S (σ * τ) v = latticeActionLinear S σ (latticeActionLinear S τ v)
    rw [latticeActionLinear_mul]; rfl

theorem latticeRepresentation_apply (σ : G) (v : Fin S.h → ℤ_[p]) : latticeRepresentation S σ v = latticeActionLinear S σ v := rfl

theorem latticeRepresentation_cont (v : Fin S.h → ℤ_[p]) : Continuous fun σ : G => latticeRepresentation S σ v := by
  refine continuous_pi fun i => ?_
  show Continuous fun σ : G => (⟨S.act σ (latticeInclusion S v) i, _⟩ : ℤ_[p])
  exact Continuous.subtype_mk ((continuous_apply i).comp (S.act_cont _)) _

theorem latticeRepresentation_eq_one_of_fixes (σ : G) (hσ : ∀ x ∈ S.F', σ • x = x) : latticeRepresentation S σ = 1 := by
  apply LinearEquiv.ext; intro v
  rw [latticeRepresentation_apply]
  show latticeActionLinear S σ v = v
  funext i; apply Subtype.ext
  show S.act σ (latticeInclusion S v) i = (v i : ℚ_[p])
  rw [S.act_eq_self_of_fixes σ hσ]; rfl

theorem T_nbhd : ∃ m : ℕ, ∀ w : padicRationalSpace p S.h,
    (∀ i, ‖w i‖ ≤ (p : ℝ) ^ (-(m : ℤ))) → w ∈ S.T := by
  have hopen : IsOpen S.T := isOpen_lt (gnorm_cont S) continuous_const
  have h0 : (0 : padicRationalSpace p S.h) ∈ S.T := by
    show S.gnorm 0 < expConvergenceRadius p
    rw [gnorm_zero]; exact zero_lt_expConvergenceRadius
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨m, fun w hw => hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
  intro i
  calc ‖w i‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := hw i
    _ = ((p : ℝ)⁻¹) ^ m := by rw [zpow_neg, zpow_natCast, inv_pow]
    _ < ε := hm

theorem act_sub_self_mem_T (hN : W4Norm S) : ∃ k : ℕ, ∀ (σ : G) (ν : ℕ) (a : padicRationalSpace p S.h),
    (∀ v i, ‖(latticeRepresentation S σ v - v) i‖ ≤ (p : ℝ) ^ (-((ν + k : ℕ) : ℤ))) →
    (p : ℚ_[p]) ^ ν • a ∈ S.T → S.act σ a - a ∈ S.T := by
  obtain ⟨n0, hn0⟩ := hN.T_sub
  obtain ⟨m, hm⟩ := T_nbhd S
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨n0 + m, fun σ ν a hσ ha => hm _ fun i => ?_⟩
  set b : padicRationalSpace p S.h := (p : ℚ_[p]) ^ (ν + n0) • a with hb
  have hbl : ∀ k, ‖b k‖ ≤ 1 := by
    intro k
    have h1 : ‖((p : ℚ_[p]) ^ ν • a) k‖ ≤ (p : ℝ) ^ n0 := hn0 ha k
    have : b k = (p : ℚ_[p]) ^ n0 * ((p : ℚ_[p]) ^ ν • a) k := by
      rw [hb]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, norm_mul, Padic.norm_p_pow]
    calc (p : ℝ) ^ (-(n0 : ℤ)) * ‖((p : ℚ_[p]) ^ ν • a) k‖
        ≤ (p : ℝ) ^ (-(n0 : ℤ)) * (p : ℝ) ^ n0 :=
          mul_le_mul_of_nonneg_left h1 (zpow_nonneg hp0.le _)
      _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hp0.ne')]
  let v : Fin S.h → ℤ_[p] := fun k => ⟨b k, hbl k⟩
  have hv : latticeInclusion S v = b := rfl
  have hσv := hσ v i
  have hcoe : ((latticeRepresentation S σ v - v) i : ℚ_[p]) = (S.act σ b - b) i := by
    rw [Pi.sub_apply, PadicInt.coe_sub, latticeRepresentation_apply]
    show S.act σ (latticeInclusion S v) i - (v i : ℚ_[p]) = _
    rw [hv]; rfl
  have hnorm : ‖(latticeRepresentation S σ v - v) i‖ = ‖(S.act σ b - b) i‖ := by
    rw [← hcoe]; rfl
  rw [hnorm] at hσv
  have hlin : (S.act σ b - b) i = (p : ℚ_[p]) ^ (ν + n0) * (S.act σ a - a) i := by
    rw [hb, map_smul, ← smul_sub]; rfl
  rw [hlin, norm_mul, Padic.norm_p_pow] at hσv
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-((ν + n0 : ℕ) : ℤ)) := zpow_pos hp0 _
  have := (le_div_iff₀' hpos).mpr hσv
  calc ‖(S.act σ a - a) i‖ ≤ (p : ℝ) ^ (-((ν + (n0 + m) : ℕ) : ℤ)) /
        (p : ℝ) ^ (-((ν + n0 : ℕ) : ℤ)) := this
    _ = (p : ℝ) ^ (-(m : ℤ)) := by
      rw [← zpow_sub₀ hp0.ne']; congr 1; push_cast; ring

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R
