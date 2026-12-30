import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.PrincipalUnitGenerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CyclotomicKernelFixedField.FixedElements

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem b_gamma : ∃ γ : padicInertiaSubgroup p, (p : ℤ_[p]) ^ 2 ∣ inertiaCyclotomicCharVal p γ - (1 + p) := by
  have hu : IsUnit (1 + (p : ℤ_[p])) := b_isUnit ⟨1, by ring⟩
  obtain ⟨γ, hγ⟩ := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.onto_all p 2 hu.unit
  refine ⟨γ, ?_⟩
  have h1 : inertiaCyclotomicCharVal p γ - (1 + p) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 2) := by
    rw [RingHom.mem_ker, map_sub, inertiaCyclotomicCharVal, hγ, IsUnit.unit_spec, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  exact h1

theorem b_iota (a : ℤ_[p]) :
    (rankOneBaseCp p).ι a = algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) := rfl

theorem b_iota_norm (a : ℤ_[p]) : ‖(rankOneBaseCp p).ι a‖ = ‖a‖ := by
  rw [b_iota, padicComplex_norm_algebraMap, PadicInt.padic_norm_e_of_padicInt]

theorem b_iota_fix (σ : padicInertiaSubgroup p) (a : ℤ_[p]) : σ • (rankOneBaseCp p).ι a = (rankOneBaseCp p).ι a :=
  completedMaxUnramified_fix σ _ (algebraMap_mem_completedMaxUnramified (a : ℚ_[p]))

theorem b_chi_norm (σ : padicInertiaSubgroup p) : ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)‖ = 1 := by
  rw [b_iota_norm, inertiaCyclotomicCharVal, PadicInt.norm_units]

theorem b_isom (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : ‖σ • x‖ = ‖x‖ :=
  norm_padicAbsGalois_smul (σ : padicAbsGaloisGroup p) x

theorem b_smul_mul (σ : padicInertiaSubgroup p) (a x : ℂ_[p]) : σ • (a * x) = σ • a * σ • x :=
  map_mul (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) a x

theorem b_smul_sub (σ : padicInertiaSubgroup p) (a x : ℂ_[p]) : σ • (a - x) = σ • a - σ • x :=
  map_sub (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) a x

theorem b_smul_add (σ : padicInertiaSubgroup p) (a x : ℂ_[p]) : σ • (a + x) = σ • a + σ • x :=
  map_add (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) a x

theorem b_mul_smul (σ τ : padicInertiaSubgroup p) (x : ℂ_[p]) : (σ * τ) • x = σ • (τ • x) :=
  smul_mul_grp σ τ x

def twistedCoboundary (o : ℂ_[p]) (g : padicInertiaSubgroup p) : ℂ_[p] := (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p g) * g • o - o

theorem twistedCoboundary_mul (o : ℂ_[p]) (g h : padicInertiaSubgroup p) :
    twistedCoboundary o (g * h) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p g) * g • twistedCoboundary o h + twistedCoboundary o g := by
  unfold twistedCoboundary
  rw [inertiaCyclotomicCharVal_mul, map_mul, b_mul_smul, b_smul_sub, b_smul_mul,
    b_iota_fix]
  ring

theorem twistedCoboundary_le (o : ℂ_[p]) (g h : padicInertiaSubgroup p) :
    ‖twistedCoboundary o (g * h)‖ ≤ max ‖twistedCoboundary o h‖ ‖twistedCoboundary o g‖ := by
  rw [twistedCoboundary_mul]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (le_of_eq ?_)
  rw [norm_mul, b_chi_norm, one_mul, b_isom]

theorem twistedCoboundary_pow (o : ℂ_[p]) (γ : padicInertiaSubgroup p) (n : ℕ) :
    ‖twistedCoboundary o (γ ^ n)‖ ≤ ‖twistedCoboundary o γ‖ := by
  induction n with
  | zero =>
    have h1 : (1 : padicInertiaSubgroup p) • o = o := by
      rw [padicInertiaSubgroup_smul_def, OneMemClass.coe_one]; exact one_smul _ o
    rw [pow_zero, twistedCoboundary, inertiaCyclotomicCharVal_one, map_one, one_mul, h1, sub_self, norm_zero]
    exact norm_nonneg _
  | succ n ih =>
    rw [pow_succ']
    exact (twistedCoboundary_le o γ (γ ^ n)).trans (max_le ih le_rfl)

theorem b_chi_inv_mul (g σ : padicInertiaSubgroup p) :
    inertiaCyclotomicCharVal p (g⁻¹ * σ) - 1 = inertiaCyclotomicCharVal p g⁻¹ * (inertiaCyclotomicCharVal p σ - inertiaCyclotomicCharVal p g) := by
  have h1 : inertiaCyclotomicCharVal p g⁻¹ * inertiaCyclotomicCharVal p g = 1 := by
    rw [← inertiaCyclotomicCharVal_mul, inv_mul_cancel, inertiaCyclotomicCharVal_one]
  rw [inertiaCyclotomicCharVal_mul, mul_sub, h1]

theorem norm_twistedCoboundary_le (hp3 : 3 ≤ p) (γ : padicInertiaSubgroup p) (hγ : (p : ℤ_[p]) ^ 2 ∣ inertiaCyclotomicCharVal p γ - (1 + p))
    (o : ℂ_[p]) (ho : isFixedBySubgroup p (cyclotomicCharKer p) o) (σ : padicInertiaSubgroup p)
    (hσ : (p : ℤ_[p]) ∣ inertiaCyclotomicCharVal p σ - 1) : ‖twistedCoboundary o σ‖ ≤ ‖twistedCoboundary o γ‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have key : ∀ ε : ℝ, 0 < ε → ‖twistedCoboundary o σ‖ ≤ max ε ‖twistedCoboundary o γ‖ := by
    intro ε hε
    obtain ⟨m1, hm1⟩ := AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂.exists_level_norm_smul_sub_le o ho ε hε
    obtain ⟨m2, hm2⟩ : ∃ m2 : ℕ, (p : ℝ) ^ (-(m2 : ℤ)) * ‖o‖ ≤ ε := by
      by_cases ho0 : ‖o‖ = 0
      · exact ⟨0, by rw [ho0, mul_zero]; exact hε.le⟩
      have hopos : 0 < ‖o‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ho0)
      obtain ⟨m2, hm2⟩ := exists_pow_lt_of_lt_one (div_pos hε hopos) (inv_lt_one_of_one_lt₀ hp1)
      refine ⟨m2, ?_⟩
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      have := (lt_div_iff₀ hopos).1 hm2
      linarith
    set m := max m1 m2
    obtain ⟨n, hn⟩ := b_gen hp3 (inertiaCyclotomicCharVal p γ) hγ (inertiaCyclotomicCharVal p σ) hσ m
    set τ := (γ ^ n)⁻¹ * σ with hτ
    have hχγn : inertiaCyclotomicCharVal p (γ ^ n) = inertiaCyclotomicCharVal p γ ^ n := by simp [inertiaCyclotomicCharVal]
    have hτ1 : ‖inertiaCyclotomicCharVal p τ - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
      rw [hτ, b_chi_inv_mul, norm_mul, inertiaCyclotomicCharVal, PadicInt.norm_units, one_mul, hχγn]
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
      exact hn
    have hmono : ∀ k : ℕ, k ≤ m → (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) ^ (-(k : ℤ)) := fun k hk =>
      zpow_le_zpow_right₀ hp1.le (by omega)
    have hτo : ‖τ • o - o‖ ≤ ε := hm1 τ (hτ1.trans (hmono m1 (le_max_left _ _)))
    have hSτ : ‖twistedCoboundary o τ‖ ≤ ε := by
      have e : twistedCoboundary o τ = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p τ) * (τ • o - o) +
          (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p τ - 1) * o := by
        unfold twistedCoboundary; rw [map_sub, map_one]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, b_chi_norm, one_mul]; exact hτo
      · rw [norm_mul, b_iota_norm]
        exact (mul_le_mul_of_nonneg_right (hτ1.trans (hmono m2 (le_max_right _ _)))
          (norm_nonneg _)).trans hm2
    have hσe : σ = γ ^ n * τ := by rw [hτ, mul_inv_cancel_left]
    rw [hσe]
    refine (twistedCoboundary_le o (γ ^ n) τ).trans (max_le ?_ ?_)
    · exact hSτ.trans (le_max_left _ _)
    · exact (twistedCoboundary_pow o γ n).trans (le_max_right _ _)
  by_contra hlt0
  have hlt := not_le.1 hlt0
  set r := ‖twistedCoboundary o γ‖
  set s := ‖twistedCoboundary o σ‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have h := key ((r + s) / 2) (by linarith)
  rw [max_eq_left (by linarith)] at h
  linarith

theorem tate_norm_le_mul_norm_twisted_smul_sub (hp3 : 3 ≤ p) (γ : padicInertiaSubgroup p)
    (hγ : (p : ℤ_[p]) ^ 2 ∣ inertiaCyclotomicCharVal p γ - (1 + p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ o : ℂ_[p], isFixedBySubgroup p (cyclotomicCharKer p) o →
      ‖o‖ ≤ C * ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • o - o‖ := by
  obtain ⟨cT, hcT⟩ := AbsoluteGrothendieck.PadicGaloisTowers.Top.latticeTateCondition_rankOneTateTwistBase p hp3 (AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroup p 1)
    (AbsoluteGrothendieck.SenOperatorRankOne.A.gam_open p 1)
  refine ⟨(p : ℝ) ^ (((0 : ℕ) : ℝ) + cT), Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _,
    fun o ho => ?_⟩
  refine hcT 0 o (Subfield.mem_top o) _ fun σ _ _ => ?_
  have hσ0 : isOneModPow p 1 (cyclotomicCharPadicInt p σ) := σ.2
  have hσ1 : (p : ℤ_[p]) ∣ inertiaCyclotomicCharVal p σ - 1 := by
    have e : isOneModPow p 1 (cyclotomicCharPadicInt p σ) = ((p : ℤ_[p]) ^ 1 ∣ inertiaCyclotomicCharVal p σ - 1) := rfl
    rw [e, pow_one] at hσ0
    exact hσ0
  exact norm_twistedCoboundary_le hp3 γ hγ o ho σ hσ1

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
