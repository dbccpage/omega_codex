import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem padicInertiaSubgroup_smul_add (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x + y) = σ • x + σ • y :=
  map_add (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem padicInertiaSubgroup_smul_sub (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x - y) = σ • x - σ • y :=
  map_sub (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem padicInertiaSubgroup_smul_padicInt_coe (σ : padicInertiaSubgroup p) (a : ℤ_[p]) : σ • (rankOneBaseCp p).ι a = (rankOneBaseCp p).ι a :=
  AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ a

theorem tendsto_zero_of_eventually_prime_pow_dvd {c : padicInertiaSubgroup p → ℤ_[p]}
    (hs : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), (p : ℤ_[p]) ^ k ∣ c σ) :
    Tendsto c (𝓝 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  filter_upwards [hs k] with σ hσ
  rw [dist_zero_right]
  have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow (c σ) k).2 (Ideal.mem_span_singleton.2 hσ)
  refine lt_of_le_of_lt h1 ?_
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hk

theorem twistedCocycleCoboundaryOpen_of_kerChi (hA : cocycleCoboundaryOnKerChi p) (hB : coboundaryOfZeroOnKerChi p) : twistedCocycleCoboundaryOpen p := by
  intro c hc hs
  obtain ⟨x0, hx0⟩ := hA c hc hs
  set ι := (rankOneBaseCp p).ι with hι
  set d : padicInertiaSubgroup p → ℂ_[p] := fun σ => ι (c σ) - x0 + ι (inertiaCyclotomicCharVal p σ) * σ • x0 with hd
  have hcoc : ∀ σ τ, d (σ * τ) = d σ + ι (inertiaCyclotomicCharVal p σ) * σ • d τ := by
    intro σ τ
    simp only [hd]
    rw [hc, inertiaCyclotomicCharVal_mul, smul_mul_grp, padicInertiaSubgroup_smul_add, padicInertiaSubgroup_smul_sub, padicInertiaSubgroup_smul_mul,
      padicInertiaSubgroup_smul_padicInt_coe, padicInertiaSubgroup_smul_padicInt_coe, map_add, map_mul, map_mul]
    ring
  have h0 : ∀ σ ∈ cyclotomicCharKer p, d σ = 0 := by
    intro σ hσ
    have hχ : inertiaCyclotomicCharVal p σ = 1 := by
      have h1 : inertiaCyclotomicChar p σ = 1 := hσ
      rw [inertiaCyclotomicCharVal, h1, Units.val_one]
    simp only [hd]
    rw [hχ, map_one, one_mul, hx0 σ hσ]
    ring
  have hcont : Tendsto d (𝓝 1) (𝓝 0) := by
    have hc0 : c 1 = 0 := kummerCocycleOfP_one hc
    have h1 : Tendsto (fun σ => ι (c σ)) (𝓝 1) (𝓝 (ι 0)) :=
      ((rankOneBaseCp p).ι_cont.tendsto 0).comp (tendsto_zero_of_eventually_prime_pow_dvd hs)
    have h2 : Tendsto (fun σ : padicInertiaSubgroup p => ι (inertiaCyclotomicCharVal p σ)) (𝓝 1) (𝓝 (ι (inertiaCyclotomicCharVal p 1))) :=
      ((rankOneBaseCp p).ι_cont.comp inertiaCyclotomicChar_cont).tendsto 1
    have h3 : Tendsto (fun σ : padicInertiaSubgroup p => σ • x0) (𝓝 1) (𝓝 ((1 : padicInertiaSubgroup p) • x0)) :=
      ((continuous_padicAbsGalois_orbit x0).comp continuous_subtype_val).tendsto 1
    have h4 := (h1.sub (tendsto_const_nhds (x := x0))).add (h2.mul h3)
    have e1 : (1 : padicInertiaSubgroup p) • x0 = x0 := by
      rw [padicInertiaSubgroup_smul_def, OneMemClass.coe_one]; exact one_smul _ x0
    rw [e1, map_zero, inertiaCyclotomicCharVal_one, map_one, one_mul, zero_sub, neg_add_cancel] at h4
    exact h4
  obtain ⟨y, H, hH, hy⟩ := hB d hcoc h0 hcont
  refine ⟨x0 + y, H, hH, fun σ hσ => ?_⟩
  have e := hy σ hσ
  simp only [hd] at e
  rw [padicInertiaSubgroup_smul_add]
  linear_combination e

theorem inst_of_AB (hp3 : 3 ≤ p) (hA : cocycleCoboundaryOnKerChi p) (hB : coboundaryOfZeroOnKerChi p) :
    ∃ (π ζ : ℕ → ℂ_[p]) (c : padicInertiaSubgroup p → ℤ_[p]),
      IsKummerCocycleOfPrime p π ζ c ∧ isSenGaloisData p 2 ⊤ (kummerCocycleMatrix p c) ∧
      ∃ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ = 1 ∧ kummerCocycleMatrix p c σ ≠ 1 :=
  exists_kummerCocycleMatrix_ne_one_on_ker hp3 (twistedCocycleCoboundaryOpen_of_kerChi hA hB)

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
