import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.NormalisedLine

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {x y : F}

theorem coboundaryKillingForm_smul_fix (τ : padicAbsGaloisGroup p) {ψ ψ' : (⊤ : Subgroup F) →* ℂ_[p]ˣ}
    (hτ : ∀ v, τ • (ψ v : ℂ_[p]) = ψ' v) (f : (⊤ : Subgroup F) → ℂ_[p]) :
    coboundaryKillingForm x y ψ' (fun v => τ • f v) = τ • coboundaryKillingForm x y ψ f := by
  simp only [coboundaryKillingForm, padicAbsGalois_smul_sub, padicAbsGalois_smul_mul, galois_smul_one_padicComplex, hτ]

theorem coboundaryKillingForm_smul_fixH (σ : padicInertiaSubgroup p) {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ}
    (hσ : ∀ v, σ • (ψ v : ℂ_[p]) = ψ v) (f : (⊤ : Subgroup F) → ℂ_[p]) :
    coboundaryKillingForm x y ψ (fun v => σ • f v) = σ • coboundaryKillingForm x y ψ f :=
  coboundaryKillingForm_smul_fix (σ : padicAbsGaloisGroup p) hσ f

theorem ne_zero_of_notB {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} {φ : (⊤ : Subgroup F) → ℂ_[p]}
    (h : φ ∉ coboundarySubmodule p ⊤ ψ) : φ ≠ 0 := fun h0 => h (h0 ▸ (coboundarySubmodule p ⊤ ψ).zero_mem)

variable {H0 : Subgroup (padicInertiaSubgroup p)}

theorem hasW_one (hD : crossedHomDeterminedOnGenerators p F x y) {ρ : H0 →* MulAut F}
    {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p ⊤ ψ) (hne : ψ ≠ 1)
    {φ : (⊤ : Subgroup F) → ℂ_[p]} (hφZ : φ ∈ crossedHomSubmodule p ⊤ ψ) (hφB : φ ∉ coboundarySubmodule p ⊤ ψ)
    {d : ℕ} {ks : Fin d → ℤ} (hW : HasCohomologyWeights p ρ ⊤ ψ d ks) :
    ∃ w : ℤ, HasCohomologyWeights p ρ ⊤ ψ 1 ![w] ∧
      ∃ H1 : Subgroup (padicInertiaSubgroup p), IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ H1 ≤ H0 ∧
        PreservesSubgroupChar p ρ H1 ⊤ ψ ∧ ∃ φ1 : (⊤ : Subgroup F) → ℂ_[p], φ1 ∈ crossedHomSubmodule p ⊤ ψ ∧
          coboundaryKillingForm x y ψ φ1 ≠ 0 ∧
          ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H1 → twistedEquivarianceDefect p ρ ⊤ σ w φ1 ∈ coboundarySubmodule p ⊤ ψ := by
  obtain ⟨H1, hH1, hH10, hK1, φs, hZ, hind, hspan, htw⟩ := hW
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hspan φ hφZ
    simp at hc
    exact hφB hc
  set i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  have hB0 : φs i0 ∉ coboundarySubmodule p ⊤ ψ := by
    intro hB
    have := hind (Pi.single i0 1) (by simpa [Pi.single_apply] using hB)
    have h1 := congrFun this i0
    simp at h1
  have hD1 : coboundaryKillingForm x y ψ (φs i0) ≠ 0 := (notB_iff hD hψ hne (hZ i0)).1 hB0
  refine ⟨ks i0, ⟨H1, hH1, hH10, hK1, ![φs i0], fun i => ?_, fun c hc => ?_, fun f hf => ?_,
    fun σ hσ i => ?_⟩, H1, hH1, hH10, hK1, φs i0, hZ i0, hD1, fun σ hσ => htw σ hσ i0⟩
  · fin_cases i
    exact hZ i0
  · have hc' : c 0 • φs i0 ∈ coboundarySubmodule p ⊤ ψ := by simpa using hc
    have h2 := coboundaryKillingForm_B (x := x) (y := y) hc'
    rw [coboundaryKillingForm_smul] at h2
    funext i
    fin_cases i
    simpa [hD1] using h2
  · refine ⟨![coboundaryKillingForm x y ψ f / coboundaryKillingForm x y ψ (φs i0)], ?_⟩
    simpa using sub_div_smul_mem_coboundarySubmodule hD hψ hne (hZ i0) hD1 hf
  · fin_cases i
    exact htw σ hσ i0

theorem exists_open_mul_factor_eq_cyclotomicCharPow_smul (hD : crossedHomDeterminedOnGenerators p F x y) {ρ : H0 →* MulAut F}
    {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p ⊤ ψ) (hne : ψ ≠ 1)
    {φ : (⊤ : Subgroup F) → ℂ_[p]} {H : Subgroup (padicInertiaSubgroup p)} {c : padicInertiaSubgroup p → ℂ_[p]}
    (hL : isCrossedHomLine p ρ ψ φ H c) {w : ℤ} {H1 : Subgroup (padicInertiaSubgroup p)}
    (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) {φ1 : (⊤ : Subgroup F) → ℂ_[p]}
    (hφ1 : φ1 ∈ crossedHomSubmodule p ⊤ ψ) (hD1 : coboundaryKillingForm x y ψ φ1 ≠ 0)
    (htw : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H1 → twistedEquivarianceDefect p ρ ⊤ σ w φ1 ∈ coboundarySubmodule p ⊤ ψ) :
    ∃ G1 : Subgroup (padicInertiaSubgroup p), IsOpen (G1 : Set (padicInertiaSubgroup p)) ∧ G1 ≤ H ∧
      (∀ σ ∈ G1, ∀ v, σ • φ v = φ v) ∧
      ∃ μ : ℂ_[p], μ ≠ 0 ∧ ∀ σ ∈ G1, μ * c σ = cyclotomicCharPow p σ w * (σ • μ) := by
  obtain ⟨hφZ, hφB, hspan, ⟨G0, hG0, hfix⟩, hHo, hHH0, hK, hline⟩ := hL
  have hDφ : coboundaryKillingForm x y ψ φ ≠ 0 := (notB_iff hD hψ hne hφZ).1 hφB
  obtain ⟨μ, hμ⟩ := hspan φ1 hφ1
  have hDμ : coboundaryKillingForm x y ψ φ1 = μ * coboundaryKillingForm x y ψ φ := by
    have := coboundaryKillingForm_B (x := x) (y := y) hμ
    rw [coboundaryKillingForm_sub, coboundaryKillingForm_smul, sub_eq_zero] at this
    exact this
  obtain ⟨β, hβ⟩ := (mem_coboundarySubmodule_top_iff ψ _).1 hμ
  have hφ0 := ne_zero_of_notB hφB
  refine ⟨H ⊓ H1 ⊓ G0, (hHo.inter hH1).inter hG0, fun σ hσ => hσ.1.1,
    fun σ hσ => hfix σ hσ.2, μ, ?_, fun σ hσ => ?_⟩
  · rintro rfl
    rw [zero_mul] at hDμ
    exact hD1 hDμ
  obtain ⟨⟨hσH, hσH1⟩, hσG0⟩ := hσ
  have hσψ : ∀ v, σ • (ψ v : ℂ_[p]) = ψ v :=
    fix_psi_of_fix hφZ hφ0 σ (hfix σ hσG0)
  set s : H0 := ⟨σ, hHH0 hσH⟩
  have hs : (s : padicInertiaSubgroup p) = σ := rfl
  have hψs : ∀ v : (⊤ : Subgroup F), ψ (toTopSubgroup (ρ s (v : F))) = ψ v := by
    intro v
    apply Units.ext
    rw [hK.2 s hσH v (Subgroup.mem_top _), hσψ v]
  have h1 : coboundaryKillingForm x y ψ (fun v => φ (toTopSubgroup (ρ s (v : F)))) =
      c σ * coboundaryKillingForm x y ψ φ := by
    have hB := coboundaryKillingForm_B (x := x) (y := y) (hline s hσH)
    have e : (fun v : (⊤ : Subgroup F) => φ (toTopSubgroup (ρ s (v : F))) -
        c (s : padicInertiaSubgroup p) * ((s : padicInertiaSubgroup p) • φ v)) =
        (fun v : (⊤ : Subgroup F) => φ (toTopSubgroup (ρ s (v : F)))) - c σ • φ := by
      funext v
      simp [hs, hfix σ hσG0 v]
    rw [e, coboundaryKillingForm_sub, coboundaryKillingForm_smul, sub_eq_zero] at hB
    exact hB
  have hφ1e : ∀ v, φ1 v = μ * φ v + β * ((ψ v : ℂ_[p]) - 1) := by
    intro v
    have := congrFun hβ v
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at this
    rw [this]
    ring
  have h2 : coboundaryKillingForm x y ψ (fun v => φ1 (toTopSubgroup (ρ s (v : F)))) =
      μ * (c σ * coboundaryKillingForm x y ψ φ) := by
    have e : (fun v : (⊤ : Subgroup F) => φ1 (toTopSubgroup (ρ s (v : F)))) =
        μ • (fun v : (⊤ : Subgroup F) => φ (toTopSubgroup (ρ s (v : F)))) +
          β • (fun v : (⊤ : Subgroup F) => (ψ v : ℂ_[p]) - 1) := by
      funext v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hφ1e, hψs v]
    rw [e, coboundaryKillingForm_add, coboundaryKillingForm_smul, coboundaryKillingForm_smul, h1,
      coboundaryKillingForm_B ((mem_coboundarySubmodule_top_iff ψ _).2 ⟨1, one_smul _ _⟩), mul_zero, add_zero]
  have h3 := coboundaryKillingForm_B (x := x) (y := y) (htw s hσH1)
  have e3 : twistedEquivarianceDefect p ρ ⊤ s w φ1 = (fun v : (⊤ : Subgroup F) => φ1 (toTopSubgroup (ρ s (v : F)))) -
      cyclotomicCharPow p σ w • (fun v => σ • φ1 v) := by
    funext v
    simp [twistedEquivarianceDefect, hs]
  rw [e3, coboundaryKillingForm_sub, coboundaryKillingForm_smul, h2,
    coboundaryKillingForm_smul_fixH σ hσψ φ1, hDμ] at h3
  have hfD : σ • coboundaryKillingForm x y ψ φ = coboundaryKillingForm x y ψ φ := by
    rw [← coboundaryKillingForm_smul_fixH σ hσψ φ]
    congr 1
    funext v
    exact hfix σ hσG0 v
  rw [padicInertia_smul_eq_coe_smul, padicAbsGalois_smul_mul, ← padicInertia_smul_eq_coe_smul, ← padicInertia_smul_eq_coe_smul, hfD] at h3
  have h4 : (μ * c σ - cyclotomicCharPow p σ w * (σ • μ)) * coboundaryKillingForm x y ψ φ = 0 := by
    linear_combination h3
  rcases mul_eq_zero.1 h4 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hDφ

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
