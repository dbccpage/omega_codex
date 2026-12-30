import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.UniformLanglandsTriple
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a4c
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW

theorem cond_ge_one {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) : 1 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond f := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  have h1 : 1 ≤ ∏ᶠ (v : RamanujanSelberg.Pl F), RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.aExp f v := by
    apply finprod_induction (p := fun x : ℝ => 1 ≤ x)
    · exact le_rfl
    · intro x y hx hy; nlinarith
    · intro v
      apply one_le_pow₀
      unfold RamanujanSelberg.q
      have : Ideal.absNorm v.asIdeal ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have h2 : 1 ≤ ∏ τ, (Multiset.map (fun z => 1 + ‖z‖) (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ)).prod := by
    apply Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
    · intro x y hx hy; nlinarith
    · exact le_rfl
    · intro τ _
      apply Multiset.prod_induction (fun x : ℝ => 1 ≤ x)
      · intro x y hx hy; nlinarith
      · exact le_rfl
      · intro x hx
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
        linarith [norm_nonneg z]
  nlinarith


theorem fac_eq {k : Fld} [NumberField k] [IsCMField k] (π π' : ArtinGalois.PW.Form k) [d : Decidable (π = π')] (z : ℂ)
    (hz : z + 1 ≠ 0) :
    ‖1 + z‖ ^ ArtinGalois.AutomorphicAnalyticInputs.δ π.out.1 π'.out.1 * ‖(if π = π' then (z + 1)⁻¹ else 1 : ℂ)‖ = 1 := by
  by_cases h : π = π'
  · subst h
    have hN : ArtinGalois.Pair.Near π.out.1 π.out.1 := (ArtinGalois.PW.near (k := k)).iseqv.refl π.out
    have : ArtinGalois.AutomorphicAnalyticInputs.δ π.out.1 π.out.1 = 1 := by simp [ArtinGalois.AutomorphicAnalyticInputs.δ, hN]
    rw [this, if_pos rfl, pow_one, norm_inv, add_comm 1 z]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz)
  · have hN : ¬ ArtinGalois.Pair.Near π.out.1 π'.out.1 := by
      intro hN
      apply h
      rw [← Quotient.out_eq π, ← Quotient.out_eq π']
      exact Quotient.sound hN
    have : ArtinGalois.AutomorphicAnalyticInputs.δ π.out.1 π'.out.1 = 0 := by simp [ArtinGalois.AutomorphicAnalyticInputs.δ, hN]
    rw [this, if_neg h]; simp

theorem main (hq : ArtinGalois.PW.UniformLocalLanglandsBridge) (hHT : ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound) (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (hB : BaseField k) : ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (C₁ : ℝ) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
    let W := worldOfWeightMass T Tw n gc D
    let c : Consts := ⟨A, C₁, C⟩
    ∀ ε > (0 : ℝ), ∃ K, ∀ π π', (base T).rank π ≤ c.R → (base T).rank π' ≤ c.R → ∀ z : ℂ, -c.ϑ ≤ z.re →
      ‖W.DD π π' z‖ ≤ K * ((base T).cond π * (base T).cond π' * (1 + ‖z‖)) ^ (c.C * max (-z.re) 0 + ε) := by
  obtain ⟨a, ε₀, r, hL, hq'⟩ := hq k k' L K hS T hB
  refine ⟨0, fun A _ => ?_⟩
  obtain ⟨CH, hCH⟩ := hHT a ε₀ r hL k (2 * A + 1)
  refine ⟨max CH 1, le_max_right _ _, fun C₁ Tw n gc D => ?_⟩
  intro W c ε hε
  obtain ⟨cH, hcH⟩ := hCH (ε / 2) (by positivity)
  obtain ⟨K₀, hK₀⟩ := hq' (2 * A + 1) (ε / 2) (by positivity) Tw n gc D
  refine ⟨max K₀ 0 * max cH 0, fun π π' hπ hπ' z hz => ?_⟩
  have hR : c.R = 2 * A + 1 := rfl
  have hϑ : c.ϑ = 1 / (((2 * A + 1 : ℕ) : ℝ) ^ 2 + 1) := rfl
  have hϑ2 : c.ϑ ≤ 1 / 2 := by
    rw [hϑ]; apply one_div_le_one_div_of_le (by norm_num)
    have : (1 : ℝ) ≤ ((2 * A + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (2 * A)
    nlinarith
  have hz' : -1 / (((2 * A + 1 : ℕ) : ℝ) ^ 2 + 1) ≤ z.re := by rw [neg_div, ← hϑ]; exact hz
  obtain ⟨Q, -, hQ, η, E, hRS, hFin, hDD⟩ := hK₀ π π' hπ hπ'
  have hre : (1 : ℝ) / 2 ≤ (1 + z).re := by simp; linarith
  have hE := hcH π.out.1 π'.out.1 η E π.out.2 π'.out.2 hπ hπ' hRS hFin (1 + z) hre
  have hs1 : (1 + z - 1) = z := by ring
  have hm1 : (1 : ℝ) - (1 + z).re = -z.re := by simp
  rw [hs1, hm1] at hE
  have hz1 : z + 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hX : 1 ≤ (base T).cond π * (base T).cond π' :=
    one_le_mul_of_one_le_of_one_le (cond_ge_one _) (cond_ge_one _)
  have hY : 1 ≤ (base T).cond π * (base T).cond π' * (1 + ‖z‖) :=
    one_le_mul_of_one_le_of_one_le hX (by linarith [norm_nonneg z])
  set X := (base T).cond π * (base T).cond π'
  set Y := X * (1 + ‖z‖)
  set m := max (-z.re) 0
  have hm0 : 0 ≤ m := le_max_right _ _
  have hQ' : ‖Q z‖ ≤ max K₀ 0 * Y ^ (ε / 2) := by
    calc ‖Q z‖ ≤ K₀ * X ^ (ε / 2) := (hQ z hz').1
      _ ≤ max K₀ 0 * X ^ (ε / 2) := by gcongr; exact le_max_left _ _
      _ ≤ max K₀ 0 * Y ^ (ε / 2) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
        apply Real.rpow_le_rpow (by linarith) _ (by linarith)
        exact le_mul_of_one_le_right (by linarith) (by linarith [norm_nonneg z])
  have hE' : ‖E (1 + z)‖ ≤ max cH 0 * ‖1 + z‖ ^ ArtinGalois.AutomorphicAnalyticInputs.δ π.out.1 π'.out.1 * Y ^ (CH * m + ε / 2) := by
    have hE2 : ‖E (1 + z)‖ ≤ cH * ‖1 + z‖ ^ ArtinGalois.AutomorphicAnalyticInputs.δ π.out.1 π'.out.1 * Y ^ (CH * m + ε / 2) := hE
    refine hE2.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _)
  have hf : ‖1 + z‖ ^ ArtinGalois.AutomorphicAnalyticInputs.δ π.out.1 π'.out.1 * ‖(if π = π' then (z + 1)⁻¹ else 1 : ℂ)‖ = 1 :=
    fac_eq (k := k) π π' (d := Classical.propDecidable _) z hz1
  have hexp : Y ^ (ε / 2) * Y ^ (CH * m + ε / 2) ≤ Y ^ (max CH 1 * m + ε) := by
    rw [← Real.rpow_add (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hY
    have : CH * m ≤ max CH 1 * m := mul_le_mul_of_nonneg_right (le_max_left _ _) hm0
    linarith
  show ‖(worldOfWeightMass T Tw n gc D).DD π π' z‖ ≤ _
  rw [hDD z hz', norm_mul, norm_mul]
  have hK0 : 0 ≤ max K₀ 0 := le_max_right _ _
  have hc0 : 0 ≤ max cH 0 := le_max_right _ _
  have hYp : 0 ≤ Y ^ (ε / 2) := Real.rpow_nonneg (by linarith) _
  have hYp2 : 0 ≤ Y ^ (CH * m + ε / 2) := Real.rpow_nonneg (by linarith) _
  calc ‖Q z‖ * ‖E (1 + z)‖ * ‖(if π = π' then (z + 1)⁻¹ else 1 : ℂ)‖
      ≤ (max K₀ 0 * Y ^ (ε / 2)) * (max cH 0 * ‖1 + z‖ ^ ArtinGalois.AutomorphicAnalyticInputs.δ π.out.1 π'.out.1 * Y ^ (CH * m + ε / 2)) *
        ‖(if π = π' then (z + 1)⁻¹ else 1 : ℂ)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hQ' hE' (norm_nonneg _) (mul_nonneg hK0 hYp)) (norm_nonneg _)
    _ = max K₀ 0 * max cH 0 * (Y ^ (ε / 2) * Y ^ (CH * m + ε / 2)) *
        (‖1 + z‖ ^ ArtinGalois.AutomorphicAnalyticInputs.δ π.out.1 π'.out.1 * ‖(if π = π' then (z + 1)⁻¹ else 1 : ℂ)‖) := by ring
    _ = max K₀ 0 * max cH 0 * (Y ^ (ε / 2) * Y ^ (CH * m + ε / 2)) := by rw [hf, mul_one]
    _ ≤ max K₀ 0 * max cH 0 * Y ^ (max CH 1 * m + ε) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hK0 hc0)

end ArtinGaloisProofs.a4c
