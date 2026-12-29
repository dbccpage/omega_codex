import ClassicalActionWave

/-!
# AlephExternal.Sciences.Physics.Quantum.ClassicalActionCounterexamples

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/ClassicalActionCounterexamples.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-unresolved-bare-imports.
AuthorityEffect: None. Original sha256: 633c75311241f8618e59a3b8beb1095aaab7ad7d3d50b707d357d67330e3fe70
-/

/-!
# Two counterexamples to Lemma 3.1 of Lohmiller and Slotine

AuthorityEffect: None.

Source: Lohmiller and Slotine, "On computing quantum waves exactly from classical action",
Proc. R. Soc. A 482: 20250413 (2026), doi:10.1098/rspa.2025.0413, Lemma 3.1 (eq. (3.1)), in the version recorded in
dag/derivations/20_continuum_interface/tfq_2622_*.md (section "Counterexamples to Lemma 3.1 as
printed") and tfq_2625_*.md. This module ports the identities of the three checks `gaussian_ensemble_at_rest`,
`constant_start_classical_evolution` and `constant_start_residual_closed_form` of
evidence/classical_action_wave/checks/classical_action_wave_check.py to Lean core. The value 18/125
and the initial data a(x,0) = 1, φ(x,0) = 0 are not stated in Lean (an abstract derivation ring
cannot evaluate at a point); 18/125 follows from `cs_residual` by arithmetic.

Setting. An arbitrary commutative ring with two derivations `Dt`, `Dx`
(`ClassicalActionWave.Derivation`), and the doubled residual conventions of that module. No
concrete ring is constructed in Lean. In particular `e^{-x²/4σ²}`, `1/(1 + c x t²)` and
`e^{iλtx³/ħ}` enter only through the derivation laws stated as hypotheses; whether a differential
ring over ℚ realizes those laws is the open admissions G-MODEL and G-MODEL2 (see
evidence/least_action/classical_action_counterexamples/admissions.json). The theorems are
conditional on those hypotheses.

Conventions. All divisions are replaced by supplied inverses (`si = σ⁻¹`, `hi = ħ⁻¹`,
`mi = m⁻¹`, `ui = u⁻¹`). The doubled Schrödinger residual is
`ClassicalActionWave.schrodingerResidual`, i.e. twice `iħ∂tψ + (ħ²/2m)∂x²ψ − Vψ`.

Gaussian at rest (`a = G`, `φ = 0`, `V = 0`, `Dx G = -(x/2σ²) G`): both classical equations hold,
and `4 · S[G] = ħ² m⁻¹ σ⁻⁴ (x² − 2σ²) G`, the doubled form of the undoubled residual
`(ħ²/8mσ⁴)(x² − 2σ²)G` recorded in tfq_2622/tfq_2625 (the Python check prints
`a·S/E = (ħ²/4mσ⁴)(x² − 2σ²)G²`). The nonzero theorem needs: ħ, m, σ, G invertible,
`Dx σ⁻¹ = 0`, `Dx x = 1`, the law of G, and `2 ≠ 0` (`Dx σ = 0` follows from the others).

Constant start (`c`, `λ` constants with `2 m c = 3 λ`, `u = 1 + c x t²`, `a = u⁻¹`, `φ = λ t x³`,
`V = −λx³ − 9λ²t²x⁴/(2m)` given as `2V = −2λx³ − 9λ²t²x⁴ m⁻¹`): both classical equations hold and
`S[aE] = 2 ħ² m⁻¹ c² t⁴ u⁻³ E`, the doubled form of the Python closed form `ħ²c²t⁴/(m u³)`.
The nonzero theorem needs: ħ, m, u, E invertible and `48 c² ≠ 0` (the doubled residual forces a
factor 2 that cannot be cancelled without hypotheses on the ring).
-/

namespace ClassicalActionCounterexamples

open ClassicalActionWave

section Basic

variable {R : Type} [Lean.Grind.CommRing R]

/-- A derivation kills `0`. -/
theorem der_zero (D : Derivation R) : D 0 = 0 := by
  have h := D.map_add 0 0
  have h' : (0 : R) + 0 = 0 := by grind
  rw [h'] at h
  grind

/-- A derivation kills `1`. -/
theorem der_one (D : Derivation R) : D 1 = 0 := by
  have h := D.map_mul 1 1
  have h' : (1 : R) * 1 = 1 := by grind
  rw [h'] at h
  grind

/-- A derivation commutes with negation. -/
theorem der_neg (D : Derivation R) (a : R) : D (-a) = -D a := by
  have h := D.map_add a (-a)
  have h' : a + -a = 0 := by grind
  rw [h', der_zero] at h
  grind

/-- A derivation of an inverse pair: `D(u u⁻¹) = 0` gives `u D u⁻¹ = −u⁻¹ D u` after clearing. -/
theorem der_inv (D : Derivation R) (u ui : R) (h : u * ui = 1) :
    D ui = -(ui * ui * D u) := by
  have h1 := D.map_mul u ui
  rw [h, der_one] at h1
  grind

end Basic

section Gaussian

variable {R : Type} [Lean.Grind.CommRing R]

/-- Gaussian at rest: the Hamilton–Jacobi and continuity residuals of `(a = G, φ = 0, V = 0)`
vanish. Only `Dt G = 0` is used. -/
theorem gaussian_classical_equations (Dt Dx : Derivation R) (mi G : R) (hGt : Dt G = 0) :
    hamiltonJacobiResidual Dt Dx mi 0 (0 : R) = 0 ∧ continuityResidual Dt Dx mi G (0 : R) = 0 := by
  constructor
  · simp only [hamiltonJacobiResidual, der_zero]
    grind
  · simp only [continuityResidual, der_zero, Derivation.map_mul, hGt]
    grind

/-- The doubled Schrödinger residual of the Gaussian at rest, cleared of all denominators:
`4 S[G] = ħ² m⁻¹ σ⁻⁴ (x² − 2σ²) G`. Hypothesis `hG` is `2 ∂x G = −(x σ⁻²) G`, i.e.
`∂x G = −(x / 2σ²) G`. -/
theorem gaussian_residual (Dt Dx : Derivation R) (I h mi σ si x G : R)
    (hσ : σ * si = 1) (hsi : Dx si = 0)
    (hx : Dx x = 1) (hGt : Dt G = 0)
    (hG : 2 * Dx G = -(x * si * si) * G) :
    4 * schrodingerResidual Dt Dx I h mi 0 G
      = h * h * mi * si * si * si * si * (x * x - 2 * σ * σ) * G := by
  have hG' : Dx G + Dx G = -(x * si * si) * G := by grind
  have h2 := congrArg Dx hG'
  simp only [Derivation.map_add, Derivation.map_mul] at h2
  have hneg : Dx (-(x * si * si)) = -(si * si) := by
    have := Dx.map_add (-(x * si * si)) (x * si * si)
    have e : -(x * si * si) + x * si * si = 0 := by grind
    rw [e, der_zero] at this
    have h3 := Dx.map_mul (x * si) si
    have h4 := Dx.map_mul x si
    simp only [hx, hsi] at h3 h4
    grind
  have hs : schrodingerResidual Dt Dx I h mi 0 G = h * h * mi * Dx (Dx G) := by
    simp only [schrodingerResidual, hGt]
    grind
  rw [hs]
  have h5 : Dx (Dx G) + Dx (Dx G) = -(si * si) * G - (x * si * si) * Dx G := by
    rw [hneg] at h2
    grind
  grind

/-- The Gaussian residual is not zero when `2 ≠ 0` and `ħ`, `m`, `σ`, `G` are invertible. Route:
the residual vanishing forces `x² = 2σ²`; applying `∂x` twice to that gives `2 = 0`. -/
theorem gaussian_residual_ne_zero (Dt Dx : Derivation R) (I h hi m mi σ si x G Gi : R)
    (hh : h * hi = 1) (hm : m * mi = 1) (hσ : σ * si = 1) (hG1 : G * Gi = 1)
    (hsi : Dx si = 0)
    (hx : Dx x = 1) (hGt : Dt G = 0)
    (hG : 2 * Dx G = -(x * si * si) * G)
    (h2 : (2 : R) ≠ 0) :
    schrodingerResidual Dt Dx I h mi 0 G ≠ 0 := by
  intro hS
  have key := gaussian_residual Dt Dx I h mi σ si x G hσ hsi hx hGt hG
  rw [hS] at key
  have hq : x * x = σ * σ + σ * σ := by
    have e : (x * x - 2 * σ * σ) = (hi * hi * m * σ * σ * σ * σ * Gi) *
        (h * h * mi * si * si * si * si * (x * x - 2 * σ * σ) * G) := by grind
    have z : (4 : R) * 0 = h * h * mi * si * si * si * si * (x * x - 2 * σ * σ) * G := key
    rw [← z] at e
    grind
  have hσx : Dx σ = 0 := by
    have e := congrArg Dx hσ
    simp only [Derivation.map_mul, hsi, der_one] at e
    have e2 : Dx σ = (σ * si) * Dx σ := by grind
    grind
  have d1 := congrArg Dx hq
  simp only [Derivation.map_add, Derivation.map_mul, hx, hσx] at d1
  have d2 := congrArg Dx d1
  simp only [Derivation.map_add, Derivation.map_mul, hx, hσx, der_zero] at d2
  apply h2
  grind

end Gaussian

section ConstantStart

variable {R : Type} [Lean.Grind.CommRing R]

/-- First derivatives of the constant-start data `u = 1 + c x t²`, `a = u⁻¹`, `φ = λ t x³`. -/
theorem cs_derivatives (Dt Dx : Derivation R) (c lam t x u ui : R)
    (hu : u = 1 + c * x * t * t) (hui : u * ui = 1)
    (hct : Dt c = 0) (hcx : Dx c = 0) (hlt : Dt lam = 0) (hlx : Dx lam = 0)
    (htx : Dx t = 0) (htt : Dt t = 1) (hxt : Dt x = 0) (hxx : Dx x = 1) :
    Dt ui = -(ui * ui * (c * x * t + c * x * t)) ∧ Dx ui = -(ui * ui * (c * t * t))
      ∧ Dt (lam * t * x * x * x) = lam * x * x * x
      ∧ Dx (lam * t * x * x * x) = lam * t * x * x + lam * t * x * x + lam * t * x * x
      ∧ Dx (c * t * t) = 0 := by
  have hut : Dt u = c * x * t + c * x * t := by
    rw [hu]
    simp only [Derivation.map_add, Derivation.map_mul, der_one, hct, hxt, htt]
    grind
  have hux : Dx u = c * t * t := by
    rw [hu]
    simp only [Derivation.map_add, Derivation.map_mul, der_one, hcx, hxx, htx]
    grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [der_inv Dt u ui hui, hut]
  · rw [der_inv Dx u ui hui, hux]
  · simp only [Derivation.map_mul, hlt, hxt, htt]
    grind
  · simp only [Derivation.map_mul, hlx, hxx, htx]
    grind
  · simp only [Derivation.map_mul, hcx, htx]
    grind

/-- Constant start: the Hamilton–Jacobi and continuity residuals of
`(a = u⁻¹, φ = λ t x³, V)` vanish, where `2 V = −2 λ x³ − 9 λ² t² x⁴ m⁻¹` and `2 m c = 3 λ`. -/
theorem cs_classical_equations (Dt Dx : Derivation R) (c lam t x u ui m mi V : R)
    (hu : u = 1 + c * x * t * t) (hui : u * ui = 1) (hm : m * mi = 1)
    (hct : Dt c = 0) (hcx : Dx c = 0) (hlt : Dt lam = 0) (hlx : Dx lam = 0)
    (htx : Dx t = 0) (htt : Dt t = 1) (hxt : Dt x = 0) (hxx : Dx x = 1)
    (hc : 2 * m * c = 3 * lam)
    (hV : 2 * V = -(2 * lam * x * x * x) - 9 * lam * lam * t * t * x * x * x * x * mi) :
    hamiltonJacobiResidual Dt Dx mi V (lam * t * x * x * x) = 0
      ∧ continuityResidual Dt Dx mi ui (lam * t * x * x * x) = 0 := by
  obtain ⟨hDt, hDx, hpt, hpx, hcc⟩ :=
    cs_derivatives Dt Dx c lam t x u ui hu hui hct hcx hlt hlx htx htt hxt hxx
  constructor
  · simp only [hamiltonJacobiResidual, hpt, hpx]
    rw [hV]
    grind
  · simp only [continuityResidual, Derivation.map_mul, Derivation.map_add, hDt, hDx, hpx, hlx, htx, hxx]
    have h6 : 6 * lam * mi = 4 * c := by
      calc 6 * lam * mi = 2 * (3 * lam) * mi := by grind
        _ = 2 * (2 * m * c) * mi := by rw [hc]
        _ = 4 * c * (m * mi) := by grind
        _ = 4 * c := by rw [hm]; grind
    clear hV hc hpt hpx hcc hct hcx hlt hlx htx htt hxt hxx hm
    grind

/-- Constant start: the doubled Schrödinger residual of `a E`, `a = u⁻¹`, equals
`2 ħ² m⁻¹ c² t⁴ u⁻³ E` (twice the Python closed form `ħ² c² t⁴ / (m u³)` times `E`). -/
theorem cs_residual (Dt Dx : Derivation R) (I h hi c lam t x u ui m mi V E : R)
    (hI : I * I = -1) (hh : h * hi = 1) (hIx : Dx I = 0) (hhix : Dx hi = 0)
    (hu : u = 1 + c * x * t * t) (hui : u * ui = 1) (hm : m * mi = 1)
    (hct : Dt c = 0) (hcx : Dx c = 0) (hlt : Dt lam = 0) (hlx : Dx lam = 0)
    (htx : Dx t = 0) (htt : Dt t = 1) (hxt : Dt x = 0) (hxx : Dx x = 1)
    (hc : 2 * m * c = 3 * lam)
    (hV : 2 * V = -(2 * lam * x * x * x) - 9 * lam * lam * t * t * x * x * x * x * mi)
    (hEt : Dt E = I * hi * Dt (lam * t * x * x * x) * E)
    (hEx : Dx E = I * hi * Dx (lam * t * x * x * x) * E) :
    schrodingerResidual Dt Dx I h mi V (ui * E)
      = 2 * h * h * mi * c * c * t * t * t * t * ui * ui * ui * E := by
  obtain ⟨hHJ, hC⟩ := cs_classical_equations Dt Dx c lam t x u ui m mi V hu hui hm hct hcx hlt hlx
    htx htt hxt hxx hc hV
  have key := residual_under_classical_equations Dt Dx I h hi mi V ui (lam * t * x * x * x) E
    hI hh hIx hhix hEt hEx hHJ hC
  obtain ⟨hDt, hDx, hpt, hpx, hcc⟩ :=
    cs_derivatives Dt Dx c lam t x u ui hu hui hct hcx hlt hlx htx htt hxt hxx
  have d2 : Dx (Dx ui) = 2 * c * c * t * t * t * t * ui * ui * ui := by
    rw [hDx]
    simp only [Derivation.map_mul, der_neg, hDx, hcc]
    grind
  rw [d2] at key
  clear hV hc hpt hpx hcc hct hcx hlt hlx htx htt hxt hxx hm hDt hDx hHJ hC hEt hEx d2
  generalize schrodingerResidual Dt Dx I h mi V (ui * E) = S at key ⊢
  have e1 : S = u * (ui * S) := by grind
  rw [e1, key]
  grind

/-- The constant-start residual is not zero when `48 c² ≠ 0`, `ħ`, `m` invertible, and the phase
factor `E` is invertible. Route: the residual vanishing gives `2 c² t⁴ = 0` after cancelling
units; four applications of `∂t` give `48 c² = 0`. -/
theorem cs_residual_ne_zero (Dt Dx : Derivation R) (I h hi c lam t x u ui m mi V E Ei : R)
    (hI : I * I = -1) (hh : h * hi = 1) (hIx : Dx I = 0) (hhix : Dx hi = 0)
    (hu : u = 1 + c * x * t * t) (hui : u * ui = 1) (hm : m * mi = 1) (hE1 : E * Ei = 1)
    (hct : Dt c = 0) (hcx : Dx c = 0) (hlt : Dt lam = 0) (hlx : Dx lam = 0)
    (htx : Dx t = 0) (htt : Dt t = 1) (hxt : Dt x = 0) (hxx : Dx x = 1)
    (hc : 2 * m * c = 3 * lam)
    (hV : 2 * V = -(2 * lam * x * x * x) - 9 * lam * lam * t * t * x * x * x * x * mi)
    (hEt : Dt E = I * hi * Dt (lam * t * x * x * x) * E)
    (hEx : Dx E = I * hi * Dx (lam * t * x * x * x) * E)
    (h48 : (48 : R) * c * c ≠ 0) :
    schrodingerResidual Dt Dx I h mi V (ui * E) ≠ 0 := by
  intro hS
  have key := cs_residual Dt Dx I h hi c lam t x u ui m mi V E hI hh hIx hhix hu hui hm hct hcx
    hlt hlx htx htt hxt hxx hc hV hEt hEx
  rw [hS] at key
  have hq : c * c * t * t * t * t + c * c * t * t * t * t = 0 := by
    clear hV hc hEt hEx hu hct hcx hlt hlx htx htt hxt hxx hIx hhix hS hI
    have e : c * c * t * t * t * t + c * c * t * t * t * t
        = (hi * hi * m * u * u * u * Ei) *
          (2 * h * h * mi * c * c * t * t * t * t * ui * ui * ui * E) := by grind
    rw [← key] at e
    grind
  have d1 := congrArg Dt hq
  simp only [Derivation.map_add, Derivation.map_mul, hct, htt, der_zero] at d1
  have d2 := congrArg Dt d1
  simp only [Derivation.map_add, Derivation.map_mul, hct, htt, der_zero, der_one] at d2
  have d3 := congrArg Dt d2
  simp only [Derivation.map_add, Derivation.map_mul, hct, htt, der_zero, der_one] at d3
  have d4 := congrArg Dt d3
  simp only [Derivation.map_add, Derivation.map_mul, hct, htt, der_zero, der_one] at d4
  apply h48
  grind

end ConstantStart

end ClassicalActionCounterexamples
