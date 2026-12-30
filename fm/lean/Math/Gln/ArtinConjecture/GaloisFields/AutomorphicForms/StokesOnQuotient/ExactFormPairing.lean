import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.ExactWedgeClosed
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z ArtinGaloisProofs.WedgeExtDeriv

theorem gw_comp_invariant_of_equivariant {E V W F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : V →L[ℝ] W →L[ℝ] F) {p r : ℕ} (a a' : E [⋀^Fin p]→L[ℝ] V) (c c' : E [⋀^Fin r]→L[ℝ] W)
    (T : E → E) (Ma : V → V) (Mc : W → W) (hB : ∀ s t, B (Ma s) (Mc t) = B s t)
    (ha : ∀ u, a' (fun i => T (u i)) = Ma (a u)) (hc : ∀ u, c' (fun i => T (u i)) = Mc (c u))
    (w : Fin (p + r) → E) : ArtinGalois.StokesWedgeAlexanderWhitney.gw B a' c' (fun i => T (w i)) = ArtinGalois.StokesWedgeAlexanderWhitney.gw B a c w := by
  simp only [ArtinGalois.StokesWedgeAlexanderWhitney.gw, ha, hc, hB]

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem top_zero_right (x : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) : X.top x α 0 = 0 := by
  simp [Setup.top]

theorem top_zero_left (x : X.H) (γ : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) : X.top x 0 γ = 0 := by
  simp [Setup.top]

theorem integral_top_closed_exact_eq_zero (hDiv : ArtinGalois.QuotientStokesForms.QuotientStokesVanishing) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (D : Set X.Z)
    (hD : X.IsStrictFundamentalDomain D) (η' : X.ValuedDifferentialForm X.q') (h' : X.Closed true η') (A : X.ValuedDifferentialForm X.q) (hE : X.Exact false A) :
    ∫ z in D, (ρ (Real.log (X.m z)) : ℂ) * X.top z.1 (η' z.1 z.2.out) (A z.1 z.2.out) ∂X.μ = 0 := by
  by_cases hq : X.q = 0
  · rw [setIntegral_congr_fun hD.1 (g := fun _ => (0 : ℂ)) fun z hz => by
      simp only
      rw [hE.1 hq z.1 (hD.2.1 z hz) z.2.out, top_zero_right, mul_zero]]
    simp
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = X.q := ⟨X.q - 1, by omega⟩
  obtain ⟨β, hβ, hAβ⟩ := hE.2 m hm
  have ex : ∀ a : FiniteAdelicGeneralLinear₂ K N, ∃ om : X.H → X.H [⋀^Fin (X.q' + m)]→L[ℝ] ℂ, ContDiffOn ℝ ∞ om X.cone ∧
      (∀ x w, om x w = ArtinGalois.StokesWedgeAlexanderWhitney.gw (Bd X) (η' x a) (β x a) w) ∧
      ∀ x ∈ X.cone, ∀ w : Fin (X.q' + m + 1) → X.H, extDeriv om x w =
        ArtinGalois.StokesWedgeAlexanderWhitney.gw (Bd X) (extDeriv (η' · a) x) (β x a) (w ∘ Fin.cast (Nat.add_right_comm X.q' 1 m)) +
        ((-1 : ℝ) ^ X.q') • ArtinGalois.StokesWedgeAlexanderWhitney.gw (Bd X) (η' x a) (extDeriv (β · a) x) (w ∘ Fin.cast (Nat.add_assoc X.q' m 1).symm) :=
    fun a => ArtinGalois.StokesWedgeAlexanderWhitney.wedgeLeibnizRule_holds X.H (X.δ → ℂ) (X.δ → ℂ) ℂ (Bd X) X.q' m X.cone (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (η' · a) (β · a)
      (h'.smooth a) (hβ.smooth a)
  choose Om hOs hOv hOd using ex
  let o : Fin (1 + (X.q' + m) + 1) ≃ X.ι := (finCongr (Nat.add_assoc 1 (X.q' + m) 1)).trans ((closedWedgeExactSlotEquiv X hm).trans X.b₀)
  have hS := stokes_gen X hDiv hρ hρc D hD o (fun x a => Om a x) (fun a => hOs a) ?_ ?_ ?_
  · have e : ∀ z ∈ D, ArtinGalois.StokesWedgeAlexanderWhitney.gw ComplexMulPairing (om1 X ρ z.2.out z.1) (extDeriv (fun x => Om z.2.out x) z.1)
        (fun i => X.e (o (Fin.cast (Nat.add_assoc 1 (X.q' + m) 1).symm i))) =
        (-1) ^ X.q' * ((ρ (Real.log (X.m z)) : ℂ) * X.top z.1 (η' z.1 z.2.out) (A z.1 z.2.out)) := by
      intro z hz
      have hz1 : z.1 ∈ X.cone := hD.2.1 z hz
      have hv : (fun i => X.e (o (Fin.cast (Nat.add_assoc 1 (X.q' + m) 1).symm i))) = fun i => X.e (X.b₀ (closedWedgeExactSlotEquiv X hm i)) := by
        funext i
        simp [o]
      rw [hv, wedge_eq_neg_one_pow_mul_top X z.1 hm (ρ (Real.log (X.m z)) : ℂ) (om1 X ρ z.2.out z.1)
        (fun u => weightedDlogForm_apply X hρ.continuous z.2.out hz1 u) (η' z.1 z.2.out) (extDeriv (β · z.2.out) z.1)
        (extDeriv (fun x => Om z.2.out x) z.1) ?_ (A z.1 z.2.out) (fun v => hAβ z.1 hz1 z.2.out v)]
      · ring
      · intro v
        rw [hOd _ _ hz1, h'.closed _ _ hz1, wedge_zero_left, zero_add]
    rw [setIntegral_congr_fun hD.1 e, integral_const_mul] at hS
    exact (mul_eq_zero.1 hS).resolve_left (pow_ne_zero _ (by norm_num))
  · intro g x hx a v
    simp only [hOv]
    exact gw_comp_invariant_of_equivariant (Bd X) _ _ _ _ (X.act g) (X.ρ true g *ᵥ ·) (X.ρ false g *ᵥ ·) (fun s t => rho_dot X g s t)
      (fun u => h'.eqv g x hx a u) (fun u => hβ.eqv g x hx a u) v
  · intro u hu x hx a
    ext w
    simp only [hOv, h'.lev u hu x hx a, hβ.lev u hu x hx a]
  · obtain ⟨C, A0, h1, h2, h3⟩ := h'.cpt
    refine ⟨C, A0, h1, h2, fun x hx a hne => h3 x hx a fun h0 => hne ?_⟩
    ext w
    simp only [hOv, h0, wedge_zero_left]
    rfl

theorem integral_top_exact_closed_eq_zero (hDiv : ArtinGalois.QuotientStokesForms.QuotientStokesVanishing) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (D : Set X.Z)
    (hD : X.IsStrictFundamentalDomain D) (η : X.ValuedDifferentialForm X.q) (h : X.Closed false η) (A : X.ValuedDifferentialForm X.q') (hE : X.Exact true A) :
    ∫ z in D, (ρ (Real.log (X.m z)) : ℂ) * X.top z.1 (A z.1 z.2.out) (η z.1 z.2.out) ∂X.μ = 0 := by
  by_cases hq : X.q' = 0
  · rw [setIntegral_congr_fun hD.1 (g := fun _ => (0 : ℂ)) fun z hz => by
      simp only
      rw [hE.1 hq z.1 (hD.2.1 z hz) z.2.out, top_zero_left, mul_zero]]
    simp
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = X.q' := ⟨X.q' - 1, by omega⟩
  obtain ⟨β, hβ, hAβ⟩ := hE.2 m hm
  have ex : ∀ a : FiniteAdelicGeneralLinear₂ K N, ∃ om : X.H → X.H [⋀^Fin (m + X.q)]→L[ℝ] ℂ, ContDiffOn ℝ ∞ om X.cone ∧
      (∀ x w, om x w = ArtinGalois.StokesWedgeAlexanderWhitney.gw (Bd X) (β x a) (η x a) w) ∧
      ∀ x ∈ X.cone, ∀ w : Fin (m + X.q + 1) → X.H, extDeriv om x w =
        ArtinGalois.StokesWedgeAlexanderWhitney.gw (Bd X) (extDeriv (β · a) x) (η x a) (w ∘ Fin.cast (Nat.add_right_comm m 1 X.q)) +
        ((-1 : ℝ) ^ m) • ArtinGalois.StokesWedgeAlexanderWhitney.gw (Bd X) (β x a) (extDeriv (η · a) x) (w ∘ Fin.cast (Nat.add_assoc m X.q 1).symm) :=
    fun a => ArtinGalois.StokesWedgeAlexanderWhitney.wedgeLeibnizRule_holds X.H (X.δ → ℂ) (X.δ → ℂ) ℂ (Bd X) m X.q X.cone (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (β · a) (η · a)
      (hβ.smooth a) (h.smooth a)
  choose Om hOs hOv hOd using ex
  let o : Fin (1 + (m + X.q) + 1) ≃ X.ι := (finCongr (Nat.add_assoc 1 (m + X.q) 1)).trans ((exactWedgeClosedSlotEquiv X hm).trans X.b₀)
  have hS := stokes_gen X hDiv hρ hρc D hD o (fun x a => Om a x) (fun a => hOs a) ?_ ?_ ?_
  · have e : ∀ z ∈ D, ArtinGalois.StokesWedgeAlexanderWhitney.gw ComplexMulPairing (om1 X ρ z.2.out z.1) (extDeriv (fun x => Om z.2.out x) z.1)
        (fun i => X.e (o (Fin.cast (Nat.add_assoc 1 (m + X.q) 1).symm i))) =
        (ρ (Real.log (X.m z)) : ℂ) * X.top z.1 (A z.1 z.2.out) (η z.1 z.2.out) := by
      intro z hz
      have hz1 : z.1 ∈ X.cone := hD.2.1 z hz
      have hv : (fun i => X.e (o (Fin.cast (Nat.add_assoc 1 (m + X.q) 1).symm i))) = fun i => X.e (X.b₀ (exactWedgeClosedSlotEquiv X hm i)) := by
        funext i
        simp [o]
      rw [hv, wedge_eq_mul_top X z.1 hm (ρ (Real.log (X.m z)) : ℂ) (om1 X ρ z.2.out z.1)
        (fun u => weightedDlogForm_apply X hρ.continuous z.2.out hz1 u) (extDeriv (β · z.2.out) z.1) (η z.1 z.2.out)
        (extDeriv (fun x => Om z.2.out x) z.1) ?_ (A z.1 z.2.out) (fun v => hAβ z.1 hz1 z.2.out v)]
      intro v
      rw [hOd _ _ hz1, h.closed _ _ hz1, wedge_zero_right₂, smul_zero, add_zero]
    rw [setIntegral_congr_fun hD.1 e] at hS
    exact hS
  · intro g x hx a v
    simp only [hOv]
    exact gw_comp_invariant_of_equivariant (Bd X) _ _ _ _ (X.act g) (X.ρ true g *ᵥ ·) (X.ρ false g *ᵥ ·) (fun s t => rho_dot X g s t)
      (fun u => hβ.eqv g x hx a u) (fun u => h.eqv g x hx a u) v
  · intro u hu x hx a
    ext w
    simp only [hOv, h.lev u hu x hx a, hβ.lev u hu x hx a]
  · obtain ⟨C, A0, h1, h2, h3⟩ := h.cpt
    refine ⟨C, A0, h1, h2, fun x hx a hne => h3 x hx a fun h0 => hne ?_⟩
    ext w
    simp only [hOv, h0, wedge_zero_right₂]
    rfl

end

theorem compact_support_stokes_of_divergence (hDiv : ArtinGalois.QuotientStokesForms.QuotientStokesVanishing) : Cpt := by
  intro _ _ _ K _ _ N X D η' η hD h' h ρ hρ hρc
  exact ⟨fun A _ hE => integral_top_closed_exact_eq_zero X hDiv hρ hρc D hD η' h' A hE, fun A _ hE => integral_top_exact_closed_eq_zero X hDiv hρ hρc D hD η h A hE⟩

end ArtinGaloisProofs.SlabStokes
