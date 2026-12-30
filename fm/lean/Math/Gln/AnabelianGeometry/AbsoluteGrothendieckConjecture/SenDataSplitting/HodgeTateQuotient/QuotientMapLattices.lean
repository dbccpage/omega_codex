import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HodgeTateQuotient.QuotientLattice

namespace AbsoluteGrothendieck.W71.HodgeTateQuotient₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem action_matrix_mul_rev {h : ℕ} (act : OpenInertiaAction p h)
    (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (hτ : τ ∈ act.G) :
    Matrix.of (openActionMatrixEntry p act (σ * τ)) = Matrix.of (openActionMatrixEntry p act τ) * Matrix.of (openActionMatrixEntry p act σ) := by
  have hv : ∀ a : Fin h → ℤ_[p], a ᵥ* Matrix.of (openActionMatrixEntry p act (σ * τ)) =
      a ᵥ* (Matrix.of (openActionMatrixEntry p act τ) * Matrix.of (openActionMatrixEntry p act σ)) := by
    intro a
    apply padicIntVecCast_inj
    rw [← Matrix.vecMul_vecMul, padicIntVecCast_vecMul act hint, padicIntVecCast_vecMul act hint, padicIntVecCast_vecMul act hint,
      act.fn_mul hσ hτ]
    rfl
  ext i j
  have := congrFun (hv (Pi.single i 1)) j
  simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using this

theorem exists_equivariant_lattice_quotient_map {R : ℕ} (A : Submodule ℚ_[p] (padicRationalSpace p R)) (act : OpenInertiaAction p R)
    (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p R), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (hst : ∀ σ ∈ act.G, ∀ a ∈ A, act σ a ∈ A) :
    ∃ (h0 : ℕ) (q : padicRationalSpace p R →ₗ[ℚ_[p]] padicRationalSpace p h0) (actB : OpenInertiaAction p h0), actB.G = act.G ∧
      (∀ a : padicRationalSpace p R, (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖q a i‖ ≤ 1) ∧
      (∀ b : padicRationalSpace p h0, (∀ i, ‖b i‖ ≤ 1) → ∃ a, (∀ i, ‖a i‖ ≤ 1) ∧ q a = b) ∧
      (∀ a, q a = 0 ↔ a ∈ A) ∧ (∀ σ a, q (act σ a) = actB σ (q a)) := by
  obtain ⟨h0, κ, hκ, hker⟩ := cl_lat p (saturatedIntegralSubmodule A) (saturatedIntegralSubmodule_sat A)
  have hst' : ∀ σ ∈ act.G, ∀ a ∈ saturatedIntegralSubmodule A, a ᵥ* Matrix.of (openActionMatrixEntry p act σ) ∈ saturatedIntegralSubmodule A := by
    intro σ hσ a ha
    show padicIntVecCast _ ∈ A
    rw [padicIntVecCast_vecMul act hint]
    exact hst σ hσ _ ha
  have h1 : ∀ a : Fin R → ℤ_[p], a ᵥ* Matrix.of (openActionMatrixEntry p act 1) = a := by
    intro a
    apply padicIntVecCast_inj
    rw [padicIntVecCast_vecMul act hint, act.fn_one]
    rfl
  obtain ⟨M, hM1, hMm, hMκ⟩ := cl_mat p act.G (saturatedIntegralSubmodule A) (fun σ => Matrix.of (openActionMatrixEntry p act σ))
    hst' h1 (fun σ hσ τ hτ => action_matrix_mul_rev act hint hσ hτ) κ hκ hker
  let q : padicRationalSpace p R →ₗ[ℚ_[p]] padicRationalSpace p h0 :=
    Matrix.toLin' ((LinearMap.toMatrix' κ).map (PadicInt.Coe.ringHom (p := p)))
  have hq : ∀ a, q (padicIntVecCast a) = padicIntVecCast (κ a) := by
    intro a
    funext i
    have e1 : padicIntVecCast (κ a) i = PadicInt.Coe.ringHom ((LinearMap.toMatrix' κ *ᵥ a) i) := by
      rw [LinearMap.toMatrix'_mulVec]; rfl
    rw [e1, RingHom.map_mulVec]
    rfl
  refine ⟨h0, q, cl_act p act.G act.G_open M hM1 hMm, rfl, ?_, ?_, ?_, ?_⟩
  · intro a ha i
    have e : q a = padicIntVecCast (κ (fun i => (⟨a i, ha i⟩ : ℤ_[p]))) :=
      hq (fun i => (⟨a i, ha i⟩ : ℤ_[p]))
    rw [e]
    exact (κ _ i).2
  · intro b hb
    obtain ⟨a, ha⟩ := hκ (fun i => ⟨b i, hb i⟩)
    exact ⟨padicIntVecCast a, fun i => (a i).2, by rw [hq, ha]; rfl⟩
  · intro v
    obtain ⟨t, w, ht, hw⟩ := exists_smul_eq_padicIntVecCast v
    have e1 : q v = 0 ↔ q (t • v) = 0 := by
      rw [map_smul, smul_eq_zero]; simp [ht]
    rw [e1, hw, hq, padicIntVecCast_eq_zero, hker, ← Submodule.smul_mem_iff A ht, hw]
    exact Iff.rfl
  · intro σ v
    by_cases hσ : σ ∈ act.G
    · obtain ⟨t, w, ht, hw⟩ := exists_smul_eq_padicIntVecCast v
      have key : q (act σ (t • v)) = cl_act p act.G act.G_open M hM1 hMm σ (q (t • v)) := by
        rw [hw, ← padicIntVecCast_vecMul act hint, hq, hq, ← hMκ σ hσ]
        funext i
        exact (cl_act_int (G := act.G) (hG := act.G_open) (h1 := hM1) (hmul := hMm) hσ (κ w) i).symm
      rw [map_smul, map_smul, map_smul, map_smul] at key
      exact smul_right_injective _ ht key
    · rw [OpenInertiaAction.fn_not act hσ, cl_act_out hσ]
      rfl

end

end AbsoluteGrothendieck.W71.HodgeTateQuotient₂
