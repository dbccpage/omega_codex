import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.CoefficientFunctions

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem comp_mem_of_mem_coeffFunctions {X Y ι : Type} {j : ℕ} (ev : X → ι → padicIntMvPowerSeries p h) (Γ : Y → X) (W : Submodule ℂ_[p] (Y → ℂ_[p]))
    (hW : ∀ r I, multiIndexTotalDegree I < j → (fun y => GaussFieldAbelConverse.zc p (coeff I (ev (Γ y) r))) ∈ W) :
    ∀ φ ∈ coeffFunctionSpan j ev, (fun y => φ (Γ y)) ∈ W := by
  have : coeffFunctionSpan j ev ≤ W.comap (LinearMap.funLeft ℂ_[p] ℂ_[p] Γ) := Submodule.span_le.2 (by
    rintro _ ⟨r, I, hI, rfl⟩
    exact hW r I hI)
  exact fun φ hφ => this hφ

abbrev lowOrderFunctionals (p : ℕ) [Fact p.Prime] (h j : ℕ) : Submodule ℂ_[p] (padicIntMvPowerSeries p h → ℂ_[p]) :=
  coeffFunctionSpan j fun (g : padicIntMvPowerSeries p h) (_ : Unit) => g

theorem lowOrderFunctionals_linear {j : ℕ} {φ : padicIntMvPowerSeries p h → ℂ_[p]} (hφ : φ ∈ lowOrderFunctionals p h j) :
    (∀ f g, φ (f + g) = φ f + φ g) ∧ (∀ (a : ℤ_[p]) f, φ (a • f) = GaussFieldAbelConverse.zc p a * φ f) ∧
      ∀ f : padicIntMvPowerSeries p h, (j : ℕ∞) ≤ f.order → φ f = 0 := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨r, I, hI, rfl⟩ := hφ
    refine ⟨fun f g => by simp only [map_add], fun a f => by simp only [map_smul, smul_eq_mul, map_mul],
      fun f hf => ?_⟩
    show GaussFieldAbelConverse.zc p (coeff I f) = 0
    rw [(cycleJet_lo_iff j f).1 hf I hI, map_zero]
  | zero => exact ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ => rfl⟩
  | add f g _ _ hf hg =>
    refine ⟨fun a b => ?_, fun a b => ?_, fun a ha => ?_⟩
    · simp only [Pi.add_apply, hf.1, hg.1]; ring
    · simp only [Pi.add_apply, hf.2.1, hg.2.1]; ring
    · simp only [Pi.add_apply, hf.2.2 a ha, hg.2.2 a ha, add_zero]
  | smul c f _ hf =>
    refine ⟨fun a b => ?_, fun a b => ?_, fun a ha => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hf.1]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, hf.2.1]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, hf.2.2 a ha, mul_zero]

theorem lowOrderFunctionals_eq_zero_of_groupLike {j : ℕ} {φ : padicIntMvPowerSeries p h → ℂ_[p]} (hφ : φ ∈ lowOrderFunctionals p h j) (h0 : ∀ a, φ (th p a) = 0) : φ = 0 := by
  classical
  obtain ⟨h1, h2, h3⟩ := lowOrderFunctionals_linear hφ
  let L : padicIntMvPowerSeries p h →+ ℂ_[p] := AddMonoidHom.mk' φ h1
  have hL : ∀ f, L f = φ f := fun _ => rfl
  have hX : ∀ (g : padicIntMvPowerSeries p h) (i : Fin h), (∀ a, φ (th p a * g) = 0) → ∀ a, φ (th p a * (X i * g)) = 0 := by
    intro g i hg a
    have : th p a * (X i * g) = th p (a + Pi.single i 1) * g - th p a * g := by
      rw [binomialMonomial_add (p := p), (BinomialCharacter.binomialCharacterProperties_holds p h).2.2.1 i]
      ring
    rw [this, ← hL, map_sub, hL, hL, hg, hg, sub_zero]
  have hP : ∀ (g : padicIntMvPowerSeries p h) (i : Fin h) (n : ℕ), (∀ a, φ (th p a * g) = 0) →
      ∀ a, φ (th p a * (X i ^ n * g)) = 0 := by
    intro g i n hg
    induction n with
    | zero => simpa using hg
    | succ n ih => simpa only [pow_succ', mul_assoc] using hX _ i ih
  have hQ : ∀ (J : Fin h →₀ ℕ) (s : Finset (Fin h)) a, φ (th p a * ∏ i ∈ s, X i ^ J i) = 0 := by
    intro J s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert i s hi ih => rw [Finset.prod_insert hi]; exact hP _ i _ ih
  have hM : ∀ J : Fin h →₀ ℕ, φ (monomial J 1) = 0 := by
    intro J
    have := hQ J Finset.univ 0
    rw [(BinomialCharacter.binomialCharacterProperties_holds p h).2.1, one_mul] at this
    simp only [X_pow_eq, prod_monomial, Finset.prod_const_one, Finsupp.univ_sum_single] at this
    exact this
  funext g
  let S := (Finsupp.finite_of_degree_lt (σ := Fin h) j).toFinset
  have h4 := h3 (g - ∑ J ∈ S, coeff J g • monomial J (1 : ℤ_[p])) ((cycleJet_lo_iff j _).2 fun J hJ => by
    have hJS : J ∈ S := (Set.Finite.mem_toFinset _).2 hJ
    simp only [map_sub, map_sum, map_smul]
    rw [Finset.sum_eq_single J (fun J' _ hJ' => by simp [coeff_monomial, hJ'.symm]) (fun hh => absurd hJS hh)]
    simp)
  rw [← hL, map_sub, map_sum] at h4
  simp only [hL, h2, hM, mul_zero, Finset.sum_const_zero, sub_zero] at h4
  exact h4

theorem lowOrderFunctionals_galois_stable {j : ℕ} (act : OpenInertiaAction p h) (σ τ : padicInertiaSubgroup p) :
    ∀ f ∈ lowOrderFunctionals p h j, (fun x => τ • f (openActionSubst p act σ x)) ∈ lowOrderFunctionals p h j := by
  refine smul_comp_mem_coeffFunctions _ τ _ fun _ I hI => ?_
  have := coeff_linear_map_mem_coeffFunctions (fun (g : padicIntMvPowerSeries p h) (_ : Unit) => g) ((galoisSubstLinearMap act σ).comp (LinearMap.proj ()))
    (fun m hm => by
      rw [LinearMap.comp_apply, subL_apply]
      exact le_order_galois_subst act σ (hm ())) I hI
  simpa only [LinearMap.comp_apply, subL_apply, LinearMap.proj_apply] using this

theorem zc_chi_eq_cyclotomicCharPow_one (σ : padicInertiaSubgroup p) : GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p σ) = cyclotomicCharPow p σ 1 := by
  rw [cyclotomicCharPow, zpow_one]
  rfl

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
