import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Sorting.LimitIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SortingReducibleStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.BolIdentity (dd2 adjustedList_getD complexChar_ne_zero)

variable {n : ℕ}

theorem core (k1d : InducedSpaceStability) (lst : ExponentListShiftRules) (flat : St_flat) (hs : JacquetFunctionals.St_hs) (slam : ArchimedeanWhittaker.St_lam) (rd : ExistsSimpleRootTestFunction) (ell : St_ell) (bt : SimpleRootFunctionalBorelLaw) (ellc : SimpleRootFunctionalBounded) (sD : St_D)
    (bol : BolLemma) (ind1 : BorelFunctionalIntertwiningMap) (ind2 : JacquetFunctionalProportional) (LubinTateCoverComparison : St_Dct) (mph : IntertwiningMapHolomorphic) (ND0 : St_ND0) (dsl : HolomorphicFamilyDivisionByParameter) (swf : SimpleRootConstantFormula) (gz1 : ReciprocalGammaFactorSimpleZeros)
    (μ : Measure ℂ) (c : ℂ) (hμ : IsSelfDualMeasure μ) (hc : c ≠ 0) (p q : Fin n) (hpq : p.val + 1 = q.val) (k : ℕ) (hk : 0 < k) (L' L : List CharacterEntry)
    (hB : rB ℂ (L'.getD q 0) - rB ℂ (L'.getD p 0) = k) (hA : 0 < (rA ℂ (L'.getD p 0) - rA ℂ (L'.getD q 0)).re)
    (hsw : ∀ i : Fin n, (adL n p q k L').getD (Equiv.swap p q i) 0 = L.getD i 0) (hR : iR ℂ (L.getD q 0 - L.getD p 0) = 0) : Sub μ n c L' L := by
  intro f' hf'
  have hne : p ≠ q := by intro e; rw [e] at hpq; omega
  have hl : IsLam (n := n) μ c (lam μ c) := slam ℂ μ n c hμ hc
  obtain ⟨ρ, hρ⟩ := rd ℂ μ hμ.1
  set L₁ := adL n p q k L' with hL₁
  set X := L.getD q 0 - L.getD p 0 with hX
  obtain ⟨ℓD, hD⟩ := (sD n p q k).1
  have cD : Ctk (NormalisedPrincipalSeries L') ℓD := ((sD n p q k).2 ℓD hD).1 L'
  have bD : IsBorelEquivariantFunctional L₁ (NormalisedPrincipalSeries L') ℓD := bol n p q k L' ℓD hpq hk hB hD
  have hF : functionalRightTranslate ℓD f' ∈ NormalisedPrincipalSeries L₁ := (ind1 ℂ n L' L₁ ℓD cD bD f' hf').1
  obtain ⟨aD, haD⟩ := ind2 ℂ μ n c L' L₁ ℓD hμ hc cD bD
  have aD0 : aD ≠ 0 := LubinTateCoverComparison μ n c p q k L' ℓD aD hμ hc hpq hk hB hl hD (fun f hf => (haD f hf).1)
  obtain ⟨Fs, hFs, hF0, hFI, _⟩ := flat ℂ n L₁ (Pi.single p 1) _ hF
  have hell : ∀ s : ℂ, ∃ ℓ, IsSimpleRootFunctional μ p q ρ ((parameterCoordinateLine L₁ p s).getD p 0 - (parameterCoordinateLine L₁ p s).getD q 0) ℓ := fun s => ell ℂ μ n c p q ρ _ hμ hpq hρ
  choose ℓ hℓ using hell
  have bs : ∀ s, IsBorelEquivariantFunctional (swL n p q (parameterCoordinateLine L₁ p s)) (NormalisedPrincipalSeries (parameterCoordinateLine L₁ p s)) (ℓ s) := fun s => bt ℂ μ n c p q ρ hμ hpq hρ _ _ (hℓ s)
  have cs : ∀ s, Ctk (NormalisedPrincipalSeries (parameterCoordinateLine L₁ p s)) (ℓ s) := fun s => Ctk_II_of_isEl ellc c hμ hpq hρ _ _ (hℓ s)
  have hHS : HS fun s => functionalRightTranslate (ℓ s) (Fs s) := mph ℂ μ n c p q ρ hμ hpq hρ L₁ Fs ℓ hFs hFI hℓ
  have hHI : ∀ s, functionalRightTranslate (ℓ s) (Fs s) ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L (s • (Pi.single q 1 : Fin n → ℂ))) := fun s => by
    rw [← inducedSpace_congr lst (k1 lst hne hsw s)]
    exact (ind1 ℂ n _ _ (ℓ s) (cs s) (bs s) _ (hFI s)).1
  have hH0 : functionalRightTranslate (ℓ 0) (Fs 0) = 0 := by
    rw [hF0]
    refine ND0 μ n c p q ρ k L' ℓD (ℓ 0) hμ hpq hρ hk hB hA hD ?_ f' hf'
    have := hℓ 0
    rw [parameterCoordinateLine, shl_zero_smul_getD lst, shl_zero_smul_getD lst] at this
    exact this
  obtain ⟨G, hGS, hGI, hHG⟩ := dsl ℂ n L (Pi.single q 1) _ hHS hHI hH0
  have ha : ∀ s : ℂ, ∃ a : ℂ, ∀ f ∈ NormalisedPrincipalSeries (parameterCoordinateLine L₁ p s), lam μ c (swL n p q (parameterCoordinateLine L₁ p s)) (functionalRightTranslate (ℓ s) f) = a * lam μ c (parameterCoordinateLine L₁ p s) f ∧
      Wf μ c (swL n p q (parameterCoordinateLine L₁ p s)) (functionalRightTranslate (ℓ s) f) = a • Wf μ c (parameterCoordinateLine L₁ p s) f := fun s => ind2 ℂ μ n c _ _ (ℓ s) hμ hc (cs s) (bs s)
  choose a ha using ha
  obtain ⟨e, ε, hε, hsf⟩ := swf ℂ μ n c p q ρ hμ hc hpq hρ L₁
  have hfst : ∀ (s : ℂ) (j : ℕ), ((parameterCoordinateLine L₁ p s).getD j 0).1 = (L₁.getD j 0).1 := by
    intro s j
    by_cases hj : j < n
    · have := shiftExponents_getD lst L₁ (s • (Pi.single p 1 : Fin n → ℂ)) ⟨j, hj⟩
      simp only at this
      rw [parameterCoordinateLine, this]
    · rw [List.getD_eq_default _ _ (by simp [parameterCoordinateLine, auxiliaryItem₄]; omega), List.getD_eq_default _ _ (by simp [hL₁, adL]; omega)]
  have hae : ∀ s, a s = ε * ArchimedeanWhittaker.ch (-X.1, 1 - (X.2 + s)) e * iR ℂ (X.1, X.2 + s) := by
    intro s
    have := hsf (parameterCoordinateLine L₁ p s) (ℓ s) (a s) (hfst s) (hℓ s) (fun f hf => (ha s f hf).1)
    rw [chi_eq lst hne hsw s] at this
    exact this
  have hr0 : iR ℂ (X.1, X.2 + 0) = 0 := by rw [add_zero]; exact hR
  have hr' : deriv (fun s => iR ℂ (X.1, X.2 + s)) 0 ≠ 0 := gz1 X.1 X.2 hR
  have hEc : Continuous fun s : ℂ => ε * ArchimedeanWhittaker.ch (-X.1, 1 - (X.2 + s)) e := by
    show Continuous fun s : ℂ => ε * ((cc (e : ℂ) / ‖(e : ℂ)‖) ^ (-X.1) * exp ((1 - (X.2 + s)) * Real.log (md (e : ℂ))))
    fun_prop
  have key : ∀ g : GL (Fin n) ℂ, lam μ c (auxiliaryItem₄ L ((0 : ℂ) • (Pi.single q 1 : Fin n → ℂ))) (fun x => G 0 (x * g)) =
      ε * ArchimedeanWhittaker.ch (-X.1, 1 - (X.2 + 0)) e * deriv (fun s => iR ℂ (X.1, X.2 + s)) 0 * lam μ c (auxiliaryItem₄ L₁ ((0 : ℂ) • (Pi.single p 1 : Fin n → ℂ))) (fun x => Fs 0 (x * g)) := by
    intro g
    refine lim_id (fun s => lam μ c (auxiliaryItem₄ L (s • (Pi.single q 1 : Fin n → ℂ))) (fun x => G s (x * g)))
      (fun s => lam μ c (auxiliaryItem₄ L₁ (s • (Pi.single p 1 : Fin n → ℂ))) (fun x => Fs s (x * g))) _ (fun s => iR ℂ (X.1, X.2 + s)) ?_ ?_ hEc hr0 hr' ?_
    · exact (hl.hol L _ _ ((hs ℂ n G G (fun _ => 0) hGS hGS (differentiable_const _)).2.2.2.1 g).1
        (fun s => (k1d ℂ n _ _ _ (hGI s) (hGI s)).2.2.2.2 g)).continuous
    · exact (hl.hol L₁ _ _ ((hs ℂ n Fs Fs (fun _ => 0) hFs hFs (differentiable_const _)).2.2.2.1 g).1
        (fun s => (k1d ℂ n _ _ _ (hFI s) (hFI s)).2.2.2.2 g)).continuous
    · intro s
      have h1 := congrFun (ha s (Fs s) (hFI s)).2 g
      have h2 : Wf μ c (swL n p q (parameterCoordinateLine L₁ p s)) (functionalRightTranslate (ℓ s) (Fs s)) g = s * lam μ c (auxiliaryItem₄ L (s • (Pi.single q 1 : Fin n → ℂ))) (fun x => G s (x * g)) := by
        unfold Wf
        rw [lam_congr hl (k1 lst hne hsw s)]
        have : (fun x => functionalRightTranslate (ℓ s) (Fs s) (x * g)) = s • (fun x => G s (x * g)) := by
          funext x
          exact congrFun (hHG s) (x * g)
        rw [this, map_smul, smul_eq_mul]
      rw [h2] at h1
      beta_reduce
      rw [h1, Pi.smul_apply, smul_eq_mul, hae s]
      rfl
  have hκ : ε * ArchimedeanWhittaker.ch (-X.1, 1 - (X.2 + 0)) e * deriv (fun s => iR ℂ (X.1, X.2 + s)) 0 * aD ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hε (complexChar_ne_zero _ _)) hr') aD0
  set κ := ε * ArchimedeanWhittaker.ch (-X.1, 1 - (X.2 + 0)) e * deriv (fun s => iR ℂ (X.1, X.2 + s)) 0 * aD with hκd
  have hG0 : G 0 ∈ NormalisedPrincipalSeries L := by
    rw [← inducedSpace_congr lst (shl_zero_smul_getD lst L (Pi.single q 1))]; exact hGI 0
  refine ⟨κ⁻¹ • G 0, ?_, ?_⟩
  · have := (k1d ℂ n L (G 0) (G 0) hG0 hG0).1 (κ⁻¹ - 1)
    rwa [sub_smul, one_smul, sub_add_cancel] at this
  · funext g
    have h3 : Wf μ c L (κ⁻¹ • G 0) g = κ⁻¹ * lam μ c (auxiliaryItem₄ L ((0 : ℂ) • (Pi.single q 1 : Fin n → ℂ))) (fun x => G 0 (x * g)) := by
      unfold Wf
      rw [lam_congr hl (shl_zero_smul_getD lst L (Pi.single q 1))]
      have : (fun x => (κ⁻¹ • G 0) (x * g)) = κ⁻¹ • (fun x => G 0 (x * g)) := rfl
      rw [this, map_smul, smul_eq_mul]
    have h4 : lam μ c (auxiliaryItem₄ L₁ ((0 : ℂ) • (Pi.single p 1 : Fin n → ℂ))) (fun x => Fs 0 (x * g)) = aD * Wf μ c L' f' g := by
      rw [lam_congr hl (shl_zero_smul_getD lst L₁ (Pi.single p 1)), hF0]
      exact congrFun (haD f' hf').2 g
    rw [h3, key g, h4]
    field_simp
    rw [hκd]; ring

end GeneralLinearForms.Proofs₂.SortingReducibleStep
