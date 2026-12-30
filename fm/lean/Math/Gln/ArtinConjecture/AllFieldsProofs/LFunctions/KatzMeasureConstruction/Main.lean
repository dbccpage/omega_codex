import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.Assembly
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.ThetaMeasureInterpolation
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X

theorem adelicGLOneAbs_pos {K : Type} [Field K] [NumberField K] (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : 0 < absA a := by
  refine finprod_induction (fun x : ℝ => 0 < x) one_pos (fun x y hx hy => mul_pos hx hy) (fun w => ?_)
  refine zpow_pos ?_ _
  have h0 : nrm K w ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  exact Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)

theorem gaussThetaIntegrandDetPow_zero {K : Type} [Field K] [NumberField K] {Φ : Finset (K →+* ℂ)} {N : ℕ}
    (t : List (GL (Fin N) K × GL (Fin N) K)) (α : ArtinSoluble.X.Katz.Fra Φ N) :
    gaussThetaIntegrandDetPow t α 0 = ArtinSoluble.X.Katz.gau t α := by
  simp [gaussThetaIntegrandDetPow, gaussS, ArtinSoluble.X.Katz.gau, ArtinSoluble.Z.K.gauss]

theorem Gamma_int (k : ℤ) (hk : 1 ≤ k) :
    Complex.Gamma ((0 : ℂ) + k) = (((k - 1).toNat.factorial : ℕ) : ℂ) := by
  rw [← Complex.Gamma_nat_eq_factorial, zero_add]
  have h : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
  have h' : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
    have := congrArg (fun z : ℤ => (z : ℂ)) h
    simpa using this
  rw [h', sub_add_cancel]

end ArtinAllFieldsLemmas.ThetaMeasureInterpolation

open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X in
theorem ArtinAllFieldsProofs.Z.X.thetaMeasureAssembly_holds : ArtinAllFieldsProofs.Z.X.ThetaMeasureAssembly := by
  unfold ArtinAllFieldsProofs.Z.X.ThetaMeasureAssembly
  intro hMO hpf hFB hTS hC hFV hTI h12 hTG hD hPC p _ ι E _ _ ιE hs K _ _ _ hcoc S hS
  obtain ⟨Uw, U, hU, hUw, hout, A, hA1, hbij, n, u, htop, hunit, hinj, hcl⟩ :=
    hD p ι E ιE hs K S hS
  have hmem : ∀ γ ∈ Subgroup.closure (Set.range u), ArtinGalois.Z.iK K 1 (gl1 γ) ∈ U := fun γ hγ => by
    rw [hcl] at hγ
    exact hγ
  obtain ⟨μ, hμd, hμv⟩ := hFV hTS hTI hC p ι E ιE hs K hcoc S hS U hU A hA1 n u htop
    (fun i => hmem (u i) (Subgroup.subset_closure ⟨i, rfl⟩))
  obtain ⟨hc1, hc2, hc3⟩ := hpf K S
  have hb := hFB p ι E ιE hs K S hS U hU A n u μ hA1 hμd
  obtain ⟨Θ, hΘ⟩ := hMO p (Gal K S) (thetaForm ι (Φ E ιE K) S (P ι E ιE K) U A u μ)
    (fun f hf => (hb f hf).1) (fun f hf => (hb f hf).2)
  obtain ⟨ε, hε⟩ := h12 p ι E ιE hs K n u htop hunit hinj
  refine ⟨Θ, ε, fun χ k hχ hk => ?_⟩
  let Fa : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 → ℂ → ℂ := fun a s => ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
    gaussThetaIntegrandDetPow (pr1 (stdList u π)) (ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K)
      (ArtinSoluble.X.Katz.ft (P ι E ιE K) (hA ι S (P ι E ιE K) U a χ k)) (katzMonomialSymbol E ιE K k)) s
  have hstep : ∀ a ∈ A, Differentiable ℂ (Fa a) ∧ ∀ᶠ s in far, Fa a s =
      ((ε : ℤ) : ℂ) * (∏ σ ∈ Φ E ιE K, Complex.Gamma (s + k σ)) *
        ∑' c : Kˣ ⧸ Subgroup.closure (Set.range u),
          ArtinSoluble.X.Katz.ft (P ι E ιE K) (hA ι S (P ι E ιE K) U a χ k) (ArtinGalois.Z.iK K 1 (gl1 c.out)).val *
            (∏ σ, σ (c.out : K) ^ (-k σ)) * (((|Algebra.norm ℚ (c.out : K)| : ℚ) : ℂ) ^ (-s)) := by
    intro a ha
    obtain ⟨-, hsch, -⟩ := hTS p ι E ιE hs K S hS U hU a (hA1 a ha) χ k hχ hk
    obtain ⟨hsupp, hinv⟩ := hTI p ι E ιE hs K S hS U hU a (hA1 a ha) χ k hχ hk
    exact hε k hk.2 _ hsch hsupp (fun γ hγ => hinv γ (hmem γ hγ))
  let G : ℂ → ℂ := fun s => ∑ a ∈ A, (absA a : ℂ) ^ (-s) * Fa a s
  let F : ℂ → ℂ := fun s =>
    ((ε : ℤ) : ℂ) * G s * ∏ σ ∈ Φ E ιE K, (Complex.Gamma (s + k σ))⁻¹
  refine ⟨F, ?_, ?_, ?_⟩
  · have hG : Differentiable ℂ G := by
      refine Differentiable.fun_sum (fun a ha => ?_)
      refine Differentiable.mul (differentiable_id.neg.const_cpow ?_) (hstep a ha).1
      exact Or.inl (Complex.ofReal_ne_zero.2 (ArtinAllFieldsLemmas.ThetaMeasureInterpolation.adelicGLOneAbs_pos a).ne')
    refine Differentiable.mul (hG.const_mul _) (Differentiable.fun_finsetProd (fun σ _ => ?_))
    exact Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const _)
  · have e1 := (A.eventually_all).2 (fun a ha => (hstep a ha).2)
    have e2 := hTG p ι E ιE hs K S hS Uw U hU hUw hout A hA1 hbij n u hcl χ k hχ hk
    have e3 : ∀ᶠ s : ℂ in far, 0 < s.re := tendsto_comap.eventually (eventually_gt_atTop 0)
    filter_upwards [e1, e2, e3] with s h1 h2 h3
    have hne : ∏ σ ∈ Φ E ιE K, Complex.Gamma (s + k σ) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 (fun σ hσ => Complex.Gamma_ne_zero_of_re_pos ?_)
      have : (1 : ℝ) ≤ (k σ : ℝ) := by exact_mod_cast (hk.2 σ).1 hσ
      simp only [Complex.add_re, Complex.intCast_re]
      linarith
    have hG : G s = ((ε : ℤ) : ℂ) * (∏ σ ∈ Φ E ιE K, Complex.Gamma (s + k σ)) *
        bracket ι E ιE S χ k s := by
      rw [← h2, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [h1 a ha]
      ring
    have hsq : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    show ((ε : ℤ) : ℂ) * G s * ∏ σ ∈ Φ E ιE K, (Complex.Gamma (s + k σ))⁻¹ = _
    rw [hG, Finset.prod_inv_distrib]
    field_simp
    rw [pow_two, hsq, one_mul]
  · rw [hΘ χ hχ, hμv χ k hχ hk, ← hPC p ι E ιE hs K k hk.2]
    have hG0 : G 0 = ∑ a ∈ A, ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
        ArtinSoluble.X.Katz.gau (pr1 (stdList u π)) (ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K)
          (ArtinSoluble.X.Katz.ft (P ι E ιE K) (hA ι S (P ι E ιE K) U a χ k)) (katzMonomialSymbol E ιE K k)) := by
      simp only [G, Fa, neg_zero, Complex.cpow_zero, one_mul,
        ArtinAllFieldsLemmas.ThetaMeasureInterpolation.gaussThetaIntegrandDetPow_zero]
    rw [← hG0]
    have hF0 : F 0 = ((ε : ℤ) : ℂ) * G 0 *
        ∏ σ ∈ Φ E ιE K, ((((k σ - 1).toNat.factorial : ℕ) : ℂ))⁻¹ := by
      refine congrArg (((ε : ℤ) : ℂ) * G 0 * ·) (Finset.prod_congr rfl (fun σ hσ => ?_))
      rw [ArtinAllFieldsLemmas.ThetaMeasureInterpolation.Gamma_int _ ((hk.2 σ).1 hσ)]
    have hp : ∏ σ ∈ Φ E ιE K, (((k σ - 1).toNat.factorial : ℕ) : ℂ_[p]) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun σ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    have hsq : ((ε : ℤ) : ℂ_[p]) * ((ε : ℤ) : ℂ_[p]) = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    rw [hF0]
    simp only [map_mul, map_prod, map_inv₀, map_natCast, map_intCast, Finset.prod_inv_distrib]
    field_simp
    rw [pow_two, hsq, mul_one]
