import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.SeriesPairing.LinearSubstitution

open Complex Matrix Fintype Metric
noncomputable section
namespace MumfordTateTateForms.LU
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

def iteratedSeriesOfSum (G : MvPowerSeries (τ ⊕ σ) ℂ) : MvPowerSeries σ (MvPowerSeries τ ℂ) :=
  fun d β => G (β.sumElim d)

theorem coeff_coeff_iteratedSeriesOfSum (G : MvPowerSeries (τ ⊕ σ) ℂ) (d : σ →₀ ℕ) (β : τ →₀ ℕ) :
    MvPowerSeries.coeff β (MvPowerSeries.coeff d (iteratedSeriesOfSum G)) = MvPowerSeries.coeff (β.sumElim d) G := rfl

theorem finsupp_sumElim_eq_zero_iff (β : τ →₀ ℕ) (d : σ →₀ ℕ) : β.sumElim d = 0 ↔ β = 0 ∧ d = 0 := by
  constructor
  · intro h
    refine ⟨Finsupp.ext fun k => ?_, Finsupp.ext fun k => ?_⟩
    · simpa [Finsupp.sumElim_apply] using DFunLike.congr_fun h (Sum.inl k)
    · simpa [Finsupp.sumElim_apply] using DFunLike.congr_fun h (Sum.inr k)
  · rintro ⟨rfl, rfl⟩; exact Finsupp.sumElim_zero_zero

theorem iteratedSeriesOfSum_mul (F G : MvPowerSeries (τ ⊕ σ) ℂ) :
    iteratedSeriesOfSum (F * G) = iteratedSeriesOfSum F * iteratedSeriesOfSum G := by
  ext d β
  rw [coeff_coeff_iteratedSeriesOfSum, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum]
  simp_rw [MvPowerSeries.coeff_mul, coeff_coeff_iteratedSeriesOfSum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun x => (x.2.1.sumElim x.1.1, x.2.2.sumElim x.1.2))
    (fun r => (((Finsupp.sumFinsuppEquivProdFinsupp r.1).2, (Finsupp.sumFinsuppEquivProdFinsupp r.2).2),
      ((Finsupp.sumFinsuppEquivProdFinsupp r.1).1, (Finsupp.sumFinsuppEquivProdFinsupp r.2).1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx
    have hp : p1 + p2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp hx).1
    have hq : q1 + q2 = β := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp hx).2
    refine Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_
    show q1.sumElim p1 + q2.sumElim p2 = β.sumElim d
    rw [← Finsupp.sumElim_add, hp, hq]
  · rintro ⟨r1, r2⟩ hr
    have hr' : r1 + r2 = β.sumElim d := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
    refine Finset.mem_product.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_⟩ <;> ext k
    · simpa [Finsupp.sumElim_apply] using DFunLike.congr_fun hr' (Sum.inr k)
    · simpa [Finsupp.sumElim_apply] using DFunLike.congr_fun hr' (Sum.inl k)
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ _
    have e : ∀ (a : τ →₀ ℕ) (b : σ →₀ ℕ), Finsupp.sumFinsuppEquivProdFinsupp (a.sumElim b) = (a, b) :=
      fun a b => Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply (a, b)
    rw [e q1 p1, e q2 p2]
  · rintro ⟨r1, r2⟩ _
    exact Prod.ext (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply r1)
      (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply r2)
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ _
    rfl

theorem iteratedSeriesOfSum_smul (c : ℂ) (G : MvPowerSeries (τ ⊕ σ) ℂ) :
    iteratedSeriesOfSum (c • G) = c • iteratedSeriesOfSum G := rfl

theorem iteratedSeriesOfSum_one : iteratedSeriesOfSum (1 : MvPowerSeries (τ ⊕ σ) ℂ) = 1 := by
  ext d β
  rw [coeff_coeff_iteratedSeriesOfSum, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
  by_cases hd : d = 0 <;> by_cases hb : β = 0 <;> simp [hd, hb, finsupp_sumElim_eq_zero_iff, MvPowerSeries.coeff_one]

theorem sl_ex : ∃ sl : MvPowerSeries (τ ⊕ σ) ℂ →ₐ[ℂ] MvPowerSeries σ (MvPowerSeries τ ℂ),
    ∀ G d β, MvPowerSeries.coeff β (MvPowerSeries.coeff d (sl G)) = MvPowerSeries.coeff (β.sumElim d) G :=
  ⟨{ toFun := iteratedSeriesOfSum
     map_one' := iteratedSeriesOfSum_one
     map_mul' := iteratedSeriesOfSum_mul
     map_zero' := rfl
     map_add' := fun _ _ => rfl
     commutes' := fun c => by
       rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
       exact (iteratedSeriesOfSum_smul c 1).trans (by rw [iteratedSeriesOfSum_one]) }, fun _ _ _ => rfl⟩

def analyticFunctionSubring : Subring ((τ → ℂ) → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' {a b} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) := ha.mul hb
  one_mem' := analyticAt_const
  add_mem' {a b} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) := ha.add hb
  zero_mem' := analyticAt_const
  neg_mem' {a} (ha : AnalyticAt ℂ a 0) := ha.neg

theorem analyticFunctionSubring_analytic (f : analyticFunctionSubring (τ := τ)) : AnalyticAt ℂ (f : (τ → ℂ) → ℂ) 0 := f.2

theorem taylorSeries_const_one₂ : tc (fun _ : τ → ℂ => (1 : ℂ)) = 1 := by
  have h := taylorSeries_mul₄ (F := fun _ : τ → ℂ => (1 : ℂ)) (G := fun _ : τ → ℂ => (1 : ℂ)) analyticAt_const analyticAt_const
  simp only [mul_one] at h
  have hu : IsUnit (tc fun _ : τ → ℂ => (1 : ℂ)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, taylorCoeff_zero₄]
    exact isUnit_one
  exact hu.mul_left_cancel (by rw [mul_one]; exact h.symm)

def taylorSeriesHom : analyticFunctionSubring (τ := τ) →+* MvPowerSeries τ ℂ :=
  RingHom.mk' ⟨⟨fun f => tc f.1, taylorSeries_const_one₂⟩, fun f g => taylorSeries_mul₄ (analyticFunctionSubring_analytic f) (analyticFunctionSubring_analytic g)⟩
    (fun f g => by
      ext d
      show MvPowerSeries.coeff d (tc (↑(f + g) : (τ → ℂ) → ℂ)) = MvPowerSeries.coeff d (tc ↑f + tc ↑g)
      rw [map_add (MvPowerSeries.coeff d)]
      exact coeff_taylorSeries_add (analyticFunctionSubring_analytic f) (analyticFunctionSubring_analytic g) d)

theorem taylorSeriesHom_apply (f : analyticFunctionSubring (τ := τ)) : taylorSeriesHom f = tc f.1 := rfl

def analyticSubringEval (ξ : τ → ℂ) : analyticFunctionSubring (τ := τ) →+* ℂ :=
  (Pi.evalRingHom (fun _ : τ → ℂ => ℂ) ξ).comp (analyticFunctionSubring (τ := τ)).subtype

theorem analyticSubringEval_apply (ξ : τ → ℂ) (f : analyticFunctionSubring (τ := τ)) : analyticSubringEval ξ f = f.1 ξ := rfl

theorem map_transpose_map_C_mulVec_X {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (B : Matrix σ σ R) (i : σ) :
    MvPolynomial.map f ((Bᵀ.map MvPolynomial.C *ᵥ MvPolynomial.X) i) =
      ((B.map f)ᵀ.map MvPolynomial.C *ᵥ MvPolynomial.X) i := by
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem prod_factorial_cast_complex_ne_zero (d : σ →₀ ℕ) : ((∏ i, (d i).factorial : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)

theorem prod_factorial_mul_inv_smul (d : σ →₀ ℕ) (X : MvPowerSeries τ ℂ) :
    ((∏ i, (d i).factorial : ℕ) : MvPowerSeries τ ℂ) * ((((∏ i, (d i).factorial : ℕ) : ℂ)⁻¹) • X) = X := by
  rw [mul_smul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (prod_factorial_cast_complex_ne_zero d), one_smul]


def matrixSubstitutedSeries (A : Matrix σ σ ((τ → ℂ) → ℂ)) (S : MvPowerSeries σ (MvPowerSeries τ ℂ)) :
    MvPowerSeries σ (MvPowerSeries τ ℂ) :=
  fun d => ((∏ i, (d i).factorial : ℕ) : ℂ)⁻¹ • pr (MvPolynomial.aeval ((A.map tc)ᵀ.map MvPolynomial.C *ᵥ MvPolynomial.X)
    (MvPolynomial.monomial d (1 : MvPowerSeries τ ℂ))) S

theorem coeff_eq_inv_smul_seriesPairing_aeval_monomial (A : Matrix σ σ ((τ → ℂ) → ℂ)) (S : MvPowerSeries σ (MvPowerSeries τ ℂ)) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (matrixSubstitutedSeries A S) = ((∏ i, (d i).factorial : ℕ) : ℂ)⁻¹ • pr (MvPolynomial.aeval
      ((A.map tc)ᵀ.map MvPolynomial.C *ᵥ MvPolynomial.X) (MvPolynomial.monomial d (1 : MvPowerSeries τ ℂ))) S := rfl


theorem chg (A : Matrix σ σ ((τ → ℂ) → ℂ)) (hA : ∀ i j, AnalyticAt ℂ (A i j) 0) (S : MvPowerSeries σ (MvPowerSeries τ ℂ)) : ∃ S' : MvPowerSeries σ (MvPowerSeries τ ℂ),
    (∀ P, pr (MvPolynomial.aeval ((A.map tc)ᵀ.map MvPolynomial.C *ᵥ MvPolynomial.X) P) S = pr P S') ∧
    ∀ F : (τ → ℂ) → (σ → ℂ) → ℂ, AnalyticAt ℂ (fun p : (τ → ℂ) × (σ → ℂ) => F p.1 p.2) 0 →
      (∀ d, MvPowerSeries.coeff d S = tc fun ξ => MvPowerSeries.coeff d (tc (F ξ))) →
      ∀ d, MvPowerSeries.coeff d S' = tc fun ξ => MvPowerSeries.coeff d (tc fun z => F ξ (A.map (· ξ) *ᵥ z)) := by
  have hS' := coeff_eq_inv_smul_seriesPairing_aeval_monomial A S
  refine ⟨matrixSubstitutedSeries A S, ?_, ?_⟩
  · intro P
    induction P using MvPolynomial.induction_on' with
    | monomial d c =>
      have hm : MvPolynomial.monomial d c = MvPolynomial.C c * MvPolynomial.monomial d 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hm, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, seriesPairing_C_mul, seriesPairing_C_mul, seriesPairing_monomial, one_mul,
        hS', prod_factorial_mul_inv_smul]
    | add p q hp hq => rw [map_add, seriesPairing_add, seriesPairing_add, hp, hq]
  · intro F hF hS d
    have hT : ∀ e : σ →₀ ℕ, AnalyticAt ℂ (fun ξ => MvPowerSeries.coeff e (tc (F ξ))) 0 := fun e =>
      analyticAt_coeff_taylorSeries_param (H := F) (x := 0) (by rw [Prod.mk_zero_zero]; exact hF) e
    obtain ⟨T, hTd⟩ : ∃ T : MvPowerSeries σ (analyticFunctionSubring (τ := τ)),
        ∀ e, (MvPowerSeries.coeff e T).1 = fun ξ => MvPowerSeries.coeff e (tc (F ξ)) :=
      ⟨fun e => ⟨_, hT e⟩, fun _ => rfl⟩
    obtain ⟨A', hA'⟩ : ∃ A' : Matrix σ σ (analyticFunctionSubring (τ := τ)), ∀ i j, (A' i j).1 = A i j :=
      ⟨fun i j => ⟨A i j, hA i j⟩, fun _ _ => rfl⟩
    obtain ⟨Q, hQd⟩ : ∃ Q : MvPolynomial σ (analyticFunctionSubring (τ := τ)),
        Q = MvPolynomial.aeval (A'ᵀ.map MvPolynomial.C *ᵥ MvPolynomial.X) (MvPolynomial.monomial d (1 : analyticFunctionSubring (τ := τ))) := ⟨_, rfl⟩
    have h1 : tc (pr Q T).1 = pr (MvPolynomial.aeval ((A.map tc)ᵀ.map MvPolynomial.C *ᵥ MvPolynomial.X)
        (MvPolynomial.monomial d (1 : MvPowerSeries τ ℂ))) S := by
      have eA : A'.map taylorSeriesHom = A.map tc := by
        ext i j; rw [Matrix.map_apply, Matrix.map_apply, taylorSeriesHom_apply, hA']
      have eT : MvPowerSeries.map taylorSeriesHom T = S := by
        ext e; rw [MvPowerSeries.coeff_map, taylorSeriesHom_apply, hTd, hS]
      have hQ : MvPolynomial.map taylorSeriesHom Q = MvPolynomial.aeval ((A.map tc)ᵀ.map MvPolynomial.C *ᵥ MvPolynomial.X)
          (MvPolynomial.monomial d (1 : MvPowerSeries τ ℂ)) := by
        rw [hQd, ← eA]
        simp only [MvPolynomial.aeval_monomial, map_one, one_mul, map_finsuppProd, map_pow, map_transpose_map_C_mulVec_X]
      have e1 := map_seriesPairing taylorSeriesHom Q T
      rw [hQ, eT, taylorSeriesHom_apply] at e1
      exact e1
    have hev : ∀ᶠ ξ in nhds (0 : τ → ℂ), AnalyticAt ℂ (F ξ) 0 := by
      have ht : Filter.Tendsto (fun ξ : τ → ℂ => (ξ, (0 : σ → ℂ))) (nhds 0) (nhds 0) := by
        have h := (continuous_id.prodMk continuous_const : Continuous fun ξ : τ → ℂ => (ξ, (0 : σ → ℂ))).tendsto 0
        rw [show (0 : (τ → ℂ) × (σ → ℂ)) = ((0 : τ → ℂ), (0 : σ → ℂ)) from rfl]
        exact h
      filter_upwards [ht.eventually hF.eventually_analyticAt] with ξ hξ
      have := hξ.comp_of_eq (f := fun z : σ → ℂ => (ξ, z)) (analyticAt_const.prod analyticAt_id) rfl
      exact this
    have h2 : (fun ξ => MvPowerSeries.coeff d (tc fun z => F ξ (A.map (· ξ) *ᵥ z))) =ᶠ[nhds 0]
        fun ξ => ((∏ i, (d i).factorial : ℕ) : ℂ)⁻¹ * (pr Q T).1 ξ := by
      filter_upwards [hev] with ξ hξ
      have eA : A'.map (analyticSubringEval ξ) = A.map (· ξ) := by
        ext i j; rw [Matrix.map_apply, Matrix.map_apply, analyticSubringEval_apply, hA']
      have eT : MvPowerSeries.map (analyticSubringEval ξ) T = tc (F ξ) := by
        ext e; rw [MvPowerSeries.coeff_map, analyticSubringEval_apply, hTd]
      have hQ : MvPolynomial.map (analyticSubringEval ξ) Q = MvPolynomial.aeval ((A.map (· ξ))ᵀ.map MvPolynomial.C *ᵥ MvPolynomial.X)
          (MvPolynomial.monomial d (1 : ℂ)) := by
        rw [hQd, ← eA]
        simp only [MvPolynomial.aeval_monomial, map_one, one_mul, map_finsuppProd, map_pow, map_transpose_map_C_mulVec_X]
      have e0 := map_seriesPairing (analyticSubringEval ξ) Q T
      rw [hQ, eT] at e0
      have e2 := e0.trans (seriesPairing_linearSubst _ (A.map (· ξ)) (F ξ) hξ)
      rw [seriesPairing_monomial, analyticSubringEval_apply, one_mul] at e2
      rw [e2, ← mul_assoc, inv_mul_cancel₀ (prod_factorial_cast_complex_ne_zero d), one_mul]
    rw [taylorSeries_congr₂ h2]
    refine MvPowerSeries.ext fun e => ?_
    rw [hS', MvPowerSeries.coeff_smul, coeff_taylorSeries_const_mul, h1]

end MumfordTateTateForms.LU
