import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalIntegrals.FunctionalsAsEvaluations

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaRationalSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.LocalIntegralShift

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → St_rat → St_ser → TruncatedOperatorFiniteSum → LevelIffLocalLevel → St_cau → St_pi → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → WhittakerRays.LevelVectorsFiniteDimensional → IntegralOperatorLevel → St_bit → MatrixCoefficientSeriesRational := by
  intro _ hq1 hrat hser hfsum hlevj hcau hpi hcmp _ _ _ _ hmod hmodv hadm1 hiolev hbit k _ _ _ _ v μ _ f φ hCl Ψ hΨ
  obtain ⟨hcf, -, M₁, -, hLev₁⟩ := id hCl
  obtain ⟨Cb, hCb⟩ := hcf.bdd
  have hLv : Lev {v} M₁ φ := fun y g hy => hLev₁ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  have hLj := (hlevj k v f.n M₁ φ).1 hLv
  have ht0 : pv v M₁.val ≠ 0 := (M₁.isUnit.map (pv v)).ne_zero
  obtain ⟨tΨ, htΨ0, htΨ1, hBi⟩ := hbit k v f.n Ψ hΨ
  obtain ⟨Ma, -, hMa⟩ := hmodv k v tΨ htΨ0 htΨ1.le
  obtain ⟨-, M, -, -, hM, hlt'⟩ := hmod k {v} Ma Ma
  have hlt : ‖pv v M.val‖ < 1 := hlt' v (by simp)
  have hΨB : IsCongruenceBiInvariant v (pv v M.val) Ψ := hBi _ ((hM v).1.trans (by rw [hMa]))
  let W : Submodule ℂ (G k f.n → ℂ) :=
    { carrier := LevelPartOfTranslateSpan v M φ
      add_mem' := fun {a b} ha hb => ⟨(spn {v} φ).add_mem ha.1 hb.1, fun y g hy => by show a (g * y) + b (g * y) = a g + b g; rw [ha.2 y g hy, hb.2 y g hy]⟩
      zero_mem' := ⟨(spn {v} φ).zero_mem, fun y g _ => rfl⟩
      smul_mem' := fun c {a} ha => ⟨(spn {v} φ).smul_mem c ha.1, fun y g hy => by show c • a (g * y) = c • a g; rw [ha.2 y g hy]⟩ }
  have hfd : FiniteDimensional ℂ W := by
    have h1 := hadm1 k f φ {v} M hCl
    have h2 : {ψ | ψ ∈ spn {v} φ ∧ Lev (({v} : Finset (Pl k)) : Set (Pl k)) M ψ} = (W : Set (G k f.n → ℂ)) := by
      ext ψ; simp only [Finset.coe_singleton]; rfl
    rw [h2, Submodule.span_eq] at h1
    exact h1
  have hφs : φ ∈ spn {v} φ := Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩
  have hOn : ∀ y : GL (Fin f.n) (v.adicCompletion k), IsTrivialOffPlaces {v} (finitePlaceEmbedding v y) := by
    intro y
    obtain ⟨j1, -, j3⟩ := (hcmp k f.n).jF v y
    exact ⟨j1, fun w hw => j3 w (by simpa using hw)⟩
  have TW : ∀ e : ℤ, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) φ ∈ W := by
    intro e
    refine ⟨?_, (hlevj k v f.n M _).2 (hiolev k v f.n μ (pv v M.val) (G k f.n) (finitePlaceEmbedding v) φ (restrictToDetValuation e Ψ) hlt.le ?_)⟩
    · obtain ⟨m, -, hm⟩ := hfsum k v f.n μ (pv v M₁.val) e ht0 Ψ hΨ
      have : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) φ = ∑ y ∈ m.support, m y • fun g => φ (g * finitePlaceEmbedding v y) := by
        funext g; rw [hm (G k f.n) (finitePlaceEmbedding v) φ hLj g, Finsupp.sum, Finset.sum_apply]; rfl
      rw [this]
      exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (translate_mem_translateSpan {v} φ φ _ (hOn y) hφs)
    · intro κ hκ z
      unfold restrictToDetValuation
      have hd : Valued.v (of (of.symm (κ.val * of z))).det = Valued.v (of z).det := by
        rw [Equiv.apply_symm_apply, Matrix.det_mul, map_mul, valued_det_of_mem_maximalCompact hκ.1, one_mul]
      rw [hd, (hΨB κ hκ z).1]
  obtain ⟨ω, hω, hAu⟩ := hcau k f φ {v} hCl
  obtain ⟨p1, p2, -, -⟩ := matrixCoefficient_one_sesquilinear hpi f.pos ω hω (spn {v} φ) hAu
  let lam : W →ₗ[ℂ] ℂ :=
    { toFun := fun x => TranslatedInnerProduct x.val φ 1
      map_add' := fun x y => p1 _ _ _ x.2.1 y.2.1 hφs
      map_smul' := fun a x => p2 a _ _ x.2.1 hφs }
  obtain ⟨c, hc⟩ := evRep W lam
  have htc : ∀ e, tc v μ Ψ φ e = c.sum fun g a => a * LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) φ g := fun e => hc ⟨_, TW e⟩
  obtain ⟨l, N, a, er, σ, hl, hray, -, hZ⟩ := hrat k v μ f φ hCl Ψ hΨ
  have hq : 0 < q v := by have := (hq1 k).1 v; linarith
  have hX0 : ∀ s : ℂ, qs v s ≠ 0 := fun s => by rw [qsE v hq]; exact Complex.exp_ne_zero _
  set K : ℕ := ∑ r, (a r).natAbs with hK
  have hKa : ∀ r, 0 ≤ a r + K := by
    intro r
    have : (a r).natAbs ≤ K := Finset.single_le_sum (f := fun r => (a r).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  refine ⟨∑ r, Polynomial.C (c.sum fun g a' => a' * er r g) * Polynomial.X ^ (a r + K).toNat, Polynomial.X ^ K * l, ⟨mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hl, max σ (((f.n : ℝ) + 1) / 2), fun s hs => ?_⟩, ?_⟩
  · have h1 : HasSum (fun e : ℤ => qe v f.n s e * tc v μ Ψ φ e) (c.sum fun g a' => a' * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g) := by
      have h2 := hasSum_sum (s := c.support) fun g _ => ((hser k v f.n μ (G k f.n) (finitePlaceEmbedding v) φ (pv v M₁.val) Cb ht0 hLj hCb Ψ hΨ).2 s g (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs))).mul_left (c g)
      have e1 : (fun e : ℤ => ∑ g ∈ c.support, c g * (exp (-(s - (f.n + 1) / 2) * e * Real.log (q v)) * LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) φ g)) = fun e => qe v f.n s e * tc v μ Ψ φ e := by
        funext e
        rw [htc, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        unfold qe; ring
      rw [e1] at h2
      exact h2
    have h3 := h1.mul_left ((Polynomial.X ^ K * l).eval (qs v s))
    suffices e9 : (∑ r, Polynomial.C (c.sum fun g a' => a' * er r g) * Polynomial.X ^ (a r + K).toNat).eval (qs v s) = (Polynomial.X ^ K * l).eval (qs v s) * (c.sum fun g a' => a' * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g) by
      rw [e9]; exact h3
    rw [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have h4 : l.eval (qs v s) * (c.sum fun g a' => a' * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g) = ∑ r, qs v s ^ a r * c.sum fun g a' => a' * er r g := by
      simp only [Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      have := hZ s (lt_of_le_of_lt (le_max_left _ _) hs) g
      calc l.eval (qs v s) * (c g * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g) = c g * (l.eval (qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g) := by ring
        _ = c g * ∑ r, qs v s ^ a r * er r g := by rw [this]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
    rw [mul_assoc, h4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have : qs v s ^ (a r + K).toNat = qs v s ^ K * qs v s ^ a r := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (hKa r), zpow_add₀ (hX0 s), zpow_natCast]; ring
    rw [this]; ring
  · intro α hα hn
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hα)) (hray α hα hn)

end GeneralLinearForms.Proofs₂.LocalZetaRationalSeries
