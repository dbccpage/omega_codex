import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.MatrixCoefficientLinearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleOrderIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.LocalZetaRootMultiplicities

theorem continuousAt_conj_eval_reflected (p : ℂ[X]) (q : ℝ) (hq : 0 < q) (x : ℂ) (hx : x ≠ 0) : ContinuousAt (fun X : ℂ => conj (p.eval (conj (1 / ((q : ℂ) * X))))) x := by
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have cY : ContinuousAt (fun X : ℂ => conj (1 / ((q : ℂ) * X))) x :=
    Complex.continuous_conj.continuousAt.comp (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_ne_zero hqc hx))
  exact Complex.continuous_conj.continuousAt.comp (p.continuous.continuousAt.comp cY)

theorem rootMultiplicity_add_le_of_mul_eq (P Q P' Q' Pg Qg : ℂ[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) (hPg : Pg ≠ 0) (hQg : Qg ≠ 0) (C : ℂ) (hC : C ≠ 0) (q : ℝ) (hq : 0 < q) (x : ℂ) (hx : x ≠ 0)
    (hQ' : Q'.eval (conj (1 / (q * x))) ≠ 0)
    (h : ∀ X : ℂ, X ≠ 0 → C * P.eval X * Qg.eval X * conj (Q'.eval (conj (1 / (q * X)))) = Pg.eval X * Q.eval X * conj (P'.eval (conj (1 / (q * X))))) :
    Pg.rootMultiplicity x + Q.rootMultiplicity x ≤ P.rootMultiplicity x + Qg.rootMultiplicity x := by
  obtain ⟨P₁, hP₁, eP₁⟩ := fac P hP x
  obtain ⟨Q₁, -, eQ₁⟩ := fac Q hQ x
  obtain ⟨Pg₁, -, ePg₁⟩ := fac Pg hPg x
  obtain ⟨Qg₁, hQg₁, eQg₁⟩ := fac Qg hQg x
  refine ordLe (G₁ := fun X => C * P₁.eval X * Qg₁.eval X * conj (Q'.eval (conj (1 / (q * X))))) (G₂ := fun X => Pg₁.eval X * Q₁.eval X * conj (P'.eval (conj (1 / (q * X))))) (X₀ := x)
    (((continuousAt_const.mul P₁.continuous.continuousAt).mul Qg₁.continuous.continuousAt).mul (continuousAt_conj_eval_reflected Q' q hq x hx))
    ((Pg₁.continuous.continuousAt.mul Q₁.continuous.continuousAt).mul (continuousAt_conj_eval_reflected P' q hq x hx))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hC hP₁) hQg₁) (by simpa using hQ')) _ _ ?_
  have h0 : ∀ᶠ X in 𝓝[≠] x, X ≠ 0 := (continuousAt_id.eventually_ne hx).filter_mono nhdsWithin_le_nhds
  filter_upwards [h0] with X hX
  have := h X hX
  rw [eP₁ X, eQ₁ X, ePg₁ X, eQg₁ X] at this
  simp only [pow_add]
  linear_combination this

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → WhittakerRays.LevelVectorsFiniteDimensional → WhittakerRays.St_half → LocalZetaFunction.St_gs1 → LocalZetaFunction.EigenvaluesScalarOnClass → SeriesQuotientWithOrders → LocalTransformsPreserveTestFunctions → St_chr → MatrixCoefficientSeriesRational → ClassClosedUnderSpan → St_cau → St_pi → TruncatedOperatorFiniteSum → IntegralOperatorLevel → LevelIffLocalLevel → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable →
    St_mod → ModulusWithGivenComponent → TranslatesPreserveClass → St_shift → St_bit → CongruenceIndicatorIsTestFunction → EigenformClassNonempty → CoefficientSeriesRational → St_ser → LaurentSeriesPoleClearing → St_o2q := by
  intro _ hq1 _ hhalf _ _ hgso hloc2 hchr hras _ hcau hpi hfsum _ hlevj hcmp _ _ _ _ _ _ hemS hshift _ _ _ _ hser hlau k _ _ _ _ v μ _ f o A c M φ C hg hG hA hCl hLev hSmp hlt hC hL Ψ hΨ hΨB ψ hψ
  by_cases hψ0 : ψ = 0
  · subst hψ0; exact ⟨0, fun e _ => by simp [TranslatedInnerProduct, per]⟩
  obtain ⟨hClψ, -, -, -⟩ := hemS k v f φ ψ M hCl hLev hSmp hψ hψ0
  have ht0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  obtain ⟨ρ, hρ⟩ := hchr k v
  have hT := (hloc2 k v f.n μ (pv v M.val) ρ hρ ht0 hlt).1
  obtain ⟨P, Q, hR, hQr⟩ := hras k v μ f ψ hClψ Ψ hΨ
  obtain ⟨P', Q', hR', hQ'r⟩ := hras k v μ f ψ hClψ (ConjTransposeFourierTransform v μ Ψ) (hT Ψ hΨ).2.1
  obtain ⟨Pg, Qg, σ, hPg, hQg, ho, hS⟩ := hgso k v μ f o c ψ hClψ hg hG
  have H := hL ψ hψ Ψ hΨ hΨB P Q P' Q' Pg Qg hR hR' ⟨hQg, σ, hS⟩
  have hLj : HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val) ψ := (hlevj k v f.n M ψ).1 hψ.2
  obtain ⟨hcf, -, -⟩ := id hClψ
  obtain ⟨Cb, hCb⟩ := hcf.bdd
  obtain ⟨e₀, he₀⟩ := (hser k v f.n μ (G k f.n) (finitePlaceEmbedding v) ψ (pv v M.val) Cb ht0 hLj hCb Ψ hΨ).1
  have htc0 : ∀ e < e₀, tc v μ Ψ ψ e = 0 := by
    intro e he; unfold tc; rw [he₀ e he, io0, pairing_zero_left₂]
  have hq2 : 2 ≤ q v := (hq1 k).1 v
  have hq : 0 < q v := by linarith
  have hqc : (q v : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hLq : 0 < Real.log (q v) := Real.log_pos (by linarith)
  have hex : ∃ Ps Qs : ℂ[X], Rep v f.n (tc v μ Ψ ψ) Ps Qs ∧ ∀ x : ℂ, x ≠ 0 → Qs.rootMultiplicity x ≤ (eulerPolynomial₃ A).rootMultiplicity x + Ps.rootMultiplicity x := by
    by_cases hP : P = 0
    · subst hP
      obtain ⟨σ₂, h2⟩ := hshift k v f.n _ _ _ 1 hR (by simp)
      obtain ⟨hQ0, σ₁, h1⟩ := id hR
      refine ⟨0, 1, ⟨one_ne_zero, max σ₁ σ₂, fun s hs => ?_⟩, fun x _ => by rw [Polynomial.rootMultiplicity_eq_zero (p := (1 : ℂ[X])) (by simp)]; exact Nat.zero_le _⟩
      have a1 := h1 s (lt_of_le_of_lt (le_max_left _ _) hs)
      have a2 := (h2 s (lt_of_le_of_lt (le_max_right _ _) hs)).1
      rw [one_mul] at a2
      have a3 := a1.mul_left (Q.eval (qs v s))⁻¹
      have e1 : (fun e : ℤ => (Q.eval (qs v s))⁻¹ * (Q.eval (qs v s) * (qe v f.n s e * tc v μ Ψ ψ e))) = fun e => (1 : ℂ[X]).eval (qs v s) * (qe v f.n s e * tc v μ Ψ ψ e) := by
        funext e; rw [Polynomial.eval_one]; field_simp
      rw [e1] at a3
      simpa using a3
    · refine ⟨P, Q, hR, fun x hx => ?_⟩
      by_cases hroot : Q.IsRoot x
      swap
      · rw [Polynomial.rootMultiplicity_eq_zero hroot]; exact Nat.zero_le _
      set z := x⁻¹ with hz
      have hz0 : z ≠ 0 := inv_ne_zero hx
      have hzx : z⁻¹ = x := by rw [hz, inv_inv]
      have hray : Ray v f z := by
        by_contra hn
        exact hQr z hz0 hn (by rw [hzx]; exact hroot)
      have hh := hhalf k v f z hray
      set α : ℂ := q v / conj z with hα
      have hcz : conj z ≠ 0 := by simpa using hz0
      have hα0 : α ≠ 0 := div_ne_zero hqc hcz
      have hhα : ht v α = 1 - ht v z := by
        unfold ht
        rw [hα, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hq.le, Real.log_div hq.ne' (norm_ne_zero_iff.2 hz0)]
        field_simp
      have hnα : ¬ Ray v f α := fun h => by have := hhalf k v f α h; rw [hhα] at this; linarith
      have hαi : conj (1 / ((q v : ℂ) * x)) = α⁻¹ := by
        rw [hα, hz]; simp only [map_div₀, map_mul, map_inv₀, map_one, Complex.conj_ofReal]; field_simp
      have hO := rootMultiplicity_add_le_of_mul_eq P Q P' Q' Pg Qg hP hR.1 hPg hQg C hC (q v) hq x hx (by rw [hαi]; exact hQ'r α hα0 hnα) H
      have h1 := ho z hz0
      have h2 := hA z hz0
      have h3 := count_le_rootMultiplicity_eulerPolynomial A z hz0
      rw [hzx] at h1 h3
      omega
  obtain ⟨Ps, Qs, hRs, hcond⟩ := hex
  obtain ⟨e₁, he₁⟩ := hlau k v f.n (tc v μ Ψ ψ) Ps Qs (eulerPolynomial₃ A) e₀ (by linarith) htc0 hRs hcond
  refine ⟨e₁, fun e he => ?_⟩
  obtain ⟨ω, hω, hAu⟩ := hcau k f ψ {v} hClψ
  have hψs : ψ ∈ spn {v} ψ := Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩
  have hF : ∀ e' : ℤ, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e' Ψ) ψ ∈ spn {v} ψ := by
    intro e'
    obtain ⟨m, -, hm⟩ := hfsum k v f.n μ (pv v M.val) e' ht0 Ψ hΨ
    have : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e' Ψ) ψ = ∑ y ∈ m.support, m y • fun g => ψ (g * finitePlaceEmbedding v y) := by
      funext g; rw [hm (G k f.n) (finitePlaceEmbedding v) ψ hLj g, Finsupp.sum, Finset.sum_apply]; rfl
    rw [this]
    refine Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨finitePlaceEmbedding v y, ?_, rfl⟩)
    obtain ⟨j1, -, j3⟩ := (hcmp k f.n).jF v y
    exact ⟨j1, fun w hw => j3 w (by simpa using hw)⟩
  unfold TA
  rw [piSum hpi f.pos ω hω (spn {v} ψ) hAu ψ hψs _ _ _ (fun i : ℕ => hF (e - i))]
  refine Eq.trans ?_ (he₁ e he)
  symm
  refine Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_succ (natDegree_eulerPolynomial_le A))) fun i _ hi => ?_
  have : (eulerPolynomial₃ A).natDegree < i := by simpa using hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt this]; simp

end GeneralLinearForms.Proofs₂.PoleOrderIdentity
