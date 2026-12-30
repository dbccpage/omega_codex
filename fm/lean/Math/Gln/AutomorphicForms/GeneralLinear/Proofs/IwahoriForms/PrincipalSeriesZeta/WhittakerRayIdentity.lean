import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.UnramifiedPrincipalSeriesMap
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerRayIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem prod_div (α : List ℂ) (A B : ℂ → ℂ) (h : ∀ z ∈ α, B z ≠ 0) : (α.map fun z => A z / B z).prod * (α.map B).prod = (α.map A).prod := by
  induction α with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have hb := h a List.mem_cons_self
    rw [← ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
    field_simp

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem main : NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.St_chr → LocalZetaFunction.St_ball → LocalZetaFunction.TruncatedOperatorFiniteSum → LocalZetaFunction.St_gs1 → LocalZetaFunction.EigenvaluesScalarOnClass → LocalZetaFunction.ZetaIntegralSeriesExpansion → RationalProductRootMultiplicity → UnramifiedPrincipalSeriesZeta → St_ell → WhittakerRays.St_o3 := by
  intro hq hlc hchr hball hfsum hgs1 hgs2 hgs3 hrm hpsI hell k _ _ _ _ v f o α hG hα z hz
  obtain ⟨μ, hμ⟩ := (hlc k v).2.1
  haveI := hμ
  have hq1 : 1 < q v := by have := (hq k).1 v; linarith
  have hq0 : 0 < q v := by linarith
  obtain ⟨P, Q, hP, hQ, ho, hPQ⟩ := hG μ
  obtain ⟨ξ, F, hE⟩ := hell k v f α hα
  obtain ⟨ψ, c, hψ, hc⟩ := hgs1 k v μ f ξ hE.cl
  have hGs := hgs2 k v μ f ψ c hψ hc
  obtain ⟨ϖ, hϖ⟩ := exUnif v
  have ht1 : ‖(ϖ : v.adicCompletion k)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff, hϖ]
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by norm_num)
  have hI : ∀ κ ∈ LocalZetaFunction.PrincipalCongruenceSubgroup₉ v f.n (ϖ : v.adicCompletion k), κ ∈ KO v f.n ∧ ∀ a b : Fin f.n, b < a → Valued.v (κ.val a b) < 1 := by
    intro κ hκ
    refine ⟨hκ.1, fun a b hab => ?_⟩
    have h1 := hκ.2 a b
    rw [Matrix.sub_apply, Matrix.one_apply_ne hab.ne', sub_zero] at h1
    exact Valued.toNormedField.norm_lt_one_iff.mp (lt_of_le_of_lt h1 ht1)
  have hLF : LocalZetaFunction.HasLevelAlong v (MonoidHom.id _) (ϖ : v.adicCompletion k) F := fun κ hκ g => hE.rt κ (hI κ hκ).1 (hI κ hκ).2 g
  have hLξ : LocalZetaFunction.HasLevelAlong v (finitePlaceEmbedding v) (ϖ : v.adicCompletion k) ξ := fun κ hκ g => hE.iw κ (hI κ hκ).1 (hI κ hκ).2 g
  obtain ⟨ρ, hρ⟩ := hchr k v
  obtain ⟨R, ⟨⟨⟨h1, h2⟩, σ₁, h3⟩, C, a, σ₂, hC, h4⟩, hR0⟩ := ((((hGs.2 ξ hE.cl).and (hgs3 k v μ f c ξ hGs hE.cl)).and (hPQ ξ hE.cl)).and
    (hpsI k v μ f.n α F ϖ hα.1 hα.2.1 ϖ.ne_zero ht1 hE.ind hLF)).and (eventually_gt_atTop (0 : ℝ)) |>.exists
  have hTs : TruncatedTraceCharacter₂ v f.n R ∈ TsF (v.adicCompletion k) f.n := (hball k v f.n _ ρ ϖ R hρ ht1.le hR0).1
  have hIo : ∀ e : ℤ, LocalZetaFunction.LocalMatrixIntegral μ (MonoidHom.id _) (LocalZetaFunction.restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) F 1 = c e * F 1 := by
    intro e
    obtain ⟨m, -, hm⟩ := hfsum k v f.n μ ϖ e ϖ.ne_zero _ hTs
    have hr := hE.rel (m - Finsupp.single 1 (c e)) (fun g => by
      rw [Finsupp.sum_sub_index (fun x a b => by ring), Finsupp.sum_single_index (by ring), ← hm _ (finitePlaceEmbedding v) ξ hLξ g, h1 e g, map_one, mul_one, sub_self])
    rw [Finsupp.sum_sub_index (fun x a b => by ring), Finsupp.sum_single_index (by ring), sub_eq_zero] at hr
    rw [hm _ (MonoidHom.id _) F hLF 1, ← hr]
    simp
  obtain ⟨g₀, hg₀⟩ : ∃ g, ξ g ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h, -⟩ := hE.cl
    exact h.ne (funext hcon)
  set B : ℝ := 1 + (α.map fun z => ‖z‖).sum with hB
  have hBz : ∀ z ∈ α, ‖z‖ < B := by
    intro z hz
    have : ‖z‖ ≤ (α.map fun z => ‖z‖).sum := List.single_le_sum (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _) _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
    linarith
  have hB1 : 0 < B := by
    have : 0 ≤ (α.map fun z => ‖z‖).sum := List.sum_nonneg (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _)
    linarith
  rw [ho z hz]
  refine hrm P Q α C a (q v) (max (max σ₁ σ₂) (max (((f.n : ℝ) + 1) / 2) (Real.log B / Real.log (q v)))) hq1 hP hQ hC hα.2.1 (fun s hs => ?_) z hz
  have hs1 : σ₁ < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs
  have hs2 : σ₂ < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs
  have hs3 : ((f.n : ℝ) + 1) / 2 ≤ s.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hs.le
  have hs4 : Real.log B / Real.log (q v) < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs
  have hX : ‖qs v s‖ * B < 1 := by
    rw [qs, Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
    have h5 : Real.log B < s.re * Real.log (q v) := (div_lt_iff₀ (Real.log_pos hq1)).mp hs4
    have h6 : B < q v ^ s.re := by
      rw [← Real.log_lt_log_iff hB1 (Real.rpow_pos_of_pos hq0 _), Real.log_rpow hq0]; exact h5
    rw [Real.rpow_neg hq0.le, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hq0 _), mul_one]; exact h6
  have hne : ∀ z ∈ α, 1 - z * qs v s ≠ 0 := by
    intro z hz h0
    have h7 : z * qs v s = 1 := (sub_eq_zero.mp h0).symm
    have h8 : ‖z‖ * ‖qs v s‖ = 1 := by rw [← norm_mul, h7, norm_one]
    have h9 : ‖z‖ * ‖qs v s‖ ≤ B * ‖qs v s‖ := mul_le_mul_of_nonneg_right (hBz z hz).le (norm_nonneg _)
    linarith [mul_comm B ‖qs v s‖]
  have hA := h4 s hs2
  simp_rw [hIo] at hA
  have hA2 := h2 s g₀ hs3
  have hF1 := hE.ne
  have hA3 : HasSum (fun e : ℤ => LocalZetaFunction.qe v f.n s e * c e * ξ g₀) (C * qs v s ^ a * (α.map fun z => (1 - (q v * z * qs v s)⁻¹) / (1 - z * qs v s)).prod * F 1 * ((F 1)⁻¹ * ξ g₀)) := by
    have h5 := hA.mul_right ((F 1)⁻¹ * ξ g₀)
    have hfun : (fun e : ℤ => LocalZetaFunction.qe v f.n s e * c e * ξ g₀) = fun e : ℤ => cexp (-(s - (f.n + 1) / 2) * e * Real.log (q v)) * (c e * F 1) * ((F 1)⁻¹ * ξ g₀) := by
      funext e; simp only [LocalZetaFunction.qe]; field_simp
    rw [hfun]; exact h5
  have hZ := hA2.unique hA3
  have h6 := h3 s hs1 g₀
  rw [hZ] at h6
  have h7 : Q.eval (qs v s) * (C * qs v s ^ a * (α.map fun z => (1 - (q v * z * qs v s)⁻¹) / (1 - z * qs v s)).prod) = P.eval (qs v s) := by
    apply mul_right_cancel₀ hg₀
    have e1 : F 1 * ((F 1)⁻¹ * ξ g₀) = ξ g₀ := by rw [← mul_assoc, mul_inv_cancel₀ hF1, one_mul]
    rw [← h6, mul_assoc _ (F 1) _, e1]; ring
  have h8 := prod_div α (fun z => 1 - (q v * z * qs v s)⁻¹) (fun z => 1 - z * qs v s) hne
  have hqs : qs v s = ((q v : ℝ) : ℂ) ^ (-s) := rfl
  rw [← hqs, ← h7, ← h8]
  ring

end GeneralLinearForms.Proofs₂.WhittakerRayIdentity
