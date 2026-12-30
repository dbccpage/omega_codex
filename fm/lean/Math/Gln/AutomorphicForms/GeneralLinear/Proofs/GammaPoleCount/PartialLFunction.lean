import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.PartialLFunctionIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PoleOrders.PoleCountAdditive
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.SelfDualReal
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PoleOrders.ProductOrder

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleCountPartialLFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.GammaPoleCount GeneralLinearForms.Proofs₂.SelbergMembership_one

theorem tensor_zero_param_eq_shift_add (X : List CharacterEntry) : ArchimedeanWhittaker.entrySums ((bL [(0, 0)] : List CharacterEntry) : Multiset CharacterEntry) X = ((X.map fun y => y + ((1 : ℤ), (0 : ℂ)) : List CharacterEntry) : Multiset CharacterEntry) + (X : Multiset CharacterEntry) := by
  have : ((bL [(0, 0)] : List CharacterEntry) : Multiset CharacterEntry) = ((1 : ℤ), (0 : ℂ)) ::ₘ ((0 : CharacterEntry) ::ₘ 0) := by
    simp [bL, ArchimedeanRankinSelberg.pr]; rfl
  rw [this, ← Multiset.map_coe]
  generalize (X : Multiset CharacterEntry) = Y
  simp only [ArchimedeanWhittaker.entrySums, Multiset.cons_product, Multiset.zero_product, Multiset.map_add, Multiset.map_map, Function.comp_def, zero_add, add_zero, Multiset.map_id', add_comm]

theorem rg_lR_ngM_ne_zero (p : Multiset (ℤ × ℂ)) (h : ∀ x ∈ p, |x.2.re| < 1 / 2) (s : ℂ) (hs : 1 / 2 ≤ s.re) : rg (lR (dualParameter p)) s ≠ 0 := by
  refine Multiset.prod_ne_zero fun hm => ?_
  simp only [lR, dualParameter, Multiset.map_map, Function.comp_def] at hm
  obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 hm
  have h1 := abs_lt.1 (h x hx)
  have h2 : (0 : ℝ) ≤ ((|x.1| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg _
  have h3 : 0 < (s + (((|-x.1| : ℤ) : ℂ) / 2 + -x.2)).re := by
    rw [abs_neg]
    generalize |x.1| = n at h2
    simp; linarith
  refine inv_ne_zero ?_ e
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos h3) (Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith))

theorem pc0 (p : Multiset (ℤ × ℂ)) (h : ∀ x ∈ p, |x.2.re| < 1 / 2) (s : ℂ) (hs : 1 / 2 ≤ s.re) : ArchimedeanConverse.pc p s = 0 := by
  unfold ArchimedeanConverse.pc
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro z hz ⟨j, hj⟩
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  have h1 := abs_lt.1 (h x hx)
  have h2 : (0 : ℝ) ≤ ((|x.1| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg _
  have h3 := congrArg Complex.re hj
  generalize |x.1| = n at h2 h3
  have h4 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  simp at h3; linarith

theorem main : NumberFieldPlaces.St_q1 → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → GodementJacquet.AdicCompletionProperMeasure → FunctionalEquationLevel.StandardFunctionalEquationAnyLevel → StandardEntire.St_ent → WhittakerRays.St_half → SelbergMembership.St_loc → ArchimedeanParameters.TwistedFormSatakeParameters → ArchimedeanParameters.St_cs → ArchimedeanModels.PrincipalSeriesModelExists → ArchimedeanParameters.ArchimedeanListsOfTwist → ArchimedeanRankinSelberg.St_gam → ConverseTheoremPreliminaries.FiniteOrderInStripsRules → EisensteinSums.RealGammaFactorsNoZerosFar → EulerProductPoles.AllFieldsEulerProductRules → GammaPoleCount.TrivialZerosOfPartialLFunction := by
  intro hq1 heb hlcF hfe hent half loc htw hcs hmod hilW descentField2 fo helz hea F K _ _ _ _ _ _ _ _ _ _ _ A A' μ' Φ π P T η κ env S e a hTS hPar hn
  have sd := SelfDualMeasureReal.sdR
  have hη : Par η S (SatakeSystemBackground.ch κ) := fun v hv => env.odd.1 v fun h => hv (hTS h)
  have hoff : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.eventually_cofinite_notMem
  haveI := (hq1 F).2.1
  obtain ⟨w, hw⟩ := hoff.exists
  obtain ⟨g, -, hg⟩ := htw F e η (by rw [← (hη w hw).1]; simp [SatakeSystemBackground.ch])
  have hPg : Par g S fun v => (a v).map (· * κ v) := fun v hv => hg v _ _ (hPar v hv) (hη v hv)
  obtain ⟨M, 𝒰, -, hCS, hne, -⟩ := hcs F e S a hPar
  obtain ⟨L, hL, -⟩ := hmod F ℝ volume (F →+* ℂ) A 1 e M 𝒰 sd (Or.inl rfl) hCS hne
  have hL1 : IsArchimedeanParameterList volume A g fun w => (L w).map fun y => y + ((1 : ℤ), (0 : ℂ)) :=
    hilW F ℝ (F →+* ℂ) A volume e g η L (fun _ => (1, 0)) sd hL env.il (hoff.mono fun v hv => ⟨a v, κ v, hPar v hv, hη v hv, hPg v hv⟩)
  obtain ⟨H, D, K₁, dH, dD, dK, hE, D0, fe⟩ := form hq1 heb hlcF hfe hent half loc volume sd A e S a hPar L hL fun u => (hn u).1
  obtain ⟨H', D', K', dH', dD', dK', hE', D0', fe'⟩ := form hq1 heb hlcF hfe hent half loc volume sd A g S _ hPg _ hL1 fun u => (hn u).2
  have ee := PoleCountAdditivity.eig hPar
  have ht := fun τ => (env.pp.p0.re e τ ee).2.1
  refine ⟨fun s => H s * H' s, dH.mul dH', (hea F).mul S _ _ _ _ hE hE', fun s => ?_⟩
  rcases le_total (1 / 2) s.re with hs | hs
  · simp [fun τ => pc0 _ (ht τ) s hs]
  have G := fun τ => descentField2 [(0, 0)] (L τ) (P e τ) (env.pp.isl e L τ ee hL) (PoleCountAdditivity.syP env.pp.p0 e τ ee)
  choose u hu _ u0 G using G
  have t0 : ∀ p : Multiset (ℤ × ℂ), tR (([(0, 0)] : List (ℤ × ℂ)) : Multiset (ℤ × ℂ)) p = p := fun p => by
    simp [tR, show ((0, 0) : ℤ × ℂ) = 0 from rfl]
  simp only [tensor_zero_param_eq_shift_add, t0] at G
  set X : (F →+* ℂ) → Multiset CharacterEntry := fun τ => (((L τ).map fun y => y + ((1 : ℤ), (0 : ℂ)) : List CharacterEntry) : Multiset CharacterEntry) + L τ with hX
  have dr := fun μ => (fo.2.2.2.1 μ).1
  have dG : Differentiable ℂ fun s => ∏ τ, rg (lR (P e τ)) s := LevelFunctionalEquation₃.prod_diff _ _ fun τ => dr _
  have dV : Differentiable ℂ fun s => ∏ τ, u τ s * rg (lR (dualParameter (P e τ))) (1 - s) := LevelFunctionalEquation₃.prod_diff _ _ fun τ => (hu τ).1.mul ((dr _).comp (by fun_prop))
  have dR : Differentiable ℂ fun s => ∏ τ, GaussianGammaProductRight ℝ (X τ) s := LevelFunctionalEquation₃.prod_diff _ _ fun i => (heb ℝ _).2.1
  have key : ∀ s, (H s * H' s) * (D s * D' s * ∏ τ, u τ s * rg (lR (dualParameter (P e τ))) (1 - s)) = (K₁ s * K' s) * ∏ τ, rg (lR (P e τ)) s := by
    refine entire_mul_right_cancel (f := fun s => (H s * H' s) * (D s * D' s * ∏ τ, u τ s * rg (lR (dualParameter (P e τ))) (1 - s))) (g := fun s => (K₁ s * K' s) * ∏ τ, rg (lR (P e τ)) s) ((dH.mul dH').mul ((dD.mul dD').mul dV)) ((dK.mul dK').mul dG) dR (FunctionalEquationGrowth.far_ne helz X).2 fun s => ?_
    have h1 : (∏ τ, GaussianGammaProductRight ℝ (X τ) s) * ∏ τ, rg (lR (P e τ)) s = (∏ τ, GaussianGammaProductLeft ℝ (X τ) s) * ∏ τ, u τ s * rg (lR (dualParameter (P e τ))) (1 - s) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun τ _ => by linear_combination G τ s
    have h2 : H s * H' s * (D s * D' s) * ∏ τ, GaussianGammaProductRight ℝ (X τ) s = K₁ s * K' s * ∏ τ, GaussianGammaProductLeft ℝ (X τ) s := by
      have a1 : ∀ x y, GaussianGammaProductRight ℝ (x + y) s = GaussianGammaProductRight ℝ x s * GaussianGammaProductRight ℝ y s := fun x y => by simp [GaussianGammaProductRight]
      have a2 : ∀ x y, GaussianGammaProductLeft ℝ (x + y) s = GaussianGammaProductLeft ℝ x s * GaussianGammaProductLeft ℝ y s := fun x y => by simp [GaussianGammaProductLeft]
      simp only [hX, a1, a2, Finset.prod_mul_distrib]
      have := congrArg₂ (· * ·) (fe s) (fe' s)
      linear_combination this
    linear_combination (∏ τ, u τ s * rg (lR (dualParameter (P e τ))) (1 - s)) * h2 - K₁ s * K' s * h1
  have o := analyticOrderAt_le_of_mul_eq_mul (H := fun s => D s * D' s * ∏ τ, u τ s * rg (lR (dualParameter (P e τ))) (1 - s)) (F := fun s => H s * H' s) (K := fun s => K₁ s * K' s) ((dD.mul dD').mul dV) (dK.mul dK') (dH.mul dH') dG
    (fun s => by linear_combination key s) s (mul_ne_zero (mul_ne_zero (D0 s hs) (D0' s hs)) (Finset.prod_ne_zero_iff.2 fun τ _ => mul_ne_zero (u0 τ s) (rg_lR_ngM_ne_zero _ (ht τ) _ (by simp; linarith))))
  refine le_trans (le_of_eq ?_) o
  rw [(VanishingOrderOfProducts.order_prod Finset.univ (fun τ => rg (lR (P e τ))) s fun τ _ => (dr _).analyticAt s).2, Nat.cast_sum]
  exact Finset.sum_congr rfl fun τ _ => ((fo.2.2.2.1 _).2 s).symm

end GeneralLinearForms.Proofs₂.PoleCountPartialLFunction
