import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.PoissonSummation.CoefficientBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.TwistedEulerProduct

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoissonSummationSchwartzBound
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanParameters

theorem schwartz_norm_mul_one_add_pow_le {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (Φ : 𝓢(Mx n 𝕜, ℂ)) (P : ℕ) : ∃ C, ∀ x, ‖Φ x‖ * (1 + ‖x‖) ^ P ≤ C := by
  refine ⟨2 ^ P * ((Finset.Iic (P, 0)).sup fun q : ℕ × ℕ => SchwartzMap.seminorm ℝ q.1 q.2) Φ, fun v => ?_⟩
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (P, 0)) (k := P) (n := 0) le_rfl le_rfl Φ v
  rw [norm_iteratedFDeriv_zero, mul_comm] at this
  exact this

theorem main : RankinSelbergIntegrals.SatakeParameterPowerBound → RankinSelbergIntegrals.St_herm → MatrixZetaIntegrals.St_T → ClassAdmissibility.ClassInnerProductProperties → ConverseTheoremPreliminaries.SliceMeasureIntegration → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → ArchimedeanWhittakerIntegrals.St_lim → ElementAtInfinityEqProductOfParts → St_cof → WeightedSupNormZetaIntegralBound → TwistedEulerProductConvergence → CompactSupportPoissonEquation → PoissonGodementJacquetEquationNonzeroL := by
  intro crude herm hT _ slz fm lim _ cof ziB lowerRightBlock₂ poC k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 M₀ T a hμ hEx hPar hMd hU hSat
  have := (slz k f.n f.pos).1
  obtain ⟨j₀, h0⟩ := poC k 𝕜 μ ι A f M 𝒰 M₀ T a hμ hEx hPar hMd hU hSat
  refine ⟨max j₀ 1, fun j hj χ hχ => ?_⟩
  obtain ⟨c, b, σ₀, hc, h1⟩ := h0 j (le_trans (le_max_left _ _) hj) χ hχ
  obtain ⟨c₁, hc₁⟩ := crude f.n
  obtain ⟨N, a', χ', hDp, hch, -⟩ := hT k M₀ j T χ hEx (by have := le_trans (le_max_right j₀ 1) hj; omega) hχ
  have he : ∀ u ∉ T, ‖(DeepCharacters.dc χ u : ℂ)‖ = 1 := fun u hu => GeneralLinearForms.Proofs₂.GodementJacquetFunctionalEquation.norm_unramified_char_uniformizer_eq_one χ' hDp.ch u _ (hch u hu)
  have hA : ∀ u ∉ T, (a u).card ≤ f.n ∧ ‖(DeepCharacters.dc χ u : ℂ)‖ = 1 ∧ ∀ z ∈ a u, ‖z‖ ≤ q u ^ c₁ := fun u hu => ⟨(hPar u hu).1.le, he u hu, hc₁ k f u (a u) rfl (hPar u hu)⟩
  have hA' : ∀ u ∉ T, (GammaMultiplicativity.iv a u).card ≤ f.n ∧ ‖(DeepCharacters.dc χ u : ℂ)⁻¹‖ = 1 ∧ ∀ z ∈ GammaMultiplicativity.iv a u, ‖z‖ ≤ q u ^ c₁ := fun u hu =>
    ⟨by unfold GammaMultiplicativity.iv; rw [Multiset.card_map]; exact (hPar u hu).1.le, by rw [norm_inv, he u hu, inv_one], fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
      have h2 : (conj w)⁻¹ ∈ a u := by
        have := Multiset.mem_map_of_mem (fun z => (conj z)⁻¹) hw
        rwa [herm k f u (a u) (hPar u hu)] at this
      have := hc₁ k f u (a u) rfl (hPar u hu) _ h2
      rwa [norm_inv, Complex.norm_conj, ← norm_inv] at this⟩
  set σ₁ := max σ₀ (max (c₁ + 1) (((f.n : ℝ) + 1) / 2)) with hσ₁
  refine ⟨c, (b : ℂ), σ₁, hc, fun Ψ v hv v' hv' => ?_⟩
  have g0 : ∀ x : ℝ, σ₁ < x → σ₀ < x ∧ c₁ + 1 < x ∧ ((f.n : ℝ) + 1) / 2 ≤ x := fun x hx =>
    ⟨lt_of_le_of_lt (le_max_left _ _) hx, lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hx, (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hx).le⟩
  let Lf : ℂ → ℂ := fun s => ∏' u : {u // u ∉ T}, (eulerFactorPolynomial (a u.1) (DeepCharacters.dc χ u.1 * qs u.1 s))⁻¹
  let Lf' : ℂ → ℂ := fun s => ∏' u : {u // u ∉ T}, (eulerFactorPolynomial (GammaMultiplicativity.iv a u.1) ((DeepCharacters.dc χ u.1)⁻¹ * qs u.1 s))⁻¹
  have hL : ∀ σ, c₁ + 1 < σ → ∃ C, ∀ s : ℂ, s.re = σ → GammaMultiplicativity.LR T a (DeepCharacters.dc χ) s (Lf s) ∧ Lf s ≠ 0 ∧ ‖Lf s‖ ≤ C := fun σ hσ => by
    obtain ⟨C, hC⟩ := lowerRightBlock₂ k T a (DeepCharacters.dc χ) f.n c₁ σ hA hσ
    refine ⟨C, fun s hs => ?_⟩
    obtain ⟨L, l1, l2, l3⟩ := hC s hs
    have : Lf s = L := HasProd.tprod_eq l1
    rw [this]; exact ⟨l1, l2, l3⟩
  have hL' : ∀ σ, c₁ + 1 < σ → ∃ C, ∀ s : ℂ, s.re = σ → GammaMultiplicativity.LR T (GammaMultiplicativity.iv a) (fun u => (DeepCharacters.dc χ u)⁻¹) s (Lf' s) ∧ ‖Lf' s‖ ≤ C := fun σ hσ => by
    obtain ⟨C, hC⟩ := lowerRightBlock₂ k T (GammaMultiplicativity.iv a) (fun u => (DeepCharacters.dc χ u)⁻¹) f.n c₁ σ hA' hσ
    refine ⟨C, fun s hs => ?_⟩
    obtain ⟨L, l1, -, l3⟩ := hC s hs
    have : Lf' s = L := HasProd.tprod_eq l1
    rw [this]; exact ⟨l1, l3⟩
  choose Θ hΘc hΘ using fun i => cof 𝕜 μ hμ f.n (Ψ i)
  choose ΘF hΘF using fun i m => fm 𝕜 μ hμ f.n (Θ i m)
  choose ΨF hΨF using fun i => fm 𝕜 μ hμ f.n (Ψ i)
  have eF : ∀ i m, MatrixFourierTransform₂ μ (Θ i m) = ΘF i m := fun i m => funext fun y => ((hΘF i m).1 y).symm
  have eP : ∀ i, MatrixFourierTransform₂ μ (Ψ i) = ΨF i := fun i => funext fun y => ((hΨF i).1 y).symm
  let φj : Fin 4 → AdelicBoundedContinuous k f.n := fun j => cc j • v' + v
  have hφj : ∀ j, φj j ∈ 𝒰 := fun j => 𝒰.add_mem (𝒰.smul_mem _ hv') hv
  have cR : ∀ φ ∈ 𝒰, ∀ ψ : AdelicBoundedContinuous k f.n, _ := fun φ hφ ψ => continuous_matrixCoefficient_and_inv A φ ψ (hU.2 φ hφ).2.2.1
  have int1 : ∀ (F : ι → 𝓢(Mx f.n 𝕜, ℂ)) (mm : (ι → GL (Fin f.n) 𝕜) → ℂ), Continuous mm → ∀ K : ℝ, (∀ x, ‖mm x‖ ≤ K) → ∀ s : ℂ, ((f.n : ℝ) + 1) / 2 ≤ s.re →
      Integrable (ZIi (fun i => F i) mm s) (Measure.pi fun _ : ι => muM μ f.n f.n) := fun F mm cm K hK s hs =>
    (side ziB μ hμ.1 s.re hs (fun i _ => F i) (fun i => F i) (fun i _ => (F i).continuous) (fun i => (F i).continuous) (fun i P => schwartz_norm_mul_one_add_pow_le (F i) P)
      (fun i P ε hε => ⟨0, fun m _ x => by simp [hε.le]⟩) mm cm K hK).1 s rfl
  choose Ij hIj using fun m j => h1 (fun i => Θ i m) (fun i => hΘc i m) (φj j) (hφj j)
  have hI2 : ∀ m j, ∀ s : ℂ, σ₀ < s.re → ∀ L L' : ℂ, GammaMultiplicativity.LR T a (DeepCharacters.dc χ) s L → GammaMultiplicativity.LR T (GammaMultiplicativity.iv a) (fun u => (DeepCharacters.dc χ u)⁻¹) s L' →
      Ij m j s = L * ArchimedeanZetaIntegral₃ μ (fun i => Θ i m) (fun x => ip (fun g => φj j (g * pj A x)) (φj j)) s ∧
      Ij m j (1 - s) = c * exp (b * s) * L' * ArchimedeanZetaIntegral₃ μ (fun i => ΘF i m) (fun x => ip (fun g => φj j (g * (pj A x)⁻¹)) (φj j)) s := fun m j s hs L L' l l' => by
    have := (hIj m j).2 s hs L L' l l'
    simp only [eF] at this
    exact this
  obtain ⟨I, hB, hI⟩ := lim_glue lim (fun m s => ∑ j, cc j / 4 * Ij m j s) (fun m => boundedOnStrips_sum _ _ _ fun j => (hIj m j).1) σ₁
    (fun m s => Lf s * ArchimedeanZetaIntegral₃ μ (fun i => Θ i m) (fun x => ip (fun g => v (g * pj A x)) v') s)
    (fun m s => c * exp (b * s) * Lf' s * ArchimedeanZetaIntegral₃ μ (fun i => ΘF i m) (fun x => ip (fun g => v (g * (pj A x)⁻¹)) v') s)
    (fun s => Lf s * ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) (fun x => ip (fun g => v (g * pj A x)) v') s)
    (fun s => c * exp (b * s) * Lf' s * ArchimedeanZetaIntegral₃ μ (fun i => ΨF i) (fun x => ip (fun g => v (g * (pj A x)⁻¹)) v') s)
    (fun m s hs => by
      obtain ⟨s0, s1, s2⟩ := g0 _ hs
      obtain ⟨C, hC⟩ := hL s.re s1
      obtain ⟨C', hC'⟩ := hL' s.re s1
      have l1 := (hC s rfl).1
      have l1' := (hC' s rfl).1
      constructor
      · have e : (fun x => ip (fun g => v (g * pj A x)) v') = fun x => ∑ j, cc j / 4 * ip (fun g => φj j (g * pj A x)) (φj j) := funext fun x => pol v v' _
        rw [e, zetaIntegral_sum μ (fun i => ⇑(Θ i m)) Finset.univ (fun j => cc j / 4) (fun j x => ip (fun g => φj j (g * pj A x)) (φj j)) s
          (fun j _ => int1 (fun i => Θ i m) _ (cR _ (hφj j) _).1 _ (fun x => norm_ip_translate_le _ _ _) s s2), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(hI2 m j s s0 _ _ l1 l1').1]; ring
      · have e : (fun x => ip (fun g => v (g * (pj A x)⁻¹)) v') = fun x => ∑ j, cc j / 4 * ip (fun g => φj j (g * (pj A x)⁻¹)) (φj j) := funext fun x => pol v v' _
        rw [e, zetaIntegral_sum μ (fun i => ⇑(ΘF i m)) Finset.univ (fun j => cc j / 4) (fun j x => ip (fun g => φj j (g * (pj A x)⁻¹)) (φj j)) s
          (fun j _ => int1 (fun i => ΘF i m) _ (cR _ (hφj j) _).2 _ (fun x => norm_ip_translate_le _ _ _) s s2), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(hI2 m j s s0 _ _ l1 l1').2]; ring)
    (fun σ hσ ε hε => by
      obtain ⟨-, s1, s2⟩ := g0 _ hσ
      obtain ⟨C, hC⟩ := hL σ s1
      obtain ⟨C', hC'⟩ := hL' σ s1
      have r1 := (side ziB μ hμ.1 σ s2 (fun i m => Θ i m) (fun i => Ψ i) (fun i m => (Θ i m).continuous) (fun i => (Ψ i).continuous) (fun i P => schwartz_norm_mul_one_add_pow_le (Ψ i) P)
        (fun i P ε hε => by obtain ⟨m₀, h⟩ := hΘ i P ε hε; exact ⟨m₀, fun m hm x => (h m hm x).1⟩) _ (cR v hv v').1 _ (fun x => norm_ip_translate_le _ _ _)).2
      have r2 := (side ziB μ hμ.1 σ s2 (fun i m => ΘF i m) (fun i => ΨF i) (fun i m => (ΘF i m).continuous) (fun i => (ΨF i).continuous) (fun i P => schwartz_norm_mul_one_add_pow_le (ΨF i) P)
        (fun i P ε hε => by obtain ⟨m₀, h⟩ := hΘ i P ε hε; exact ⟨m₀, fun m hm x => by rw [← eF, ← eP]; exact (h m hm x).2⟩) _ (cR v hv v').2 _ (fun x => norm_ip_translate_le _ _ _)).2
      obtain ⟨N₁, hN₁⟩ := scale₃ σ Lf C (fun s hs => (hC s hs).2.2) _ _ r1 ε hε
      obtain ⟨N₂, hN₂⟩ := scale₃ σ (fun s => c * exp (b * s) * Lf' s) (‖c‖ * Real.exp (b * σ) * C') (fun s hs => by
        rw [norm_mul, norm_mul, Complex.norm_exp]
        have : ((b : ℂ) * s).re = b * σ := by simp [hs]
        rw [this]
        exact mul_le_mul_of_nonneg_left (hC' s hs).2 (by positivity)) _ _ r2 ε hε
      exact ⟨max N₁ N₂, fun m hm s hs => ⟨hN₁ m (le_trans (le_max_left _ _) hm) s hs, hN₂ m (le_trans (le_max_right _ _) hm) s hs⟩⟩)
  refine ⟨I, hB, fun s hs => ?_⟩
  obtain ⟨s0, s1, s2⟩ := g0 _ hs
  obtain ⟨C, hC⟩ := hL s.re s1
  obtain ⟨C', hC'⟩ := hL' s.re s1
  simp only [eP]
  exact ⟨Lf s, Lf' s, (hC s rfl).1, (hC s rfl).2.1, (hC' s rfl).1, int1 Ψ _ (cR v hv v').1 _ (fun x => norm_ip_translate_le _ _ _) s s2, int1 ΨF _ (cR v hv v').2 _ (fun x => norm_ip_translate_le _ _ _) s s2, (hI s hs).1, (hI s hs).2⟩

end GeneralLinearForms.Proofs₂.PoissonSummationSchwartzBound
