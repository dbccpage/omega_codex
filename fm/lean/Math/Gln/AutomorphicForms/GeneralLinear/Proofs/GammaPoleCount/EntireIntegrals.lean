import Gln.AutomorphicForms.GeneralLinear.GammaPoleCount.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PoleOrders.PoleCountAdditive
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.SelfDualReal
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CuspidalSubspaces.WhittakerTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Heights.WeakLift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleCountConverseStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.GodementJacquet (ArchimedeanParameterAssignment)

theorem analyticOrderAt_invGamma_eq_poleCount (hfo : ConverseTheoremPreliminaries.FiniteOrderInStripsRules) {ι : Type} [Fintype ι] (B : ι → Multiset (ℤ × ℂ)) (s : ℂ) :
    analyticOrderAt (rg (∑ τ, lR (B τ))) s = ((∑ τ, pc (B τ) s : ℕ) : ℕ∞) := by
  rw [(hfo.2.2.2.1 _).2 s]
  have e : ∀ t : Finset ι, ((∑ τ ∈ t, lR (B τ)).filter fun p => ∃ j : ℕ, s + p = -j).card = ∑ τ ∈ t, pc (B τ) s := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, Multiset.card_add, ih]
      rfl
  rw [e]

theorem ord_le {Λ z H : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hz : Differentiable ℂ z) (hH : DifferentiableOn ℂ H {s | 0 < s.re}) (σ : ℝ)
    (h : ∀ s : ℂ, σ < s.re → Λ s = z s * H s) (s : ℂ) (hs : 0 < s.re) : analyticOrderAt H s ≤ analyticOrderAt Λ s := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have aH := hH.analyticOnNhd ho
  have a1 : AnalyticOnNhd ℂ Λ {s | 0 < s.re} := fun x _ => hΛ.analyticAt x
  have a2 : AnalyticOnNhd ℂ (z * H) {s | 0 < s.re} := fun x hx => (hz.analyticAt x).mul (aH x hx)
  have hm : (0 : ℝ) < ((max σ 0 + 1 : ℝ) : ℂ).re := by rw [ofReal_re]; linarith [le_max_right σ 0]
  have ev : Λ =ᶠ[𝓝 ((max σ 0 + 1 : ℝ) : ℂ)] z * H := by
    have : {s : ℂ | σ < s.re} ∈ 𝓝 ((max σ 0 + 1 : ℝ) : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show σ < _; rw [ofReal_re]; linarith [le_max_left σ 0])
    filter_upwards [this] with x hx using h x hx
  have eq := a1.eqOn_of_preconnected_of_eventuallyEq a2 (convex_halfSpace_re_gt 0).isPreconnected hm ev
  have e2 : Λ =ᶠ[𝓝 s] z * H := by filter_upwards [ho.mem_nhds hs] with x hx using eq hx
  rw [analyticOrderAt_congr e2, analyticOrderAt_mul (hz.analyticAt s) (aH s hs)]
  exact le_add_self

theorem temperedAE_of_same₂ {k : Type} [Field k] [NumberField k] {f g : Form k} (h : Same f g) (hf : f.IsTemperedAtAlmostAllPlaces) : g.IsTemperedAtAlmostAllPlaces := by
  filter_upwards [h, hf] with v h1 h2
  obtain ⟨a, h1, h2'⟩ := h1
  obtain ⟨a', h3, h4⟩ := h2
  exact ⟨a, h2', by rw [GeneralLinearForms.Proofs₂.ParameterHeights.sat_uniq f v h1 h3]; exact h4⟩

theorem differentiable_of_dfin {z : ℂ → ℂ} (h : IsFiniteExponentialSum z) : Differentiable ℂ z := by
  obtain ⟨N, c, d, h⟩ := h
  rw [funext h]
  fun_prop

theorem zetaIntegral_zero {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} (c : k) (A : G k m → ℂ) (s : ℂ) : zt c A (0 : G k m → ℂ) s = 0 := by
  simp [zt, co, GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart.fourierCoeff_zero]

theorem nice (hfo : ConverseTheoremPreliminaries.FiniteOrderInStripsRules) (hchar : AdelicAnalysis.St_char) (hwf : ArchimedeanWhittaker.St_wf) (hun : ArchimedeanParameters.ModelWhittakerSquareIntegrability) (hnuK : ArchimedeanConverse.UnitaryHaarProbabilityExists) (hzsp : GammaPoleCount.RankinSelbergFinitePartsExist) (hLa0 : ArchimedeanConverse.FinitePartFunctionalEquation) (hent : ArchimedeanConverse.St_ent)
    (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (P : Form F → (F →+* ℂ) → Multiset (ℤ × ℂ)) (S : Finset (Pl F)) (γ : Sys F) (m : ℕ) (h0 : 0 < m)
    β sh a₁ b₁ 𝒢 u₀ δ ϖ₀ (R : (F →+* ℂ) → List (ℤ × ℂ)) (hgA : ∀ n τ, (gA A τ : G F n →* GL (Fin n) ℝ) = gr τ) (p0 : ArchimedeanParameterAssignment P)
    (isl : ∀ f L τ, Eigen f → IsArchimedeanParameterList volume A f L → pR (P f τ) = (L τ : Multiset CharacterEntry).map Prod.snd) (hPk : ConverseTheoremData₂ (m := m) A S γ β sh a₁ b₁ 𝒢 u₀ δ ϖ₀)
    (hR : ∀ τ, IsSignSymmetricList (R τ : Multiset (ℤ × ℂ)) ∧ 2 * (R τ).length = m + 1 ∧ Bth (β τ) (pR (R τ)))
    (hO : ∀ (φ : Form F) b, φ.n = m → φ.IsTemperedAtAlmostAllPlaces → Par φ S b → GammaPoleCount.O2 S γ b fun τ => tR (R τ) (P φ τ))
    (f₀ : (F →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) (hf₀ : ∀ τ, f₀ τ ∈ NormalisedPrincipalSeries (bL (R τ))) : Nic A h0 S (ArchimedeanConverse.WhittakerProduct₂ (fun τ => Wf volume 1 (bL (R τ)) (f₀ τ)) sh) a₁ b₁ := by
  intro φ hφ M 𝒰 L b κ' ht hCS hSat hL hMdl hK v hv Fv hMv
  by_cases hv0 : v = 0
  · subst hv0
    refine ⟨fun _ => 0, 0, hfo.2.2.1 0, fun s _ => ⟨?_, ?_⟩⟩
    · rw [BoundedContinuousFunction.coe_zero]; exact zetaIntegral_zero _ _ _
    · have : ((0 : AdelicBoundedContinuous F m) : G F m → ℂ) ∘ transposeInverse₃ = 0 := by rw [BoundedContinuousFunction.coe_zero]; rfl
      rw [this]; exact zetaIntegral_zero _ _ _
  have hCl := ((hCS.2 v hv).1).resolve_left hv0
  obtain ⟨hcv, hsame, -⟩ := id hCl
  have he : Par (⟨m, h0, v, hcv⟩ : Form F) S b := fun u hu => hSat v hv u hu
  have hte : (⟨m, h0, v, hcv⟩ : Form F).IsTemperedAtAlmostAllPlaces := temperedAE_of_same₂ hsame ht
  have hPe : P (⟨m, h0, v, hcv⟩ : Form F) = P (⟨m, h0, φ, hφ⟩ : Form F) := (p0.same _ _ hsame).symm
  have hEf : Eigen (⟨m, h0, φ, hφ⟩ : Form F) := ht.mono fun v hv => ⟨hv.choose, hv.choose_spec.1⟩
  have hb : ∀ u ∉ S, (b u).card = m ∧ (0 : ℂ) ∉ b u := fun u hu => ⟨(he u hu).1, fun h0' => by
    have := (((hchar F).1 (⟨m, h0, v, hcv⟩ : Form F)).choose_spec.2.2 u _ (he u hu)).2
    rw [Multiset.prod_eq_zero h0', norm_zero] at this
    exact zero_ne_one this⟩
  obtain ⟨ν, hν⟩ := hnuK ℝ m
  obtain ⟨ZA, ZB, za, zb, hZs, hza, hzb, hZ⟩ := hzsp F A m ν h0 φ hφ S M γ b κ' sh a₁ b₁ hgA hν hPk.un hPk.hs hPk.wa.1 hPk.wb hb
  obtain ⟨Λ, Λ', hΛ, hΛ', σ', hσ'⟩ := hLa0 F A m ν h0 φ hφ S M b κ' sh a₁ b₁ ZA ZB β L 𝒢 𝒰 hν hZs hPk.gf (hPk.fe h0 φ hφ M b κ') hL.1 hCS hSat hK
  obtain ⟨⟨H, dH, eH, oH⟩, H', dH', eH', oH'⟩ := hO ⟨m, h0, v, hcv⟩ b rfl hte he
  rw [hPe] at oH oH'
  obtain ⟨σ, hσ⟩ := hZ H H' eH eH'
  obtain ⟨hΛF, σ₁, hσ₁⟩ := id hΛ
  exact hent F A m ν h0 φ hφ S M b κ' sh a₁ b₁ ZA ZB β L R (fun τ => P (⟨m, h0, φ, hφ⟩ : Form F) τ) Λ Λ' hν hZs hΛ hΛ' ⟨σ', hσ'⟩
    (fun τ => ⟨(hR τ).2.1, (hR τ).1, hL.1 τ, (hR τ).2.2⟩)
    (fun τ => ⟨isl (⟨m, h0, φ, hφ⟩ : Form F) L τ hEf hL, GeneralLinearForms.Proofs₂.PoleCountAdditivity.syP p0 _ τ hEf, (p0.re _ τ hEf).2.1⟩)
    (fun τ f' hf' => by
      have := hun F ℝ (F →+* ℂ) A volume GeneralLinearForms.Proofs₂.SelfDualMeasureReal.sdR (⟨m, h0, φ, hφ⟩ : Form F) ν M 𝒰 L (-1) hν hCS (Or.inr rfl) hMdl τ f' hf'
      simp only [Int.cast_neg, Int.cast_one] at this
      exact this)
    (fun s hs => by
      rw [analyticOrderAt_invGamma_eq_poleCount hfo]
      exact (oH s hs).trans (ord_le hΛF.1 (differentiable_of_dfin hza) dH (max σ σ₁) (fun s hs => by
        rw [(hσ₁ s (lt_of_le_of_lt (le_max_right _ _) hs)).1, (hσ s (lt_of_le_of_lt (le_max_left _ _) hs)).1]) s (by linarith)))
    (fun s hs => by
      rw [analyticOrderAt_invGamma_eq_poleCount hfo]
      exact (oH' s hs).trans (ord_le hΛ'.1 (differentiable_of_dfin hzb) dH' (max σ σ') (fun s hs => by
        rw [hσ' s (lt_of_le_of_lt (le_max_right _ _) hs), (hσ s (lt_of_le_of_lt (le_max_left _ _) hs)).2]) s (by linarith)))
    v Fv f₀ ⟨hCl, (hCS.2 v hv).2.1, hSat v hv, hMv.2, fun τ => (hwf ℝ volume m (-1) GeneralLinearForms.Proofs₂.SelfDualMeasureReal.sdR (by norm_num) (L τ)).1 (Fv τ) (hMv.1 τ)⟩
    hMv.1 hf₀

end GeneralLinearForms.Proofs₂.PoleCountConverseStep
