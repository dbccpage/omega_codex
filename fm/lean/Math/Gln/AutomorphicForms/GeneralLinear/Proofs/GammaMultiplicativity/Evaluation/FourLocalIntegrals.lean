import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Evaluation.HalfPlaneBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.GammaMultiplicativityPair (small_level_mono_of_norm_le pack q_gt)

namespace GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem atT (hcmp : St_cmp) (hthl : InvolutionPreservesLocalWhittaker) (hTl : RamifiedTwistLocalIntegralEntire) (l : Pl k) (c : k) (ϖ : (l.adicCompletion k)ˣ) (t : l.adicCompletion k)
    (μ : GL (Fin (m + 1)) (l.adicCompletion k) →₀ ℂ) (V : ℂ) (χ : (Ad k)ˣ →* ℂ) (sh : GL (Fin (m + 1)) (l.adicCompletion k) → ℂ)
    (sh' : GL (Fin m) (l.adicCompletion k) → ℂ) (hc0 : c ≠ 0) (hm : 0 < m) (hϖ : Unif l ϖ) (hcut : LocalIntegralIsConstantMultiple l ϖ c t μ V) (hχ : IsChar χ)
    (hr : Ram l m χ ∧ Ram l m (ci χ)) (hsm : ∀ x : (l.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu χ l x = 1)
    (h1 : IsLocalWhittakerType l c sh) (h2 : Sph l sh) (h3 : sh 1 = 1) (h1' : IsLocalWhittakerType l (-c) sh') (h2' : Sph l sh') (h3' : sh' 1 = 1) :
    ∃ j j' : ℂ → ℂ, Differentiable ℂ j ∧ Differentiable ℂ j' ∧ ∀ s,
      LocalTorusSeries l ϖ (lf l (act μ sh) (act (Finsupp.single 1 1) sh') (cu χ l) s) = V ∧
      LocalTorusSeries l ϖ (lf l (act μ sh ∘ th) (act (Finsupp.single 1 1) sh' ∘ th) (cu (ci χ) l) s) = j s ∧
      LocalTorusSeries l ϖ (lf l (act (μ.mapDomain transposeInverse₃) sh) (act (Finsupp.single 1 1) sh') (cu χ l) s) = j' s ∧
      LocalTorusSeries l ϖ (lf l (act (μ.mapDomain transposeInverse₃) sh ∘ th) (act (Finsupp.single 1 1) sh' ∘ th) (cu (ci χ) l) s) = V := by
  obtain ⟨a1, -, -, a4, a5⟩ := hthl k l (m + 1) c t sh
  obtain ⟨b1, -, -, b4, -⟩ := hthl k l m (-c) t sh'
  obtain ⟨j, dj, hj⟩ := hTl k l m c ϖ (sh ∘ th) (sh' ∘ th) (ci χ) (μ.mapDomain transposeInverse₃) (Finsupp.single 1 1) hc0 hm hϖ (a1 h1) (a4 h2) (b1 h1') (b4 h2') (char_ci hχ) hr.2
  obtain ⟨j', dj', hj'⟩ := hTl k l m c ϖ sh sh' χ (μ.mapDomain transposeInverse₃) (Finsupp.single 1 1) hc0 hm hϖ h1 h2 h1' h2' hχ hr.1
  have e1 : act μ sh ∘ th = act (μ.mapDomain transposeInverse₃) (sh ∘ th) := by
    have := a5 (μ.mapDomain transposeInverse₃)
    rwa [map_tt] at this
  have v1 : (sh ∘ th) 1 = 1 := by
    have := h2 _ (theta_one_mem_maximalCompact hcmp l) 1
    rw [one_mul] at this
    exact this.trans h3
  have v1' : (sh' ∘ th) 1 = 1 := by
    have := h2' _ (theta_one_mem_maximalCompact hcmp l) 1
    rw [one_mul] at this
    exact this.trans h3'
  refine ⟨j, j', dj, dj', fun s => ⟨?_, ?_, hj' s, ?_⟩⟩
  · rw [act_one, hcut.2 sh sh' _ s h1 (sml_of_sph h2 t) h1' (sml_of_sph h2' t) fun x _ hx => hsm x hx, h3, h3']; ring
  · rw [e1, ← hj s, act_one, act_one]
  · rw [a5 μ, act_one, hcut.2 (sh ∘ th) (sh' ∘ th) _ s (a1 h1) (sml_of_sph (a4 h2) t) (b1 h1') (sml_of_sph (b4 h2') t)
      (fun x _ hx => by rw [cu_ci_eq_inv, hsm x hx, inv_one]), v1, v1']; ring

theorem atV (hb : St_bas) (hcmp : St_cmp) (hthl : InvolutionPreservesLocalWhittaker) (hactl : TranslatesPreserveLocalWhittaker) (hLz : LocalSeriesHolomorphicExtension) (v : Pl k) (c : k) (ϖ : (v.adicCompletion k)ˣ) (t₀ : v.adicCompletion k)
    (μ : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ) (V : ℂ) (χ : (Ad k)ˣ →* ℂ) (ζ : ℂ) (w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ)
    (w' : GL (Fin m) (v.adicCompletion k) → ℂ) (hc0 : c ≠ 0) (hm : 0 < m) (hϖ : Unif v ϖ) (ht0 : t₀ ≠ 0) (hcut : LocalIntegralIsConstantMultiple v ϖ c t₀ μ V) (hχ : IsUnramifiedWithValueAt χ v ζ) (hζ : ‖ζ‖ = 1)
    (h1 : IsLocalWhittakerType v c w) (h2 : IsCongruenceRightInvariant v t₀ w) (h3 : Mgl v w) (h1' : IsLocalWhittakerType v (-c) w') (h2' : IsCongruenceRightInvariant v t₀ w') (h3' : Mgl v w') :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      LocalTorusSeries v ϖ (lf v (act μ w) (act (Finsupp.single 1 1) w') (cu χ v) s) = V * w 1 * w' 1 ∧
      LocalTorusSeries v ϖ (lf v (act μ w ∘ th) (act (Finsupp.single 1 1) w' ∘ th) (cu (ci χ) v) s) = LocalPairPowerSeries v ϖ (act μ w ∘ th) (w' ∘ th) (fun _ => 1) (ζ⁻¹ * (q v : ℂ) ^ (-(s - 1 / 2))) ∧
      LocalTorusSeries v ϖ (lf v (act ((μ.mapDomain transposeInverse₃).mapDomain (· * (th 1)⁻¹)) w) (act (Finsupp.single (th 1)⁻¹ 1) w') (cu χ v) s) =
        LocalPairPowerSeries v ϖ (w3 μ w) (fun h => w' (h * (th 1)⁻¹)) (fun _ => 1) (ζ * (q v : ℂ) ^ (-(s - 1 / 2))) ∧
      LocalTorusSeries v ϖ (lf v (act ((μ.mapDomain transposeInverse₃).mapDomain (· * (th 1)⁻¹)) w ∘ th) (act (Finsupp.single (th 1)⁻¹ 1) w' ∘ th) (cu (ci χ) v) s) = V * w 1 * w' 1 := by
  have E3 : act ((μ.mapDomain transposeInverse₃).mapDomain (· * (th 1)⁻¹)) w = w3 μ w := act_tr _ _ _
  have E3' : act (Finsupp.single (th 1)⁻¹ 1) w' = fun h => w' (h * (th 1)⁻¹) := (GeneralLinearForms.Proofs₂.GammaMultiplicativityPair.act_single _ _).symm
  have E3w : act (Finsupp.single (th 1)⁻¹ 1) w = fun h => w (h * (th 1)⁻¹) := (GeneralLinearForms.Proofs₂.GammaMultiplicativityPair.act_single _ _).symm
  obtain ⟨p1, p2, t1, ht1, ht1le, p3⟩ := pack hactl v (m + 1) c t₀ w μ ht0 h1 h2 h3
  have T1 := hthl k v (m + 1) c t1 (act μ w)
  have T1' := hthl k v m (-c) t1 w'
  obtain ⟨-, ρ₁, -, hρ₁, -, -, hL1⟩ := hLz k v m c ϖ t1 (act μ w ∘ th) (w' ∘ th) hc0 hm hϖ ht1 (T1.1 p1) (T1.2.1 p3) (T1.2.2.1 p2)
    (T1'.1 h1') (T1'.2.1 (small_level_mono_of_norm_le h2' ht1le)) (T1'.2.2.1 h3')
  obtain ⟨r1, r2, -⟩ := pack hactl v (m + 1) c t₀ w (Finsupp.single (th 1)⁻¹ 1) ht0 h1 h2 h3
  obtain ⟨u1, u2, -⟩ := pack hactl v m (-c) t₀ w' (Finsupp.single (th 1)⁻¹ 1) ht0 h1' h2' h3'
  rw [E3w] at r1 r2
  rw [E3'] at u1 u2
  have r3 := smoothOfLevel_mul_inv_maximalCompact hb hcmp h2 (theta_one_mem_maximalCompact hcmp v)
  have u3 := smoothOfLevel_mul_inv_maximalCompact hb hcmp h2' (theta_one_mem_maximalCompact hcmp v)
  obtain ⟨s1, s2, t3, ht3, ht3le, s3⟩ := pack hactl v (m + 1) c t₀ _ (μ.mapDomain transposeInverse₃) ht0 r1 r3 r2
  obtain ⟨-, ρ₂, -, hρ₂, -, -, hL2⟩ := hLz k v m c ϖ t3 (w3 μ w) (fun h => w' (h * (th 1)⁻¹)) hc0 hm hϖ ht3 s1 s3 s2 u1 (small_level_mono_of_norm_le u3 ht3le) u2
  obtain ⟨σ₁, hσ₁⟩ := far (q_gt v) hρ₁
  obtain ⟨σ₂, hσ₂⟩ := far (q_gt v) hρ₂
  have T3 := hthl k v (m + 1) c t₀ (fun g => w (g * (th 1)⁻¹))
  have T3' := hthl k v m (-c) t₀ (fun g => w' (g * (th 1)⁻¹))
  refine ⟨max σ₁ σ₂, fun s hs => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [act_one, hcut.2 w w' _ s h1 h2 h1' h2' fun x hx _ => localCharacter_eq_one_of_norm_eq_one hb hχ x hx]
  · rw [act_one]
    exact hL1 (ci χ) ζ⁻¹ s (chAt_ci_inv hχ) (hσ₁ s (lt_of_le_of_lt (le_max_left _ _) hs) _ (by rw [norm_inv, hζ, inv_one]))
  · rw [E3, E3']
    exact hL2 χ ζ s hχ (hσ₂ s (lt_of_le_of_lt (le_max_right _ _) hs) _ hζ)
  · rw [E3, E3']
    have e : w3 μ w ∘ th = act μ ((fun g => w (g * (th 1)⁻¹)) ∘ th) := T3.2.2.2.2 μ
    rw [e, hcut.2 _ _ _ s (T3.1 r1) (T3.2.1 r3) (T3'.1 u1) (T3'.2.1 u3) fun x hx _ => localCharacter_eq_one_of_norm_eq_one hb (chAt_ci_inv hχ) x hx]
    simp

end GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation
