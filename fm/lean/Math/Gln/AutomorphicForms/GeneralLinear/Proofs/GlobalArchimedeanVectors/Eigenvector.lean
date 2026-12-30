import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.HermitianKernel
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.HaarInversion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_vec
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions
open GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SliceMeasureIntegration → ConverseTheoremPreliminaries.St_hs → SmoothVectors₃.LevelEigenspaceClosed → ClassAdmissibility.ClassInnerProductProperties → KernelsHeckeCharacters.GodementBound → KernelsHeckeCharacters.St_sa2 → ClassicalMaassForms.St_Etw → ClassicalMaassForms.TwistFixedByPositiveScalars → LocalZetaFunction.ClassNonemptyWithParameters → LocalZetaFunction.CommutingJointEigenvector → ArchimedeanModels.LevelKernelWithSmallSupportExists → ArchimedeanModels.CapelliCommutesWithRightTranslation → ArchimedeanModels.CapelliOperatorPolynomial → PoincareParseval.AllPlaceFactorProperties → ArchimedeanBounds.HaarMeasureAndTestFunctionsExist → ArchimedeanBounds.St_der → ArchimedeanBounds.TestFunctionConvolutionTransfer → GlobalArchimedeanVectors.ArchimedeanConvolutionPreservesLevel → GlobalArchimedeanVectors.St_vec := by
  intro b slz hs hsp ipT god sa2 Etw EtwZ clne jev kerM hK hP hpc hm der kp cjC k _ _ _ 𝕜 _ P f hI hE
  have A := hpc k 𝕜 P f.n
  have fin := (slz k f.n f.pos).1
  have hj : Measurable (P.j : GL (Fin f.n) 𝕜 → G k f.n) := A.cont.1.measurable
  obtain ⟨φ₀, hcl⟩ : ∃ φ, InCuspidalClass f φ := by
    have h1 : {v | ¬ ∃ a, Sat v f.φ a}.Finite := hE
    have h2 : ∀ v, ∃ a, (∃ a, Sat v f.φ a) → Sat v f.φ a := fun v => by
      by_cases e : ∃ a, Sat v f.φ a
      · exact e.imp fun _ h _ => h
      · exact ⟨0, fun h => absurd h e⟩
    choose a ha using h2
    obtain ⟨φ, -, h, -⟩ := clne k f h1.toFinset a fun v hv => ha v (by simpa using hv)
    exact ⟨φ, h⟩
  obtain ⟨φ, rfl⟩ := exists_boundedContinuous_of_cuspForm hcl.1
  obtain ⟨η, S, a, M, h1, hM, hL, h4⟩ := cl_data b f _ hcl
  obtain ⟨V, hVc, hV⟩ := (hsp k f.n η S Set.univ a M fun v hv => (h1.2.2 v hv).1).1
  obtain ⟨u₀, hu₀⟩ := EtwZ k ⟨f.n, f.pos, φ, hcl.1⟩
  have hz : ∀ w ∈ V, IsPositiveScalarInvariant (ClassicalMaassForms.tw u₀ w) := fun w hw => central_invariant_twist (b.om k _) hcl.1.ne h1.2.1 hu₀ ((hV w).1 hw).1.2.1
  have cl : ∀ w : V, w ≠ 0 → InCuspidalClass f w.1 := fun w h0 => h4 w.1 M ((hV _).1 w.2).1 hM ((hV _).1 w.2).2 fun e => h0 (Subtype.ext (DFunLike.coe_injective e))
  have adj : ∀ w w' : V, ∀ y, ip (fun g => w.1 (g * y)) w'.1 = ip w.1 fun g => w'.1 (g * y⁻¹) := fun w w' y => by
    by_cases e : w = 0
    · subst e; simp [ip]
    by_cases e' : w' = 0
    · subst e'; simp [ip]
    exact (ipT k f _ _ (cl w e) (cl w' e')).2.1 y
  have pos : ∀ w : V, w ≠ 0 → ip w.1 w.1 ≠ 0 := fun w h => (ipT k f _ _ (cl w h) (cl w h)).2.2
  have inv : ∀ w : V, ∀ y, ∫ g, ‖w.1 (g * y)‖ ∂mu0 k f.n = ∫ g, ‖w.1 g‖ ∂mu0 k f.n := fun w y => by
    have t2 := (Etw k f.n u₀ w.1).2.1
    have := (sa2 k f.n (fun g => (‖w.1 g‖ : ℂ)) 1 f.pos (continuous_ofReal.comp w.1.continuous.norm) (fun γ g h => by beta_reduce; rw [((hV _).1 w.2).1.1.1 γ g h])
      (fun x g => by beta_reduce; rw [← t2, hz _ w.2 x g, t2]) (w.1.integrable _).norm.ofReal (fun _ _ _ => rfl) fun _ _ => rfl).1 y
    simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one, integral_complex_ofReal] at this
    exact ofReal_injective this
  obtain ⟨⟨ν, hν⟩, hm2⟩ := hm 𝕜 f.n
  have := sf hν
  have := hν.2.2
  have := hν.1
  have : BorelSpace (GL (Fin f.n) 𝕜) := ⟨rfl⟩
  have hR : ∀ β (h : IsTestFunction₂ β), ∃ R : V →ₗ[ℂ] V, ∀ x, (R x).1 = cb (cci hν h.1) hj x.1 := fun β h => exOp _ hj V fun w hw => by
    obtain ⟨w', e, l1, l2, -⟩ := (cjC k 𝕜 P f.n ν β hI hν h.1).1 w
    have e' : cb (cci hν h.1) hj w = w' := DFunLike.coe_injective e.symm
    rw [e']; exact (hV _).2 ⟨l2 _ _ _ ((hV w).1 hw).1, l1 _ ((hV w).1 hw).2⟩
  choose R hR using hR
  have hR' : ∀ β h (x : V), ⇑(R β h x).1 = AdaptedFunctions.cj ν P.j β x.1 := fun β h x => by rw [hR]; rfl
  have ct : ∀ (x : V) g, Continuous fun y => x.1 (g * P.j y) := fun x g => x.1.continuous.comp (continuous_const.mul A.cont.1)
  let φV : V := ⟨φ, (hV _).2 ⟨h1, hL⟩⟩
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hcl.1.ne
  have hg : φ g₀ ≠ 0 := hg₀
  obtain ⟨κ, hκ, κ1, κ2, κ3⟩ := hm2 ν hν {x | ‖φ (g₀ * P.j x) - φ g₀‖ < ‖φ g₀‖ / 2}
    ((isOpen_lt ((ct φV g₀).sub continuous_const).norm continuous_const).mem_nhds (by simp [hg, φV]))
  have ψ0 : R _ hκ φV ≠ 0 := fun e => by
    have h := congrFun (hR' _ hκ φV) g₀
    rw [e] at h
    refine ne0 (w := κ) (by simpa using (cci hν hκ.1).re) (fun x => (κ1 x).1) (by rw [κ3]; exact one_pos) hg (itg (cci hν hκ.1) hj φ g₀)
      (fun x hx => (κ2 (subset_tsupport _ hx)).le) h.symm
  obtain ⟨α, hα, C, hC0, αs, αV, α0⟩ := mid b hsp Etw kerM god f.pos V hV hz _ (R _ hκ φV).2 (pos _ ψ0)
  obtain ⟨Am, hAm⟩ := exOp hα measurable_id V fun w hw => (αV w hw).1
  have := (b.unimodular₂ k f.n).1
  have : (Measure.haar : Measure (G k f.n)).IsInvInvariant := GeneralLinearForms.Proofs₂.ConvolutionSelfAdjoint.inv_of_right _
  have sR : ∀ x y : V, ip (R _ hκ x).1 y.1 = ip x.1 (R _ hκ y).1 := fun x y => by
    rw [hR, hR]; exact ip_cb_left_eq_ip_cb_right _ hj (fun t => by rw [(κ1 t).2, conj_ofReal]) _ _ (adj x y)
  have sA : ∀ x y : V, ip (Am x).1 y.1 = ip x.1 (Am y).1 := fun x y => by
    rw [hAm, hAm]; exact ip_cb_left_eq_ip_cb_right (j := MonoidHom.id _) hα measurable_id αs _ _ (adj x y)
  have swap : ∀ {u β β' γ γ'} (h : IsCapelliTestPair ν u β β') (h' : IsCapelliTestPair ν u γ γ') (x : V), R _ h.2.1 (Am (R _ h'.1 x)) = R _ h.1 (Am (R _ h'.2.1 x)) := fun h h' x => by
    refine Subtype.ext (BoundedContinuousFunction.ext fun g => ?_)
    rw [hR, hAm, hR _ h.1, hAm, cb_cb_apply_eq_iterated_integral, cb_cb_apply_eq_iterated_integral, hR', hR']
    refine integral_congr_ae (.of_forall fun y => congrArg (α y * ·) ?_)
    exact congrFun (convolution_translate_swap P.j der hK hν h h' (ct x) y _ _ (A.off.2.2.2.2 y) fun z => A.commuteOfProjEqOne _ z (A.off.2.1 y)) g
  let B : Module.End ℂ V := R _ hκ ∘ₗ Am ∘ₗ R _ hκ
  have sB : ∀ x y : V, ip (B x).1 y.1 = ip x.1 (B y).1 := fun x y => (sR _ _).trans ((sA _ _).trans (sR _ _))
  have I0 : 0 ≤ ∫ x, ‖(κ x : ℂ)‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨hfd, hzero⟩ := hs (G k f.n) (mu0 k f.n) V B ((∫ x, ‖(κ x : ℂ)‖ ∂ν) * (C * ∫ x, ‖(κ x : ℂ)‖ ∂ν)) hVc (fun x => by
    show ‖(R _ hκ (Am (R _ hκ x))).1‖ ≤ _
    rw [hR, hAm, mul_assoc, mul_assoc]
    refine (norm_convolution_le _ _ _).trans (mul_le_mul_of_nonneg_left ((αV _ (R _ hκ x).2).2.trans (mul_le_mul_of_nonneg_left ?_ hC0)) I0)
    rw [hR]; exact integral_norm_cb_le _ _ hj _ (inv x)) sB
  have B0 : B φV ≠ 0 := fun e => α0 (by
    rw [← hAm, ← sR]
    show ip (B φV).1 _ = 0
    rw [e]; simp [ip])
  obtain ⟨c, hc0, e, he, hne⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∃ e ∈ Module.End.eigenspace B c, ∫ x, φV.1 x * conj (e.1 x) ∂mu0 k f.n ≠ 0 := by
    by_contra h
    push Not at h
    exact pos _ B0 (by rw [← sB, hzero φV h]; simp [ip])
  choose κ' hκ' using fun u => exists_capelliTestPair kp hν u hκ
  let D : ℂ → Module.End ℂ V := fun u => R _ (hκ' u).2.1 ∘ₗ (c⁻¹ • (Am ∘ₗ R _ hκ))
  have E1 : ∀ x ∈ B.eigenspace c, x = R _ hκ (c⁻¹ • Am (R _ hκ x)) := fun x hx => by
    rw [map_smul]
    exact ((congrArg (c⁻¹ • ·) (Module.End.mem_eigenspace_iff.1 hx)).trans (inv_smul_smul₀ hc0 x)).symm
  have E2 : ∀ x ∈ B.eigenspace c, SmoothAt P.j x.1 ∧ ∀ u, capelli P.j u x.1 = (D u x).1 := fun x hx => by
    have e1 : ⇑x.1 = AdaptedFunctions.cj ν P.j (fun t => (κ t : ℂ)) (c⁻¹ • Am (R _ hκ x) : V).1 := by rw [← hR' _ hκ, ← E1 x hx]
    refine ⟨by rw [e1]; exact sm1 P.j der hν hκ (ct _), fun u => ?_⟩
    rw [e1, p2 P.j (hκ' u) (ct _), ← hR' _ (hκ' u).2.1]; rfl
  have E3 : ∀ u, ∀ x ∈ B.eigenspace c, R _ hκ (D u x) = R _ (hκ' u).2.1 x := fun u x hx => Subtype.ext (DFunLike.coe_injective (by
    rw [hR', hR', p1 P.j (hκ' u) (E2 x hx).1, (E2 x hx).2]))
  have E0 : ∀ u x, D u x = c⁻¹ • R _ (hκ' u).2.1 (Am (R _ hκ x)) := fun u x => map_smul (R _ (hκ' u).2.1) c⁻¹ (Am (R _ hκ x))
  have E4 : ∀ u, ∀ x ∈ B.eigenspace c, D u x ∈ B.eigenspace c := fun u x hx => Module.End.mem_eigenspace_iff.2 (by
    show R _ hκ (Am (R _ hκ (D u x))) = _
    rw [E3 u x hx, E0, smul_inv_smul₀ hc0]
    exact (swap (hκ' u) (hκ' u) x).symm)
  obtain ⟨x, hx, hx0, d, hd⟩ := joint jev B c D (hfd c hc0) e he (fun z => hne (by rw [z]; simp)) E4 fun u' u x hx => by
    obtain ⟨κ'', h2⟩ := exists_capelliTestPair kp hν u' (hκ' u).2.1
    have e1 : D u' (D u x) = R _ h2.2.1 (c⁻¹ • Am (R _ hκ x)) := Subtype.ext (DFunLike.coe_injective (by
      rw [← (E2 _ (E4 u x hx)).2, hR', ← p2 P.j h2 (ct _), ← hR' _ h2.1]; rfl))
    rw [e1, E0 u, E3 u' x hx, map_smul]
    exact congrArg (c⁻¹ • ·) (swap h2 (hκ' u') x)
  obtain ⟨l, hl⟩ := infAt P.j hP (cl x hx0).1.ne (E2 x hx).1 d fun u g => by rw [(E2 x hx).2, hd]; rfl
  exact ⟨x.1, l, cl x hx0, hl⟩

end GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_vec
