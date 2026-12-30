import Gln.Functoriality.TensorProducts.RelationToCuspForms.Coefficients
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Z.CuspFormCoefficients
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification EisensteinContinuation.N RankinSelbergTheory RankinSelbergTheory.WhittakerModels ArchimedeanWhittakerTheory.Coef
open ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm IsQuasiCharacter₂ Eqv)
open ArchimedeanWhittakerTheory.GodementSections (CF IsLowerBorelSection μG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (Cc glL)
open UnitaryWhittaker.BlockParameterCone CyclicBaseChange.C.BlockParameterFamily
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
set_option maxHeartbeats 1000000 in
theorem core {π : Cusp K (Fin m)} (hn : 0 < m) (hu : π.Unitary) (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K m)) [ν.IsHaarMeasure] :
    ∃ (D : Dat π) (h : D.s.re = 0) (E1 : URep (RankinSelbergTheory.ArchimedeanGL₃ K m)), JS' E1 (tE D h) ≠ ⊥ ∧ ∀ (x : E1.E) (fx : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ) (a1 a2 a3 : ArchimedeanMatrixAlgebra₂ K m → ℂ),
      Continuous fx → (∀ z' : E1.E, z' ≠ 0 → ∃ (U : E1.E) (F₀ : ArchimedeanMaximalCompact K m → ℂ), Continuous F₀ ∧ ⟪U, z'⟫_ℂ ≠ 0 ∧
        ∀ g, ⟪U, E1.ρ g x⟫_ℂ = ∫ k, F₀ k * fx (kI k * g) ∂μK K m) →
      (glL (AutomorphicRepresentationsGL.RP K) (CP K) m).Test a1 → (glL (AutomorphicRepresentationsGL.RP K) (CP K) m).Test a2 → (glL (AutomorphicRepresentationsGL.RP K) (CP K) m).Test a3 →
      ∫ g, a3 (rI g) • E1.ρ g (∫ g, a2 (rI g) • E1.ρ g (∫ g, a1 (rI g) • E1.ρ g x ∂ν) ∂ν) ∂ν ≠ 0 →
      ∃ (φ : G K m → ℂ) (w : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ) (W : _) (M : Measure (G1 K (Fin m))), IsSmoothBoundedCuspidal φ ∧ Continuous w ∧ w ≠ 0 ∧
        (∀ t : ℂ, Fac false π fun g => t * w g) ∧ (∀ v, W v 1 = 1) ∧
        (∀ g α, ∫ x, a3 (rI x) * PartialWhittakerCoefficient (χb K false) 1 φ (g * x, α) ∂ν = pW w W (g, α)) ∧ IsFiniteMeasure M ∧
        ∀ κ : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ, Integrable κ ν → (∃ y : G K m, ∫ x, κ x * φ (y * (x, 1)) ∂ν ≠ 0) →
          ∃ (η : G1 K (Fin m) → ℂ) (F₀ : ArchimedeanMaximalCompact K m → ℂ), Integrable η M ∧ Continuous F₀ ∧
            (∀ g, ∫ y, φ (y.1 * (g, 1)) * η y ∂M = ∫ k, F₀ k * sm ν a2 (sm ν a1 fx) (kI k * g) ∂μK K m) ∧
            ∫ y, (∫ x, κ x * φ (y.1 * (x, 1)) ∂ν) * η y ∂M ≠ 0 := by
  have hν : ν.IsHaarMeasure := inferInstance
  have sc : ScOf := _root_.RankinSelbergTheory.S1.scOf
  obtain ⟨D, h, W, M, Mm, fm, hL2⟩ := exists_hilbert_model_with_L2_pairing hn hu false ν
  obtain ⟨μ', _, ca⟩ := M.compactApproximateIdentity₂
  obtain ⟨⟨E1, hE⟩, -⟩ := unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (tE D h) μ' ca
  obtain ⟨ip, P⟩ := (unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (tE D h) μ' ca).2 E1 (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  have := E1.nontriv
  obtain ⟨x1, hx1⟩ := exists_ne (0 : E1.E)
  obtain ⟨b0, tb, x0⟩ := ex_t (ν := ν) hx1
  obtain ⟨κ, a0, t0, n0⟩ := M.nz hn hE x0
  have hΛ := M.wf E1 κ
  have F := M.fac sc hn hu (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE) hΛ t0 n0
  obtain ⟨rp, hr⟩ := M.rp
  obtain ⟨lf, l0, hl⟩ := M.core hr sc hn hu hE hΛ t0 n0
  obtain ⟨Φ0, -, e0, -, w0⟩ := hl a0 _ t0
  obtain ⟨-, g2⟩ := fin_fac (b := false) P.adm P.irr ⟨ip, P.pd.1, P.pd.2, P.inv⟩ l0 e0 n0 fun y k => by
    simpa only [inv_one, one_mul] using w0 y 1 k
  obtain ⟨W0, p0, q0⟩ := RankinSelbergTheory.CuspidalMatrixCoefficients.ex_one (b := false) (π := π) fun v => C4.ψf v ▸ (C4.gw (facEx sc) hn hu v).inv
  obtain ⟨y, hy⟩ := g2 W0 p0
  have y0 : ip y y ≠ 0 := fun zz => by
    have := P.pd.1 y (by rintro rfl; simpa [q0] using hy 1)
    rw [zz] at this; exact lt_irrefl _ this
  have y_injective : ∀ v, y.1 v = 0 → v = 0 := fun v hv => by
    have := P.inner_eq y y v v
    rw [hv, inner_zero_left, eq_comm, mul_eq_zero, or_iff_right y0] at this
    exact inner_self_eq_zero.1 this
  refine ⟨D, h, E1, hE, fun x fx a1 a2 a3 cx hcoef t1 t2 t3 n3 => ?_⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = ∫ g, a1 (rI g) • E1.ρ g x ∂ν := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2, X2 = ∫ g, a2 (rI g) • E1.ρ g x' ∂ν := ⟨_, rfl⟩
  rw [← hx'] at n3
  rw [← hX2] at n3
  obtain ⟨Φ, f1, -, f2, f3⟩ := hl a2 x' t2
  rw [← hX2] at f1
  have gd : Gd ν E1 x' := ⟨fun g => a1 (rI g), x, tc t1, hx'⟩
  obtain ⟨w0, hw0⟩ : ∃ w0 : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ, ∀ g, w0 g = W (archimedeanConvolutionOperator ν (tE D h) (fun y => a2 (rI (g⁻¹ * y))) (κ.1 x')) :=
    ⟨_, fun g => rfl⟩
  have cw0 : Continuous w0 := (F.2 a2 x' t2).1.congr fun g => (hw0 g).symm
  have key : ∀ y', ∃ ψ : π.1, IsSmoothBoundedCuspidal ψ.1 ∧ D.i ψ = y'.1 (∫ g, a3 (rI g) • E1.ρ g X2 ∂ν) ∧
      ∀ g k, PartialWhittakerCoefficient (χb K false) 1 ψ.1 (g, k) = sm ν a3 w0 g * lf (IntertwinerRepresentation E1 (tE D h) k y') := fun y' => by
    obtain ⟨ψ, e1, e2⟩ := M.conv _ (tc t3) (Φ y')
    obtain ⟨U, Uo, hU⟩ := (f2 (.inl gd) y').lev
    have hs : IsSmoothBoundedCuspidal (fun g => ∫ x, a3 (rI x) * (Φ y').1 (g * (x, 1)) ∂ν) := sc K m π hn hu ν hν _ (Φ y').2 U Uo hU a3 t3
    have e1' : ψ.1 = fun g => ∫ x, a3 (rI x) * (Φ y').1 (g * (x, 1)) ∂ν := e1
    refine ⟨ψ, by rw [e1']; exact hs, ?_, fun g k => ?_⟩
    · rw [e2, f1, oT_intertwiner_eq_integral y' (tc t3)]
    · have hw := WK_integral_mul_archimedean_convolution (χ := χb K false) (additiveCharacter_property false) ν (η := fun x => a3 (rI x)) (tc t3).1 (tc t3).2
        (φ := (Φ y').1) (π.cont (Φ y').2) 1 (g, k)
      rw [e1']
      refine hw.trans (UnitaryWhittaker.BlockParameterCone.integral_eq_sm_mul ν a3 w0 _ g _ fun x => ?_)
      have e4 : ((g, k) : G K m) * (x, 1) = (g * x, k) := Prod.ext rfl (mul_one k)
      exact (congrArg _ e4).trans ((f3 y' (g * x) k).trans (congrArg (· * _) (hw0 (g * x)).symm))
  obtain ⟨ψ3, -, i3, wk3⟩ := key y
  have wne : sm ν a3 w0 ≠ 0 := fun hw => by
    have z : ψ3 = 0 := Subtype.ext (eq_zero_of_WK_eq_zero hn (additiveCharacter_property false) ψ3.2 fun q => by
      rw [show q = (q.1, q.2) from rfl, wk3, hw]; simp)
    exact n3 (y_injective _ (i3.symm.trans (by rw [z, map_zero])))
  have fac : ∀ t : ℂ, Fac false π fun g => t * sm ν a3 w0 g := fun t W' hW' => by
    obtain ⟨y', hy'⟩ := g2 W' hW'
    obtain ⟨ψ, s, -, wk⟩ := key (t • y')
    refine ⟨ψ.1, ψ.2, s, funext fun q => (wk q.1 q.2).trans ?_⟩
    rw [map_smul, map_smul, hy' q.2, smul_eq_mul, pW]
    ring
  refine ⟨(Φ y).1, sm ν a3 w0, W0, Mm, f2 (.inl gd) y, continuous_smoothing ν t3 cw0, wne, fac, q0, fun g α => ?_, fm, ?_⟩
  · exact UnitaryWhittaker.BlockParameterCone.integral_eq_sm_mul ν a3 w0 _ g _ fun x => (f3 y (g * x) α).trans (congrArg₂ (· * ·) (hw0 (g * x)).symm (hy α))
  refine kap D h hL2 y.1 y.2.1 y0 (P.inner_eq y y) (f2 (.inl gd) y) (f1 y) fun z' hz' => ?_
  obtain ⟨U, F₀, cF, Uz, hU⟩ := hcoef z' hz'
  refine ⟨U, F₀, cF, Uz, ?_⟩
  rw [hX2]
  refine coef_step cF (continuous_smoothing ν t1 cx) t2 ?_
  rw [hx']
  exact coef_step cF cx t1 hU
theorem rc_one {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (κ h : Fn 𝕜 n) : RightConvolution₅ κ h 1 = ∫ x, κ x * h x ∂μG 𝕜 n := by simp only [RightConvolution₅, one_mul]
theorem rightConvolution_triple_smoothing (hV : LocalConvolutionProperties) {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {κ κ1 κ2 κ3 : Fn 𝕜 n} (c : Cc κ) (c1 : Cc κ1) (c2 : Cc κ2) (c3 : Cc κ3) :
    ∃ κb κc, Cc κb ∧ Cc κc ∧ ∀ W, Continuous W → RightConvolution₅ κ2 (RightConvolution₅ κ1 (RightConvolution₅ κ W)) = RightConvolution₅ κb W ∧ RightConvolution₅ κ3 (RightConvolution₅ κb W) = RightConvolution₅ κc W := by
  obtain ⟨κa, ca, ea⟩ := (hV 𝕜 n κ c).2 κ1 c1
  obtain ⟨κb, cb, eb⟩ := (hV 𝕜 n κa ca).2 κ2 c2
  obtain ⟨κc, cc, ec⟩ := (hV 𝕜 n κb cb).2 κ3 c3
  exact ⟨κb, κc, cb, cc, fun W h => ⟨by rw [ea W h, eb W h], ec W h⟩⟩
theorem cuspFormRelation_false (hK : LeftKFiniteKernelExists) (hV : LocalConvolutionProperties) (hT : TensorKernelsAndBumps) (hL : KernelIdentityOnLine) : LinkB false := by
  intro K _ _ m π CR eR CC eC hm hu hCR hCC
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hS := RankinSelbergTheory.Main.ms K (n + 1) π hm hu
  have hR : ∀ w, ∃ (β : SymplecticTransfer.Blocks (n + 1)) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ), (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧
      (Antitone fun i => (a i).2) ∧ (∀ i, |(a i).2| < 1 / 2) ∧ π.parR w = Finset.univ.val.map a ∧ Maps (jR w) (realStandardModule β a ε) π.1 := fun w => by
    have p := (LocalHarmonicAnalysis.parR_iff π w _).2 rfl
    obtain ⟨β, a, ε, h1, h2, h3, h4⟩ := id p
    exact ⟨β, a, ε, h1, h2, fun i => hS.1 w _ p _ (by rw [h3]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)), h3, h4⟩
  have hC : ∀ w, ∃ a : Fin (n + 1) → ℤ × ℂ, (Antitone fun i => (a i).2.re) ∧ (∀ i, |(a i).2.re| < 1 / 2) ∧ π.parC w = Finset.univ.val.map a ∧
      Maps (jC w) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2)) π.1 := fun w => by
    have p := (LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl
    obtain ⟨a, h2, h3, h4⟩ := id p
    exact ⟨a, h2, fun i => hS.2 w _ p _ (by rw [h3]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)), h3, h4⟩
  choose β a ε h1 h2 h0 hP hM using hR
  choose z hz2 hz hQ hMz using hC
  refine ⟨fun w => eB (β w) (a w) (ε w), fun w i => (z w i).1, fun w => kB (β w) (a w),
    (fun w i => CyclicBaseChange.C.BlockParameterFamily.cB (β w) (a w) i, fun w i => (z w i).2), fun w i h => exists_succ_kB_eq_zero (h1 w) h, fun v i j h hj => eB_add_kB_parity (h1 v) h hj,
    ⟨fun v i j l => ?_, hz2⟩, fun i => ⟨fun v => ?_, fun v => hz v i⟩, fun v => (hP v).trans (blockRealParameter_eq_map (h1 v)).symm, fun v => hQ v,
    fun dR 𝒞R lamR dC 𝒞C lamC LR LC => ?_⟩
  · show (CyclicBaseChange.C.BlockParameterFamily.cB (β v) (a v) (st (kB (β v) (a v)) j)).re ≤ (CyclicBaseChange.C.BlockParameterFamily.cB (β v) (a v) (st (kB (β v) (a v)) i)).re
    rw [re_cB_eq_snd, re_cB_eq_snd, st_blk (h1 v), st_blk (h1 v)]
    exact h2 v ((β v).mono l)
  · show |(CyclicBaseChange.C.BlockParameterFamily.cB (β v) (a v) (st (kB (β v) (a v)) i)).re| < 1 / 2
    rw [re_cB_eq_snd]
    exact h0 v _
  let ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K (n + 1)) := Measure.haar
  have hν : ν.IsHaarMeasure := inferInstance
  obtain ⟨D, h, E1, hE, C⟩ := core hm hu ν
  choose AR cR cR0 hAR mR using fun w => RankinSelbergTheory.RankinSelbergArchimedeanGL2.exists_arch_unitary_hom_ne_bot_and_maps (plR w) D h (M := realStandardModule (β w) (a w) (ε w))
    (by rw [AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span]; exact Loc.isLieKModule_span_standard) (hM w)
  choose AC cC cC0 hAC mC using fun w => RankinSelbergTheory.RankinSelbergArchimedeanGL2.exists_arch_unitary_hom_ne_bot_and_maps (plC w) D h AutomorphicRepresentationsGL.Loc.isGK_span_prin (hMz w)
  choose φR mφR κR cκR lR xR xR0 cFR eFR kR using fun w => exists_matrixCoefficient_eq_pairing hK (LR w) (cR0 w) (by
    simp only [hCR]; exact standardQuotientOfPrincipalSeries_holds _ _ _ _ _ (h1 w) (mR w))
  choose φC mφC κC cκC lC xC xC0 cFC eFC kC using fun w => exists_matrixCoefficient_eq_pairing hK (LC w) (cC0 w) (by
    simp only [hCC]; exact span_principalSeriesKFinite (fun i => chC (z w i).1 (z w i).2) ▸ mC w)
  have h0' : ∀ i, BoundedIntertwiners (ArchimedeanFactorRep AR AC i) (ur E1) (jj pS i) ≠ ⊥ := fun i => match i with
    | .inl w => by rw [jjR]; exact hom_down StrongMultiplicityOne₂.flI.toGen2 hE (hAR w)
    | .inr w => by rw [jjC]; exact hom_down StrongMultiplicityOne₂.flI.toGen2 hE (hAC w)
  obtain ⟨x, x0, hcoef⟩ := exists_matrixCoefficient_eq_integral h0' (fun w => ⟨xR0 w, kR w⟩) fun w => ⟨xC0 w, kC w⟩
  obtain ⟨⟨c, c0, ten⟩, bump⟩ := hT K (n + 1) ν hν
  have cv := fun {𝕜 : Type} [RCLike 𝕜] {κ : Fn 𝕜 (n + 1)} (h : Cc κ) => (hV 𝕜 _ κ h).1
  have clR := fun w => cv (cκR w) _ ((LR w).pf _ (mφR w)).2
  have clC := fun w => cv (cκC w) _ ((LC w).pf _ (mφC w)).2
  obtain ⟨a1, κ1, κ1', t1, e1, p1, q1, n1⟩ := bump E1 x _ _ x0 (fun w => ⟨clR w, lR w⟩) fun w => ⟨clC w, lC w⟩
  obtain ⟨a2, κ2, κ2', t2, e2, p2, q2, n2⟩ := bump E1 _ _ _ n1 (fun w => ⟨cv (p1 w).1 _ (clR w), (p1 w).2⟩)
    fun w => ⟨cv (q1 w).1 _ (clC w), (q1 w).2⟩
  obtain ⟨a3, κ3, κ3', t3, e3, p3, q3, n3⟩ := bump E1 _ _ _ n2 (fun w => ⟨cv (p2 w).1 _ (cv (p1 w).1 _ (clR w)), (p2 w).2⟩)
    fun w => ⟨cv (q2 w).1 _ (cv (q1 w).1 _ (clC w)), (q2 w).2⟩
  choose κb κc cb cc eb using fun w => rightConvolution_triple_smoothing hV (cκR w) (p1 w).1 (p2 w).1 (p3 w).1
  choose κb' κc' cb' cc' eb' using fun w => rightConvolution_triple_smoothing hV (cκC w) (q1 w).1 (q2 w).1 (q3 w).1
  obtain ⟨φ, w, W, M, sφ, cw, w0, fac, W1, hrep, fM, hη⟩ := C x _ a1 a2 a3 (GlobalIntegrand.continuous_pur cFR cFC) hcoef t1 t2 t3 n3
  obtain ⟨Fk, kr, F₀, C₀, hkm, hkd, hkW, hF₀, hwe⟩ := rep' (π := π) ArchimedeanWhittakerTheory.Ker.kerT ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.injC hν sφ t3 cw w0 W1 hrep fM hη
  have pR := fun v => ((LR v).pf _ (mφR v)).1
  have pC := fun v => ((LC v).pf _ (mφC v)).1
  have cJR : ∀ v, Continuous fun y => (φR v).1 0 (Jn (n + 1) ℝ * y) := fun v => ((pR v).sec 0).1.comp (continuous_const.mul continuous_id)
  have cJC : ∀ v, Continuous fun y => (φC v).1 0 (Jn (n + 1) ℂ * y) := fun v => ((pC v).sec 0).1.comp (continuous_const.mul continuous_id)
  have cVR : ∀ v, Continuous ((φR v).2 0) := fun v => (pR v).fam.cont.comp (Continuous.prodMk_right 0)
  have cVC : ∀ v, Continuous ((φC v).2 0) := fun v => (pC v).fam.cont.comp (Continuous.prodMk_right 0)
  have line := hL K n CR eR CC eC _ _ (fun v i => (wr (eB (β v) (a v) (ε v)) (kB (β v) (a v)) (CyclicBaseChange.C.BlockParameterFamily.cB (β v) (a v)) i).2, fun v i => (z v i).2)
    dR dC _ _ _ _ κb κb' ν a3 kr Fk F₀ hCR hCC hν (fun v => ⟨(LR v).anti, pR v, cb v⟩) (fun v => ⟨(LC v).anti, pC v, cb' v⟩) t3 hkm hkd hkW hF₀
  set S := archimedeanPureTensor (fun v => upS (κb v) ((φR v).1 0)) fun v => upS (κb' v) ((φC v).1 0) with hSd
  have eS : sm ν a2 (sm ν a1 (archimedeanPureTensor (fun v => upS (κR v) ((φR v).1 0)) fun v => upS (κC v) ((φC v).1 0))) = fun g => c * c * S g := by
    have s1 : sm ν a1 (archimedeanPureTensor (fun v => upS (κR v) ((φR v).1 0)) fun v => upS (κC v) ((φC v).1 0)) = fun g => c *
        archimedeanPureTensor (fun v => RightConvolution₅ (κ1 v) (upS (κR v) ((φR v).1 0))) (fun v => RightConvolution₅ (κ1' v) (upS (κC v) ((φC v).1 0))) g := funext fun g => by
      rw [← ten _ _ _ _ g (fun v => ⟨(p1 v).1.1, cFR v⟩) fun v => ⟨(q1 v).1.1, cFC v⟩]
      simp only [sm, RightConvolution₃, e1]
    funext g
    have s2 := ten κ2 _ κ2' _ g (fun v => ⟨(p2 v).1.1, cv (p1 v).1 _ (cFR v)⟩) fun v => ⟨(q2 v).1.1, cv (q1 v).1 _ (cFC v)⟩
    simp only [upS, fun v => (eb v _ (cJR v)).1, fun v => (eb' v _ (cJC v)).1] at s2
    rw [s1, mul_assoc, hSd]
    simp only [upS]
    rw [← s2]
    simp only [sm, RightConvolution₃, e2, mul_left_comm _ c, integral_const_mul]
  have eV : ∀ g, RightConvolution₃ ν (fun x => a3 (rI x)) (archimedeanPureTensor (fun v => RightConvolution₅ (κb v) ((φR v).2 0)) fun v => RightConvolution₅ (κb' v) ((φC v).2 0)) g =
      c * archimedeanPureTensor (fun v => RightConvolution₅ (κc v) ((φR v).2 0)) (fun v => RightConvolution₅ (κc' v) ((φC v).2 0)) g := fun g => by
    have := ten κ3 _ κ3' _ g (fun v => ⟨(p3 v).1.1, cv (cb v) _ (cVR v)⟩) fun v => ⟨(q3 v).1.1, cv (cb' v) _ (cVC v)⟩
    simp only [fun v => (eb v _ (cVR v)).2, fun v => (eb' v _ (cVC v)).2] at this
    rw [← this, funext e3]
  have eW : ∀ g, w g = C₀ * (c * c) * ∫ x, kr g x * ArchimedeanHeightBounds.cF F₀ S x ∂ν := fun g => by
    rw [hwe, eS]
    generalize c * c = c2
    have e : ∀ x, kr g x * ArchimedeanHeightBounds.cF F₀ (fun g => c2 * S g) x = c2 * (kr g x * ArchimedeanHeightBounds.cF F₀ S x) := fun x => by
      simp only [ArchimedeanHeightBounds.cF, mul_left_comm _ c2, integral_const_mul]
    simp only [e, integral_const_mul, mul_assoc]
  obtain ⟨g', hg'⟩ := Function.ne_iff.1 w0
  refine ⟨fun v => RightConvolution₅ (κc v) ((φR v).2 0), fun v => RightConvolution₅ (κc' v) ((φC v).2 0),
    fun v => ⟨_, mφR v, _, (cc v).1, (cc v).2, ?_, rfl⟩, fun v => ⟨_, mφC v, _, (cc' v).1, (cc' v).2, ?_, rfl⟩, ?_⟩
  · have := (p3 v).2
    rwa [(eb v _ ((LR v).pf _ (mφR v)).2).1, (eb v _ ((LR v).pf _ (mφR v)).2).2, rc_one] at this
  · have := (q3 v).2
    rwa [(eb' v _ ((LC v).pf _ (mφC v)).2).1, (eb' v _ ((LC v).pf _ (mφC v)).2).2, rc_one] at this
  · convert fac (archimedeanPureTensor (fun v => RightConvolution₅ (κc v) ((φR v).2 0)) (fun v => RightConvolution₅ (κc' v) ((φC v).2 0)) g' / w g') using 1
    funext g
    have := line g g'
    rw [eV, eV] at this
    have hg : w g' ≠ 0 := hg'
    rw [div_mul_eq_mul_div, eq_div_iff hg, eW g, eW g']
    refine mul_left_cancel₀ c0 ?_
    linear_combination (-(C₀ * (c * c))) * this
end FontaineMazurTheory.Z.CuspFormCoefficients
theorem FontaineMazurTheory.Z.cuspFormRelation_of_kernels (hK : FontaineMazurTheory.Z.LeftKFiniteKernelExists) (hV : FontaineMazurTheory.Z.LocalConvolutionProperties) (hT : FontaineMazurTheory.Z.TensorKernelsAndBumps) (hL : FontaineMazurTheory.Z.KernelIdentityOnLine) (hF : FontaineMazurTheory.Z.SignChangeOfCuspFormRelation) : FontaineMazurTheory.Z.LinkT :=
  FontaineMazurTheory.Z.cuspFormRelation_of_signChange (FontaineMazurTheory.Z.CuspFormCoefficients.cuspFormRelation_false hK hV hT hL) hF
