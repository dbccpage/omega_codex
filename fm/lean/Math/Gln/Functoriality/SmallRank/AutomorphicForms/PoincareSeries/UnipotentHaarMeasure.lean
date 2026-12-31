import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Equivariance
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.AbstractUnfolding
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AbstractUnfolding
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ : ℝ} {σ0 : Sigma0 F S0 n κ}
variable (S0) in
def radEquiv (wt : Fin n ⊕ Fin n → ℤ) : (((InfinitePlace F → unipotentRadicalSp wt ℝ) ×
    ((v : S0) → unipotentRadicalSp wt (Fv F v.1))) × unipotentRadicalSp wt (Af F S0)) ≃ₜ* adelicUnipotentRadicalSp (F := F) S0 wt where
  toFun p := ⟨((fun w => (p.1.1 w).1, fun v => (p.1.2 v).1), p.2.1),
    mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun w => (p.1.1 w).2, fun v => (p.1.2 v).2, p.2.2⟩⟩
  invFun x := ((fun w => ⟨x.1.1.1 w, (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 x.2).1 w⟩, fun v => ⟨x.1.1.2 v, (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 x.2).2.1 v⟩),
    ⟨x.1.2, (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 x.2).2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem integral_adelicUnipotentRadical (wt : Fin n ⊕ Fin n → ℤ) (ν : Measure (adelicUnipotentRadicalSp (F := F) S0 wt)) [ν.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : InfinitePlace F → Sp n ℝ → ℂ) (b : (v : S0) → Sp n (Fv F v.1) → ℂ)
      (φ : FiniteAdelicSymplecticGroup F S0 n → ℂ), ∫ x, (∏ w, a w (x.1.1.1 w)) * (∏ v, b v (x.1.1.2 v)) * φ x.1.2 ∂ν =
      c * ((∏ w, ∫ x : unipotentRadicalSp wt ℝ, a w x.1 ∂haarAny _) * (∏ v, ∫ x : unipotentRadicalSp wt (Fv F v.1), b v x.1 ∂haarAny _) *
        ∫ x : unipotentRadicalSp wt (Af F S0), φ x.1 ∂haarAny _) := by
  let μ := ((Measure.pi fun _ : InfinitePlace F => haarAny (unipotentRadicalSp wt ℝ)).prod
    (Measure.pi fun v : S0 => haarAny (unipotentRadicalSp wt (Fv F v.1)))).prod (haarAny (unipotentRadicalSp wt (Af F S0)))
  have h1 : (Measure.pi fun _ : InfinitePlace F => haarAny (unipotentRadicalSp wt ℝ)).IsHaarMeasure := inferInstance
  have h2 : (Measure.pi fun v : S0 => haarAny (unipotentRadicalSp wt (Fv F v.1))).IsHaarMeasure := inferInstance
  have h3 : ((Measure.pi fun _ : InfinitePlace F => haarAny (unipotentRadicalSp wt ℝ)).prod
    (Measure.pi fun v : S0 => haarAny (unipotentRadicalSp wt (Fv F v.1)))).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure _ _
  have : μ.IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have := (radEquiv (F := F) S0 wt).isHaarMeasure_map μ
  obtain ⟨c, hc, e⟩ := haar_eq_smul ν (μ.map (radEquiv S0 wt))
  refine ⟨c, NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc), fun a b φ => ?_⟩
  have hm : MeasurableEmbedding (radEquiv (F := F) S0 wt) :=
    (radEquiv (F := F) S0 wt).toHomeomorph.measurableEmbedding
  rw [e, integral_smul_nnreal_measure, hm.integral_map, NNReal.smul_def, Complex.real_smul,
    ← integral_fintype_prod_eq_prod (fun w (x : unipotentRadicalSp wt ℝ) => a w x.1),
    ← integral_fintype_prod_eq_prod (fun (v : S0) (x : unipotentRadicalSp wt (Fv F v.1)) => b v x.1),
    ← integral_prod_mul, ← integral_prod_mul]
  rfl
theorem URep.co_cont {H : Type} [Group H] [TopologicalSpace H] (σ : URep H) (u u' : σ.E) :
    Continuous (σ.co u u') := continuous_const.inner (σ.cont u)
theorem testVec_matrixCoefficient_continuous (t : TestVec σ0) : Continuous t.mR :=
  Complex.continuous_conj.comp ((continuous_finsetProd _ fun w _ => (URep.co_cont _ _ _).comp
    (by fun_prop)).mul (continuous_finsetProd _ fun v _ => (URep.co_cont _ _ _).comp (by fun_prop)))
theorem IsBruhatFunction₃.int {β : FiniteAdelicSymplecticGroup F S0 n → ℝ} (hβ : IsBruhatFunction₃ β) (g) :
    ∫ a : unipotentRadicalSp (wtB n) (Af F S0), (β (a.1 * g) : ℂ) ∂haarAny _ = 1 := by
  rw [integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => hβ.2.1 _)
    (show Continuous fun a : unipotentRadicalSp (wtB n) (Af F S0) => β (a.1 * g) from
      hβ.1.comp (continuous_subtype_val.mul continuous_const)).aestronglyMeasurable, hβ.2.2]; simp
theorem w_formula (ψ : GlobalAddCharacter F S0) (ν : Measure (adelicUnipotentRadicalSp (F := F) S0 (wtB n))) [ν.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ (t : TestVec σ0) (β : FiniteAdelicSymplecticGroup F S0 n → ℝ) (u : FiniteAdelicSymplecticGroup F S0 n → ℂ), IsBruhatFunction₃ β →
    (∀ x ∈ unipotentRadicalSp (wtB n) (Af F S0), ∀ g, u (x * g) = ψ.N ((1, x) : GA F S0 n) * u g) → ∀ g : GA F S0 n,
    ∫ x, t.mR (x.1 * g).1 * ((β (x.1 * g).2 : ℂ) * u (x.1 * g).2) * (ψ.N x.1)⁻¹ ∂ν =
      c * (semilocalProductFunction (t.wre ψ) (t.wS ψ) g.1 * u g.2) := by
  obtain ⟨c, hc, h⟩ := integral_adelicUnipotentRadical (wtB n) ν
  refine ⟨c, hc, fun t β u hβ hu g => ?_⟩
  have := h (fun w x => starRingEnd ℂ ((σ0.re w).co (t.u w) (t.u' w) (x * g.1.1 w)) *
    (ψ.re w (genericCharacterArg 2⁻¹ x))⁻¹) (fun v x => starRingEnd ℂ ((σ0.fin v).co (t.x v) (t.x' v) (x * g.1.2 v)) *
    (ψ.ψS v (genericCharacterArg 2⁻¹ x) : ℂ)⁻¹) fun x => (β (x * g.2) : ℂ) * u g.2
  rw [integral_mul_const, hβ.int, one_mul] at this
  convert this using 2
  · ext x
    have h1 := ψ.N_ne ((1, x.1.2) : GA F S0 n)
    rw [Prod.snd_mul, hu _ (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 x.2).2.2, ψ.N_split x.1]
    generalize ψ.N ((1, x.1.2) : GA F S0 n) = z at h1
    simp only [TestVec.mR, GlobalAddCharacter.N, Finset.prod_mul_distrib, map_mul, map_prod, Prod.fst_mul, Prod.snd_mul,
      Pi.mul_apply, Finset.prod_inv_distrib, spMap_one, genericCharacterArg_one, AddChar.map_zero_eq_one, Circle.coe_one,
      finprod_one, mul_one, mul_inv]
    field_simp
  · rw [semilocalProductFunction]
    exact congrArg (· * u g.2) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => dif_pos (g.1.1 w).2)
      (Finset.prod_congr rfl fun v _ => dif_pos (g.1.2 v).2))
theorem exists_isBruhatFunction (I : InBruhat) (h : (haarAny (unipotentRadicalSp (wtB n) (Af F S0))).IsMulRightInvariant) :
    ∃ β : FiniteAdelicSymplecticGroup F S0 n → ℝ, IsBruhatFunction₃ β := by
  obtain ⟨β, h1, h2⟩ := I _ _ (unipotentRadicalSp_closed (wtB n)) _ inferInstance h
  exact ⟨fun g => β g, by fun_prop, fun g => (β g).2, fun g => by simpa using h2 g⟩
end SymplecticTransfer.AbstractUnfolding
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AbstractUnfolding
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ b0 : ℝ} {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n}
instance haarFinitenessSemilocal : SigmaFinite (haarAny (SAdicSymplecticGroup F S0 n)) := by
  have : (haarAny (SAdicSymplecticGroup F S0 n)).IsHaarMeasure := inferInstance
  have : SigmaCompactSpace (SAdicSymplecticGroup F S0 n) := inferInstance
  have : IsLocallyFiniteMeasure (haarAny (SAdicSymplecticGroup F S0 n)) := inferInstance
  infer_instance
theorem repsOf {Rp : Set (Sp n F)} (h : IsRepsN Rp) :
    RepsOf (ΓG S0 n) (adelicUnipotentRadicalSp S0 (wtB n)) fun γ : Rp => ιG S0 γ.1 := by
  refine ⟨fun γ => mem_ΓG.2 ⟨_, rfl⟩, fun g hg => ?_⟩
  obtain ⟨γ, rfl⟩ := mem_ΓG.1 hg
  obtain ⟨r, ⟨h1, x, hx, e⟩, hu⟩ := h γ
  simp only [← ιG_inv, ← ιG_mul, rationalEmbedding_mem_adelicUnipotentRadicalSp]
  exact ⟨⟨r, h1⟩, by simpa [e] using hx, fun r' hr' => Subtype.ext (hu _ ⟨r'.2, _, hr', by simp⟩)⟩
theorem fin_E (m : SymplecticMeasureData F S0 n) : IsFiniteMeasure (m.ν.restrict m.E) := ⟨by simp [m.q.2.2.1]⟩
theorem Wφ_meas {φ : GA F S0 n → ℂ} (hφ : Continuous φ) : Measurable (Wφ ψ m φ) := by
  have := fin_E m
  have h : Continuous fun p : adelicUnipotentRadicalSp (F := F) S0 (wtB n) × GA F S0 n => φ (p.1.1 * p.2) * ψ.N p.1.1 :=
    (hφ.comp (by fun_prop)).mul (ψ.N_cont.comp (by fun_prop))
  exact h.measurable.stronglyMeasurable.integral_prod_left'.measurable
theorem Wφ_bd {φ : GA F S0 n → ℂ} {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) (g) : ‖Wφ ψ m φ g‖ ≤ C := by
  have := fin_E m
  refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [norm_mul, ψ.N_norm, mul_one]; exact hC _
  · simp [measureReal_def, m.q.2.2.1]
theorem W_app (t : TestVec σ0) (ht : Integrable t.mR (haarAny _)) {φ : GA F S0 n → ℂ} (hφ : Continuous φ)
    {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) (x : FiniteAdelicSymplecticGroup F S0 n) :
    ∫ y, t.mR y * Wφ ψ m φ (y, x) ∂haarAny _ = Wφ ψ m (t.app φ) (1, x) := by
  have := fin_E m
  have h : Continuous fun p : SAdicSymplecticGroup F S0 n × adelicUnipotentRadicalSp (F := F) S0 (wtB n) => φ (p.2.1 * (p.1, x)) * ψ.N p.2.1 :=
    (hφ.comp (by fun_prop)).mul (ψ.N_cont.comp (by fun_prop))
  simp only [Wφ, TestVec.app, ← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap ((ht.comp_fst _).mul_bdd (c := C) h.aestronglyMeasurable
    (ae_of_all _ fun p => by rw [norm_mul, ψ.N_norm, mul_one]; exact hC _))]
  simp [mul_assoc]
theorem sph_off {W : ∀ v : Pf F S0, Sp n (Fv F v.1) → ℂ} (h : ∀ᶠ v in cofinite, IsNormalizedSphericalSp (W v)) :
    ∃ T, OneOff T W := ⟨(show {v | ¬ _}.Finite from h).toFinset, fun v hv k hk => by
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
  simpa [rt, hv.1] using congrFun (hv.2 k hk) 1⟩
theorem nrm_mul {v : Pl F} {W w : Sp n (Fv F v) → ℂ} {C : ℝ} (h : ∀ g, ‖W g‖ ≤ C) :
    iwasawaLOneNorm n v (fun g => W g * w g) ≤ ENNReal.ofReal C * iwasawaLOneNorm n v w := by
  rw [iwasawaLOneNorm, iwasawaLOneNorm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun μ => ?_
  rw [mul_left_comm, ← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (lintegral_mono fun k => ?_) _
  rw [enorm_mul, ← ofReal_norm]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h _)) _
variable {M : Mps ψ n} {P : ∀ v : Pf F S0, Submodule ℂ (GL (Fin n) (Fv F v.1) → ℂ)} {f : LocalSectionFamilies M}
  {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1} {sg : ℤ} {ς : ℝ}
theorem euler {c} (hc : IsIwasawaConstant (F := F) S0 n c) {β} (hβ : IsBruhatFunction₃ β) (hl : LocalL1NormBound ψ M b0)
    (hsg : sg = 1 ∨ sg = -1) (hς : b0 + n + 1 < ς) (hf : GlobSec M P b0 sg f) (hΦ : IsPureSchwartzTensor Φ) (τ : ℝ)
    (hi : Integrable (fun g => (β g : ℂ) * wF M Φ f (sg * ς + τ * Complex.I) g) (haarAny _))
    {W : ∀ v : Pf F S0, Sp n (Fv F v.1) → ℂ} (h1 : ∀ v, FSmooth (W v) ∧ ∃ C, ∀ g, ‖W v g‖ ≤ C)
    (h2 : ∀ᶠ v in cofinite, IsNormalizedSphericalSp (W v)) (h3 : ∃ C, ∀ x, ‖finprodLocalFunctions W x‖ ≤ C)
    (h4 : ∀ v : Pf F S0, ∀ x ∈ unipotentRadicalSp (wtB n) (Fv F v.1), ∀ g,
      W v (x * g) = (ψ.loc v (genericCharacterArg 2⁻¹ x) : ℂ)⁻¹ * W v g) :
    ∫ g, (β g : ℂ) * wF M Φ f (sg * ς + τ * Complex.I) g * finprodLocalFunctions W g ∂haarAny _ =
      c.toReal * ∏' v, Zeta (M v) (W v) (Φ v) (f v (sg * ς + τ * Complex.I)) := by
  obtain ⟨T, hT⟩ := wF_good hf hΦ
  obtain ⟨T', hT'⟩ := sph_off h2
  obtain ⟨B, -, -, hB⟩ := hl P sg f Φ ς hsg hς hf hΦ
  obtain ⟨C, hC⟩ := h3
  have hς' : b0 + 1 < ς := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hl := line_re (ς := ς) hsg τ
  set s : ℂ := sg * ς + τ * Complex.I with hs
  have hs' : b0 + 1 < sg * s.re := hl.symm ▸ hς'
  have cW : ∀ v, Continuous (W v) := fun v => (h1 v).1.isLocallyConstant.continuous
  have cw : ∀ v, Continuous (wPhi (M v) (Φ v) (f v s)) := fun v =>
    (wPhi_cont (hf.1 v).1 _ hsg hς').comp (Continuous.prodMk_right τ)
  have ho := hT'.mul (hT s hs')
  have e : ∀ g, (β g : ℂ) * wF M Φ f s g * finprodLocalFunctions W g =
      β g * finprodLocalFunctions (fun v x => W v x * wPhi (M v) (Φ v) (f v s) x) g := fun g => by
    rw [hT'.fp_mul (hT s hs'), wF_eq]; ring
  have hi' := hi.mul_bdd (continuous_finprodLocalFunctions hT' cW).aestronglyMeasurable (ae_of_all _ hC)
  simp only [e] at hi' ⊢
  obtain ⟨i1, i2⟩ := hc.int hβ (continuous_finprodLocalFunctions ho fun v => (cW v).mul (cw v)).measurable
    (fun x hx g => finprod_congr fun v => by
      beta_reduce
      rw [spMap_mul, h4 v _ (spMap_evf_mem_unipotentRadicalSp hx v), wPhi_N ((hf.1 v).1.1 s hs') (hf.1 v).2 _ (spMap_evf_mem_unipotentRadicalSp hx v),
        mul_mul_mul_comm, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]) hi'
  rw [i2, ← (fp_int ho (fun v => (cW v).mul (cw v)) (fun v => ?_) i1).tprod_eq]
  · rfl
  · obtain ⟨C, hC⟩ := (h1 v).2
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB v s hl))) (nrm_mul hC)
theorem tUnfold : TUnfold := by
  intro F _ _ _ S0 n κ ψ m σ0 hn I M b0 h34 hl _ hκ
  have := m.haar
  have := m.q.1
  have := I.meas.2.1 _ m.ν this
  have := haar_inv_of_right m.ν
  obtain ⟨c1, hc1, H1⟩ := w_formula (σ0 := σ0) ψ m.ν
  obtain ⟨c2, hc2, H2⟩ := haar_prod m.μ (haarAny _) (haarAny _)
  obtain ⟨c3, hc3⟩ := exists_iwasawa_constant I.adelicIwasawaIntegration₂
  obtain ⟨β, hβ⟩ := exists_isBruhatFunction I.bruhat (I.meas.2.2.2.2.2.2.2.1 _ _ inferInstance)
  refine ⟨c1⁻¹ * (c2 * c3.toReal), mul_pos (inv_pos.2 hc1) (mul_pos (NNReal.coe_pos.2
    (pos_iff_ne_zero.2 hc2)) (ENNReal.toReal_pos hc3.1 hc3.2.1)), ?_⟩
  intro t P sg f Φ ς Rp h φ hsg hς hf hΦ hR hh cφ ⟨C, hC⟩ hΓ ι _ a W hW hφ
  wlog hm : Measurable h generalizing h
  · have e := hh.1.ae_eq_mk
    have := this (hh.1.mk h) (hh.congr e) hh.1.measurable_mk
    have e2 : ∀ y : ℝ → ℂ, ∫ τ, h τ * y τ = ∫ τ, hh.1.mk h τ * y τ := fun y =>
      integral_congr_ae (e.mono fun τ h => by simp only [h])
    simpa only [poincareSeries, wInt, e2] using this
  obtain ⟨K, hK, hL⟩ := wF_L1 I.adelicIwasawaIntegration₂ hl hsg hς hf hΦ
  have hς' : b0 + 1 < ς := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have cw := wF_cont hf hΦ hsg hς'
  have imR := (h34 hκ t).2.2.2.1
  set w : ℝ → FiniteAdelicSymplecticGroup F S0 n → ℂ := fun τ => wF M Φ f (sg * ς + τ * Complex.I) with hw
  set u : FiniteAdelicSymplecticGroup F S0 n → ℂ := fun x => (2 * Real.pi : ℂ)⁻¹ * ∫ τ, h τ * w τ x with hu
  have cβ : Continuous fun x => (β x : ℂ) := Complex.continuous_ofReal.comp hβ.1
  have um : Measurable u := (((hm.comp measurable_fst).mul
    cw.measurable).stronglyMeasurable.integral_prod_left'.measurable).const_mul _
  have uN : ∀ x ∈ unipotentRadicalSp (wtB n) (Af F S0), ∀ g, u (x * g) = ψ.N ((1, x) : GA F S0 n) * u g :=
    fun x hx g => by
      simp only [hu, hw, fun τ : ℝ => wF_N hf hΦ ((line_re (ς := ς) hsg τ).symm ▸ hς') hx g,
        mul_left_comm _ (ψ.N ((1, x) : GA F S0 n)), integral_const_mul]
  have cb : Continuous fun p : ℝ × FiniteAdelicSymplecticGroup F S0 n => (β p.2 : ℂ) * w p.1 p.2 := (cβ.comp continuous_snd).mul cw
  have ib : ∀ τ, Integrable (fun x => (β x : ℂ) * w τ x) (haarAny _) := fun τ =>
    ⟨(cb.comp (Continuous.prodMk_right τ)).aestronglyMeasurable, (hL β hβ τ).trans_lt hK.lt_top⟩
  have iJ : Integrable (fun p : ℝ × FiniteAdelicSymplecticGroup F S0 n => h p.1 * ((β p.2 : ℂ) * w p.1 p.2))
      (volume.prod (haarAny _)) := by
    have hJ : Measurable fun p : ℝ × FiniteAdelicSymplecticGroup F S0 n => h p.1 * ((β p.2 : ℂ) * w p.1 p.2) :=
      (hm.comp measurable_fst).mul cb.measurable
    refine ⟨hJ.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hJ.enorm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono (g := fun τ => ‖h τ‖ₑ * K) fun τ => ?_) ?_
    · simp only [enorm_mul (h τ)]
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      exact mul_le_mul_right (hL β hβ τ) _
    · rw [lintegral_mul_const' _ _ hK]; exact ENNReal.mul_lt_top hh.2 hK.lt_top
  have eu : ∀ x, (β x : ℂ) * u x = (2 * Real.pi : ℂ)⁻¹ * ∫ τ, h τ * (β x * w τ x) := fun x => by
    simp only [hu, mul_left_comm _ (β x : ℂ), integral_const_mul]
  have iu : Integrable (fun x => (β x : ℂ) * u x) (haarAny _) := by
    simp only [eu]; exact iJ.integral_prod_right.const_mul _
  have iM := imR.mul_prod iu
  have U := unfold_int (μ := m.μ) (χ := fun x => ψ.N x.1) m.fd m.q.2.1 m.q.2.2.1 (repsOf hR)
    (m := fun g => t.mR g.1 * (β g.2 * u g.2))
    (((testVec_matrixCoefficient_continuous t).measurable.comp measurable_fst).mul ((cβ.measurable.mul um).comp measurable_snd))
    (by rw [H2]; exact iM.smul_measure_nnreal) (ψ.N_cont.comp continuous_subtype_val).measurable
    (fun x => ψ.N_norm _) (fun x => ψ.N_inv x.2)
    (fun δ hδ x => by rw [Subgroup.coe_mul, ψ.N_mul δ.2 x.2, ψ.N_Γ hδ, one_mul]) cφ.measurable hC hΓ
  have ew : ∀ g, semilocalProductFunction (t.wre ψ) (t.wS ψ) g.1 * u g.2 = wInt t M Φ f sg ς h g := fun g => by
    simp only [hu, hw, wInt, globalProductFunction, mul_left_comm _ (semilocalProductFunction (t.wre ψ) (t.wS ψ) g.1), integral_const_mul]
  simp only [H1 t β u hβ uN, ew, tsum_mul_left, mul_assoc (c1 : ℂ), integral_const_mul] at U
  have hc1' : (c1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc1.ne'
  push_cast
  rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ hc1']
  refine U.trans ?_
  have cW : ∀ i, Continuous (finprodLocalFunctions (W i)) := fun i => (sph_off (hW i).2.1).elim fun T hT =>
    continuous_finprodLocalFunctions hT fun v => ((hW i).1 v).1.isLocallyConstant.continuous
  rw [H2, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, mul_assoc]
  congr 1
  refine (integral_prod_symm (fun g => t.mR g.1 * (β g.2 * u g.2) * Wφ ψ m φ g) (iM.mul_bdd
    (Wφ_meas cφ).aestronglyMeasurable (ae_of_all _ (Wφ_bd hC)))).trans ?_
  have e1 : ∀ x, ∫ y, t.mR y * (β x * u x) * Wφ ψ m φ (y, x) ∂haarAny _ =
      ∑ i, a i * (β x * u x * finprodLocalFunctions (W i) x) := fun x => by
    simp only [mul_right_comm _ ((β x : ℂ) * u x), integral_mul_const, W_app t imR cφ hC, hφ,
      Finset.sum_mul, finprodLocalFunctions]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e1]
  rw [integral_finsetSum _ fun i _ => ((hW i).2.2.1.elim fun C hC =>
    iu.mul_bdd (cW i).aestronglyMeasurable (ae_of_all _ hC)).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨C', hC'⟩ := (hW i).2.2.1
  simp only [eu, mul_assoc (2 * Real.pi : ℂ)⁻¹, integral_const_mul, ← integral_mul_const]
  rw [← integral_integral_swap (f := fun τ x => h τ * ((β x : ℂ) * w τ x) * finprodLocalFunctions (W i) x)
    (iJ.mul_bdd ((cW i).comp continuous_snd).aestronglyMeasurable (ae_of_all _ fun p => hC' p.2))]
  simp only [mul_assoc (h _), integral_const_mul, hw, fun τ => euler hc3 hβ hl hsg hς hf hΦ τ (ib τ)
    (hW i).1 (hW i).2.1 (hW i).2.2.1 (hW i).2.2.2, mul_left_comm _ (c3.toReal : ℂ)]
end SymplecticTransfer.AbstractUnfolding
end
end
