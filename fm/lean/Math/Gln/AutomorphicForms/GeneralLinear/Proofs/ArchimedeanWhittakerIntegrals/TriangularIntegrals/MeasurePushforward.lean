import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.LastColumnSplitting

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularChangeOfVariables
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.RowReductionRightSide

variable {𝕜 : Type} [RCLike 𝕜] {r c : ℕ}

abbrev Src (𝕜 : Type) (r c : ℕ) : Type := (𝕜 × (Fin c → 𝕜)) × (Tri r → 𝕜) × (Fin r → Fin (c + 1) → 𝕜)
abbrev Tgt (𝕜 : Type) (r c : ℕ) : Type := (Tri (r + 1) → 𝕜) × (Fin (r + 1) → Fin c → 𝕜)

def PushforwardCoordinateMap (q : Src 𝕜 r c) : Tgt 𝕜 r c :=
  (jt q.1.1 (fun a => q.1.1 * q.2.2 a (Fin.last c)) q.2.1, Fin.cons q.1.2 (fun a j => q.2.2 a j.castSucc + q.2.2 a (Fin.last c) * q.1.2 j))

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem G0 (hsc : St_sc) (hv2 : St_v2) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (r c : ℕ) :
    Measurable (PushforwardCoordinateMap : Src 𝕜 r c → Tgt 𝕜 r c) ∧
    Measure.map (PushforwardCoordinateMap : Src 𝕜 r c → Tgt 𝕜 r c) (((μ.prod (Measure.pi fun _ : Fin c => μ)).prod ((Measure.pi fun _ : Tri r => μ).prod (muM μ r (c + 1)))).withDensity
      fun q => ENNReal.ofReal (md q.1.1 ^ r)) = (Measure.pi fun _ : Tri (r + 1) => μ).prod (muM μ (r + 1) c) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have cmd : Continuous (md : 𝕜 → ℝ) := by unfold md; exact continuous_norm.pow _
  obtain ⟨-, pj⟩ := hv2 𝕜 μ hμ r
  have mj := pj.measurable
  have s0 : SigmaFinite μ := inferInstance
  set πc : Measure (Fin c → 𝕜) := Measure.pi fun _ => μ with hπc
  set πT : Measure (Tri r → 𝕜) := Measure.pi fun _ => μ with hπT
  set πr : Measure (Fin r → 𝕜) := Measure.pi fun _ => μ with hπr
  have s1 : SigmaFinite πc := by rw [hπc]; infer_instance
  have s2 : SigmaFinite πT := by rw [hπT]; infer_instance
  have s3 : SigmaFinite πr := by rw [hπr]; infer_instance
  have a0 : (Measure.pi fun _ : Fin c => μ).IsAddHaarMeasure := inferInstance
  have a1 : (Measure.pi fun _ : Fin (c + 1) => μ).IsAddHaarMeasure := inferInstance
  have t0 : SigmaFinite (Measure.pi fun _ : Fin (c + 1) => μ) := inferInstance
  have h0 : (muM μ r c).IsAddHaarMeasure := by unfold muM; infer_instance
  have s4 : SigmaFinite (muM μ r c) := by unfold muM; infer_instance
  have s5 : SigmaFinite (muM μ r (c + 1)) := by unfold muM; infer_instance
  have s6 : SigmaFinite (muM μ (r + 1) c) := by unfold muM; infer_instance
  have mΦ : Measurable (PushforwardCoordinateMap : Src 𝕜 r c → Tgt 𝕜 r c) := by
    have q1 : Measurable fun q : Src 𝕜 r c => (fun a => q.1.1 * q.2.2 a (Fin.last c) : Fin r → 𝕜) := by fun_prop
    have q2 : Measurable fun q : Src 𝕜 r c => (fun a j => q.2.2 a j.castSucc + q.2.2 a (Fin.last c) * q.1.2 j : Fin r → Fin c → 𝕜) := by fun_prop
    have q3 : Measurable fun q : Src 𝕜 r c => jt q.1.1 (fun a => q.1.1 * q.2.2 a (Fin.last c)) q.2.1 :=
      mj.comp ((measurable_fst.comp measurable_fst).prodMk (q1.prodMk (measurable_fst.comp measurable_snd)))
    have q4 : Measurable fun q : Src 𝕜 r c => (Fin.cons q.1.2 (fun a j => q.2.2 a j.castSucc + q.2.2 a (Fin.last c) * q.1.2 j) : Fin (r + 1) → Fin c → 𝕜) :=
      (measurable_fin_cons_prod r).comp ((measurable_snd.comp measurable_fst).prodMk q2)
    exact q3.prodMk q4
  refine ⟨mΦ, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have mρ : Measurable fun q : Src 𝕜 r c => ENNReal.ofReal (md q.1.1 ^ r) :=
    ENNReal.measurable_ofReal.comp ((cmd.measurable.comp (measurable_fst.comp measurable_fst)).pow_const _)
  have mF : Measurable fun q : Src 𝕜 r c => f (PushforwardCoordinateMap q) := hf.comp mΦ
  rw [lintegral_map hf mΦ, lintegral_withDensity_eq_lintegral_mul _ mρ mF]
  let Ω : (𝕜 × (Fin c → 𝕜) × (Tri r → 𝕜) × (Fin r → 𝕜)) × (Fin r → Fin c → 𝕜) → ℝ≥0∞ := fun w => f (jt w.1.1 w.1.2.2.2 w.1.2.2.1, Fin.cons w.1.2.1 w.2)
  have mΩ : Measurable Ω := hf.comp ((mj.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))).prodMk
    ((measurable_fin_cons_prod r).comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
  let Ψ : 𝕜 × (Fin c → 𝕜) × (Tri r → 𝕜) × (Fin r → 𝕜) → ℝ≥0∞ := fun v => ∫⁻ Yr, Ω (v, Yr) ∂muM μ r c
  have mΨ : Measurable Ψ := mΩ.lintegral_prod_right'
  have A1 : ∀ (t : 𝕜) (y : Fin c → 𝕜) (b' : Tri r → 𝕜), t ≠ 0 →
      ENNReal.ofReal (md t ^ r) * ∫⁻ Y', f (PushforwardCoordinateMap ((t, y), (b', Y'))) ∂muM μ r (c + 1) = ∫⁻ z, Ψ (t, y, b', z) ∂πr := by
    intro t y b' ht
    let G : (Fin r → 𝕜) × (Fin r → Fin c → 𝕜) → ℝ≥0∞ := fun p => f (jt t (fun a => t * p.1 a) b', Fin.cons y (fun a j => p.2 a j + p.1 a * y j))
    have mG : Measurable G := by
      have q1 : Measurable fun p : (Fin r → 𝕜) × (Fin r → Fin c → 𝕜) => (fun a => t * p.1 a : Fin r → 𝕜) := by fun_prop
      have q2 : Measurable fun p : (Fin r → 𝕜) × (Fin r → Fin c → 𝕜) => (fun a j => p.2 a j + p.1 a * y j : Fin r → Fin c → 𝕜) := by fun_prop
      have q3 : Measurable fun p : (Fin r → 𝕜) × (Fin r → Fin c → 𝕜) => jt t (fun a => t * p.1 a) b' := mj.comp (measurable_const.prodMk (q1.prodMk measurable_const))
      have q4 : Measurable fun p : (Fin r → 𝕜) × (Fin r → Fin c → 𝕜) => (Fin.cons y (fun a j => p.2 a j + p.1 a * y j) : Fin (r + 1) → Fin c → 𝕜) :=
        (measurable_fin_cons_prod r).comp (measurable_const.prodMk q2)
      exact hf.comp (q3.prodMk q4)
    have e1 : ∫⁻ Y', f (PushforwardCoordinateMap ((t, y), (b', Y'))) ∂muM μ r (c + 1) = ∫⁻ z, ∫⁻ Yr, G (z, Yr) ∂muM μ r c ∂πr := split μ hμ r c G mG
    have e2 : ∀ z : Fin r → 𝕜, ∫⁻ Yr, G (z, Yr) ∂muM μ r c = Ψ (t, y, b', fun a => t * z a) := fun z =>
      lintegral_add_right_eq_self (fun Yr : Fin r → Fin c → 𝕜 => f (jt t (fun a => t * z a) b', Fin.cons y Yr)) (fun a j => z a * y j)
    rw [e1]
    simp_rw [e2]
    exact scal_pi hsc μ hμ t ht r (fun z => Ψ (t, y, b', z)) (mΨ.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  have mI : Measurable fun q : Src 𝕜 r c => ((fun q : Src 𝕜 r c => ENNReal.ofReal (md q.1.1 ^ r)) * fun q => f (PushforwardCoordinateMap q)) q := mρ.mul mF
  have B1 : ∀ p : 𝕜 × (Fin c → 𝕜), ∫⁻ w, ((fun q : Src 𝕜 r c => ENNReal.ofReal (md q.1.1 ^ r)) * fun q => f (PushforwardCoordinateMap q)) (p, w) ∂πT.prod (muM μ r (c + 1)) =
      ∫⁻ b', ENNReal.ofReal (md p.1 ^ r) * ∫⁻ Y', f (PushforwardCoordinateMap (p, (b', Y'))) ∂muM μ r (c + 1) ∂πT := fun p => by
    have m1 : Measurable fun w : (Tri r → 𝕜) × (Fin r → Fin (c + 1) → 𝕜) => ((fun q : Src 𝕜 r c => ENNReal.ofReal (md q.1.1 ^ r)) * fun q => f (PushforwardCoordinateMap q)) (p, w) :=
      mI.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ m1.aemeasurable]
    refine lintegral_congr fun b' => ?_
    simp only [Pi.mul_apply]
    have m2 : Measurable fun Y' : Fin r → Fin (c + 1) → 𝕜 => f (PushforwardCoordinateMap (p, (b', Y'))) := mF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [lintegral_const_mul _ m2]
  rw [lintegral_prod _ mI.aemeasurable]
  simp_rw [B1]
  have mB : Measurable fun p : 𝕜 × (Fin c → 𝕜) => ∫⁻ b', ENNReal.ofReal (md p.1 ^ r) * ∫⁻ Y', f (PushforwardCoordinateMap (p, (b', Y'))) ∂muM μ r (c + 1) ∂πT := by
    have m3 : Measurable fun u : (𝕜 × (Fin c → 𝕜)) × (Tri r → 𝕜) => ∫⁻ Y', f (PushforwardCoordinateMap (u.1, (u.2, Y'))) ∂muM μ r (c + 1) :=
      (mF.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
    have m4 : Measurable fun u : (𝕜 × (Fin c → 𝕜)) × (Tri r → 𝕜) => ENNReal.ofReal (md u.1.1 ^ r) * ∫⁻ Y', f (PushforwardCoordinateMap (u.1, (u.2, Y'))) ∂muM μ r (c + 1) :=
      (ENNReal.measurable_ofReal.comp ((cmd.measurable.comp (measurable_fst.comp measurable_fst)).pow_const _)).mul m3
    exact m4.lintegral_prod_right'
  rw [lintegral_prod _ mB.aemeasurable]
  have mΛ0 : Measurable fun u : (Tri (r + 1) → 𝕜) × (Fin (r + 1) → Fin c → 𝕜) => f u := hf
  rw [lintegral_prod _ hf.aemeasurable]
  have C1 : ∀ B : Tri (r + 1) → 𝕜, ∫⁻ Y, f (B, Y) ∂muM μ (r + 1) c = ∫⁻ y, ∫⁻ Yr, f (B, Fin.cons y Yr) ∂muM μ r c ∂πc := fun B =>
    lintegral_pi_succ_eq_lintegral_cons (Measure.pi fun _ : Fin c => μ) r (fun Y => f (B, Y)) (hf.comp (measurable_const.prodMk measurable_id))
  simp_rw [C1]
  have mΛ : Measurable fun B : Tri (r + 1) → 𝕜 => ∫⁻ y, ∫⁻ Yr, f (B, Fin.cons y Yr) ∂muM μ r c ∂πc := by
    have m5 : Measurable fun u : ((Tri (r + 1) → 𝕜) × (Fin c → 𝕜)) × (Fin r → Fin c → 𝕜) => f (u.1.1, Fin.cons u.1.2 u.2) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_fin_cons_prod r).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact m5.lintegral_prod_right'.lintegral_prod_right'
  rw [← pj.lintegral_comp mΛ, lintegral_prod (fun a : 𝕜 × (Fin r → 𝕜) × (Tri r → 𝕜) => ∫⁻ y, ∫⁻ Yr, f (jt a.1 a.2.1 a.2.2, Fin.cons y Yr) ∂muM μ r c ∂πc) (mΛ.comp mj).aemeasurable]
  have ne0 : ∀ᵐ t ∂μ, t ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : 𝕜))
  refine lintegral_congr_ae ?_
  filter_upwards [ne0] with t ht
  have D1 : ∀ y b', ENNReal.ofReal (md (t, y).1 ^ r) * ∫⁻ Y', f (PushforwardCoordinateMap ((t, y), (b', Y'))) ∂muM μ r (c + 1) = ∫⁻ z, Ψ (t, y, b', z) ∂πr := fun y b' => A1 t y b' ht
  simp_rw [D1]
  have m6 : Measurable fun w : (Fin r → 𝕜) × (Tri r → 𝕜) => ∫⁻ y, ∫⁻ Yr, f (jt (t, w).1 (t, w).2.1 (t, w).2.2, Fin.cons y Yr) ∂muM μ r c ∂πc :=
    (mΛ.comp mj).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ m6.aemeasurable]
  exact lintegral_triple_reverse πc πT πr (fun v => Ψ (t, v.1, v.2.1, v.2.2)) (mΨ.comp (measurable_const.prodMk measurable_id))

end GeneralLinearForms.Proofs₂.TriangularChangeOfVariables
