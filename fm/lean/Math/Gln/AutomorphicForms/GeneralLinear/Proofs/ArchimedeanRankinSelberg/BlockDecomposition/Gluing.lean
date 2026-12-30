import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.BlockMeasures

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockDecompositionGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

def app {X : Type} (i l : ℕ) (p : (Fin i → X) × (Fin l → X)) : Fin (i + l) → X :=
  fun k => Sum.elim p.1 p.2 (finSumFinEquiv.symm k)

theorem mp_app {X : Type} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν] (i l : ℕ) :
    MeasurePreserving (app (X := X) i l) ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ν) := by
  have h1 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin i ⊕ Fin l => X) (fun _ => ν)
  have h2 := measurePreserving_piCongrLeft (α := fun _ : Fin (i + l) => X) (fun _ => ν) (finSumFinEquiv (m := i) (n := l))
  have h := h2.comp h1
  convert h using 1
  funext p k
  obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := i) (n := l)).surjective k
  simp only [app, Function.comp, Equiv.symm_apply_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  cases s <;> rfl

variable {𝕜 : Type} [RCLike 𝕜] {i l : ℕ}

theorem fourBlock_eq_app (a : Mx i 𝕜) (b : Fin i → Fin l → 𝕜) (c : Fin l → Fin i → 𝕜) (d : Mx l 𝕜) :
    bq a b c d = app i l (fun r => app i l (a r, b r), fun r => app i l (c r, d r)) := by
  funext r s
  obtain ⟨r, rfl⟩ := (finSumFinEquiv (m := i) (n := l)).surjective r
  obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := i) (n := l)).surjective s
  cases r <;> cases s <;> simp [bq, app, reindex_apply, submatrix_apply]

theorem measurePreserving_fourBlock [MeasurableSpace 𝕜] (μ : Measure 𝕜) [SigmaFinite μ] (i l : ℕ) :
    MeasurePreserving (fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => bq p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fourBlockMeasure μ i l) (muM μ (i + l) (i + l)) := by
  have hS (p q : ℕ) : SigmaFinite (muM μ p q) := by unfold muM; infer_instance
  have hA := (measurePreserving_prodAssoc (muM μ i i) (muM μ i l) ((muM μ l i).prod (muM μ l l))).symm
  have hB (k : ℕ) : MeasurePreserving (fun q : (Fin k → Fin i → 𝕜) × (Fin k → Fin l → 𝕜) => fun r => app i l (q.1 r, q.2 r))
      ((muM μ k i).prod (muM μ k l)) (muM μ k (i + l)) := by
    have h1 := (measurePreserving_arrowProdEquivProdArrow (Fin i → 𝕜) (Fin l → 𝕜) (Fin k)
      (fun _ => Measure.pi fun _ => μ) (fun _ => Measure.pi fun _ => μ)).symm
    have h2 := measurePreserving_pi (ι := Fin k) (fun _ => (Measure.pi fun _ : Fin i => μ).prod (Measure.pi fun _ : Fin l => μ))
      (fun _ => Measure.pi fun _ : Fin (i + l) => μ) (fun _ => mp_app μ i l)
    exact h2.comp h1
  have hC := mp_app (Measure.pi fun _ : Fin (i + l) => μ) i l
  have h := hC.comp (((hB i).prod (hB l)).comp hA)
  convert h using 1
  · funext p
    exact fourBlock_eq_app _ _ _ _
  · rfl
  · rfl

theorem app_l {X : Type} (p : (Fin i → X) × (Fin l → X)) (r : Fin i) : app i l p (Fin.castAdd l r) = p.1 r := by
  simp [app]
theorem app_r {X : Type} (p : (Fin i → X) × (Fin l → X)) (r : Fin l) : app i l p (Fin.natAdd i r) = p.2 r := by
  simp [app]
theorem app_ext {X : Type} {x y : Fin (i + l) → X} (h1 : ∀ r, x (Fin.castAdd l r) = y (Fin.castAdd l r))
    (h2 : ∀ r, x (Fin.natAdd i r) = y (Fin.natAdd i r)) : x = y := by
  funext k
  obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := i) (n := l)).surjective k
  cases s
  · simpa using h1 _
  · simpa using h2 _

def eL (𝕜 : Type) [RCLike 𝕜] (i l : ℕ) : (Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜) ≃ₗ[ℝ] Mx (i + l) 𝕜 where
  toFun p := bq p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (fun r s => x (Fin.castAdd l r) (Fin.castAdd l s), fun r s => x (Fin.castAdd l r) (Fin.natAdd i s),
    fun r s => x (Fin.natAdd i r) (Fin.castAdd l s), fun r s => x (Fin.natAdd i r) (Fin.natAdd i s))
  map_add' p q := by
    simp only [fourBlock_eq_app]
    refine app_ext (fun r => app_ext (fun s => ?_) fun s => ?_) (fun r => app_ext (fun s => ?_) fun s => ?_) <;>
      simp [app_l, app_r]
  map_smul' t p := by
    simp only [fourBlock_eq_app]
    refine app_ext (fun r => app_ext (fun s => ?_) fun s => ?_) (fun r => app_ext (fun s => ?_) fun s => ?_) <;>
      simp [app_l, app_r]
  left_inv p := by
    obtain ⟨a, b, c, d⟩ := p
    simp [fourBlock_eq_app, app_l, app_r]
  right_inv x := by
    simp only [fourBlock_eq_app]
    refine app_ext (fun r => app_ext (fun s => ?_) fun s => ?_) (fun r => app_ext (fun s => ?_) fun s => ?_) <;>
      simp [app_l, app_r]

theorem main : FourBlockAssemblyMeasure := by
  intro 𝕜 _ _ _ μ hμ i l
  haveI := hμ
  refine ⟨⟨⟨eL 𝕜 i l, ?_, ?_⟩, fun p => rfl⟩, measurePreserving_fourBlock μ i l⟩
  · refine continuous_pi fun r => continuous_pi fun s => ?_
    obtain ⟨r, rfl⟩ := (finSumFinEquiv (m := i) (n := l)).surjective r
    obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := i) (n := l)).surjective s
    cases r <;> cases s <;> simp only [eL, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, fourBlock_eq_app, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, app_l, app_r] <;> fun_prop
  · show Continuous fun x : Mx (i + l) 𝕜 => ((fun r s => x (Fin.castAdd l r) (Fin.castAdd l s), fun r s => x (Fin.castAdd l r) (Fin.natAdd i s),
      fun r s => x (Fin.natAdd i r) (Fin.castAdd l s), fun r s => x (Fin.natAdd i r) (Fin.natAdd i s)) :
      Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜)
    fun_prop

end GeneralLinearForms.Proofs₂.BlockDecompositionGluing
