import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowCell

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellInducedSection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

def TopRowMatrix (x : Fin n → 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := of fun a b => if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0

lemma Rw_mul (x y : Fin n → 𝕜) : TopRowMatrix x * TopRowMatrix y = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c = 0
  · subst hc; simp [TopRowMatrix]
  · simp [TopRowMatrix, hc]

lemma rowUnipotent_val_eq_one_add_topRowMatrix (x : Fin n → 𝕜) : (ur x).val = 1 + TopRowMatrix x := by
  have hM : (of fun a b : Fin (n + 1) => (if a = b then (1 : 𝕜) else 0) + if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0) = 1 + TopRowMatrix x := by
    ext a b; simp [TopRowMatrix, Matrix.one_apply]
  have hu : IsUnit (of fun a b : Fin (n + 1) => (if a = b then (1 : 𝕜) else 0) + if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0) := by
    rw [hM]
    refine ⟨⟨1 + TopRowMatrix x, 1 - TopRowMatrix x, ?_, ?_⟩, rfl⟩
    · rw [add_mul, mul_sub, mul_sub, Rw_mul]; simp
    · rw [sub_mul, mul_add, mul_add, Rw_mul]; simp
  unfold ur gm
  rw [dif_pos hu]
  exact hM

lemma mul_rowUnipotent_apply_zero (g : GL (Fin (n + 1)) 𝕜) (y : Fin n → 𝕜) (a : Fin (n + 1)) : (g * ur y).val a 0 = g.val a 0 := by
  rw [Units.val_mul, rowUnipotent_val_eq_one_add_topRowMatrix, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
  simp [TopRowMatrix]

lemma exp_cont (X : Matrix (Fin n) (Fin n) 𝕜) (a b : Fin n) : ContinuousAt (fun t : ℝ => (NormedSpace.exp (((t : 𝕜)) • X)) a b) 0 := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) 𝕜) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) 𝕜) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  let Lm : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] 𝕜 := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ 𝕜 a b)
  have h2 := (Lm.hasFDerivAt.comp_hasDerivAt 0 h).continuousAt
  have e : (fun t : ℝ => (NormedSpace.exp (((t : 𝕜)) • X)) a b) = (⇑Lm ∘ fun u : ℝ => NormedSpace.exp (u • X)) := by
    funext t
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜) t X]
    rfl
  rw [e]; exact h2

lemma TT_zero (L : List CharacterEntry) (φ : GL (Fin n) 𝕜 → ℂ) (β : (Fin n → 𝕜) → ℂ) (g : GL (Fin (n + 1)) 𝕜) (h : g.val (Fin.last n) 0 ≠ 0 → β (cx g) = 0) : TT L φ β g = 0 := by
  unfold TT
  by_cases hv : g.val (Fin.last n) 0 = 0
  · rw [dif_pos hv]
  · rw [dif_neg hv, h hv, mul_zero]

theorem main : St_k1 → FirstRowCellCoordinates → CellSectionSmoothFamily → St_cell := by
  intro _ hC hQ 𝕜 _ n L φ hφ β hβ
  obtain ⟨Φ₀, hΦ₀, hΦ₀'⟩ := hφ.1 1
  have hsm : ∀ c : ℂ, c • φ ∈ NormalisedPrincipalSeries (n := n) L := by
    intro c
    refine ⟨fun g => ?_, fun y t g hy => ?_⟩
    · obtain ⟨Φg, h1, h2⟩ := hφ.1 g
      exact ⟨fun x => c * Φg x, contDiffOn_const.mul h1, fun h => by simp only [Pi.smul_apply, smul_eq_mul]; rw [h2]⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [hφ.2 y t g hy]; ring
  have hT : ∀ (e : Fin 0 → ℝ) (g : GL (Fin (n + 1)) 𝕜), TT L ((fun p : (Fin 0 → ℝ) × (Fin n → 𝕜) => β p.2 • φ) (e, cx g)) (fun _ => 1) g = TT L φ β g := by
    intro e g
    unfold TT
    by_cases hv : g.val (Fin.last n) 0 = 0
    · rw [dif_pos hv, dif_pos hv]
    · rw [dif_neg hv, dif_neg hv]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨-, q2, -, q4⟩ := hQ 𝕜 n L (Fin 0 → ℝ) (fun p => β p.2 • φ)
    ⟨fun p => β p.1.2 * Φ₀ p.2, by
      refine ContDiffOn.mul (hβ.1.comp (contDiff_snd.comp contDiff_fst)).contDiffOn ?_
      exact hΦ₀.comp contDiff_snd.contDiffOn (fun p hp => hp), fun e h => by
      have := hΦ₀' h
      simp only [one_mul, MonoidHom.id_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul]; rw [this]⟩
    (fun e => hsm _)
    ⟨Set.univ ×ˢ tsupport β, isCompact_univ.prod hβ.2, fun e he => by
      have : e.2 ∉ tsupport β := fun h => he ⟨Set.mem_univ _, h⟩
      simp only [image_eq_zero_of_notMem_tsupport this, zero_smul]⟩
  have hT' : (fun g => TT L (β (cx g) • φ) (fun _ => 1) g) = TT L φ β := funext fun g => hT 0 g
  simp only [hT'] at q2 q4
  refine ⟨q2 0, q4 0, ?_, ?_⟩
  · intro X g hg
    have hg0 : g.val (Fin.last n) 0 = 0 := by
      have h1 : cc (g.val (Fin.last n) 0) = 0 := hg
      unfold cc at h1
      have hre := congrArg Complex.re h1
      have him := congrArg Complex.im h1
      simp at hre him
      exact RCLike.ext (by simpa using hre) (by simpa using him)
    have hdet : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
    obtain ⟨j, hj⟩ : ∃ j : Fin n, g.val (Fin.last n) j.succ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hdet
      apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last n)
      intro b
      refine Fin.cases ?_ (fun j => ?_) b
      · exact hg0
      · exact hcon j
    obtain ⟨R, hR⟩ := hβ.2.isBounded.exists_norm_le
    have hβ0 : ∀ x, R < ‖x‖ → β x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (fun h => absurd (hR x h) (not_le.mpr hx))
    set G : ℝ → GL (Fin (n + 1)) 𝕜 := fun t => g * (MonoidHom.id _) (Matrix.isUnit_exp ((t : 𝕜) • X)).unit with hG
    have hcont : ∀ b, ContinuousAt (fun t : ℝ => (G t).val (Fin.last n) b) 0 := by
      intro b
      have : (fun t : ℝ => (G t).val (Fin.last n) b) = fun t : ℝ => ∑ c, g.val (Fin.last n) c * (NormedSpace.exp (((t : 𝕜)) • X)) c b := by
        funext t
        simp only [hG, MonoidHom.id_apply, Units.val_mul, Matrix.mul_apply]
        rfl
      rw [this]
      exact tendsto_finset_sum _ fun c _ => (continuousAt_const.mul (exp_cont X c b))
    have hG0 : ∀ b, (G 0).val (Fin.last n) b = g.val (Fin.last n) b := by
      intro b
      have : G 0 = g := by
        simp only [hG, MonoidHom.id_apply]
        apply Units.ext
        simp
      rw [this]
    set δ := ‖g.val (Fin.last n) j.succ‖ with hδ
    have hδ0 : 0 < δ := norm_pos_iff.mpr hj
    set R' := max R 0 + 1 with hR'
    have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), δ / 2 < ‖(G t).val (Fin.last n) j.succ‖ :=
      (hcont j.succ).norm.eventually (lt_mem_nhds (by show δ / 2 < ‖(G 0).val (Fin.last n) j.succ‖; rw [hG0, ← hδ]; linarith))
    have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖(G t).val (Fin.last n) 0‖ * R' < δ / 2 :=
      ((hcont 0).norm.mul continuousAt_const).eventually (gt_mem_nhds (by show ‖(G 0).val (Fin.last n) 0‖ * R' < δ / 2; rw [hG0, hg0]; simp; exact hδ0))
    have hev : (fun t : ℝ => TT L φ β (G t)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [e1, e2] with t h1 h2
      refine TT_zero L φ β _ fun hv => hβ0 _ ?_
      have hn : 0 < ‖(G t).val (Fin.last n) 0‖ := norm_pos_iff.mpr hv
      have a1 : ‖cx (G t) j‖ ≤ ‖cx (G t)‖ := norm_le_pi_norm _ j
      have a2 : R' < ‖cx (G t) j‖ := by
        unfold cx
        rw [norm_div, lt_div_iff₀ hn, mul_comm]
        linarith
      have := le_max_left R 0
      linarith
    show deriv (fun t : ℝ => TT L φ β (G t)) 0 = 0
    rw [hev.deriv_eq]; simp
  · intro y
    funext g
    by_cases hv : g.val (Fin.last n) 0 = 0
    · rw [TT_zero _ _ _ _ (fun h => absurd hv h), TT_zero _ _ _ _ (fun h => absurd (by rw [mul_rowUnipotent_apply_zero]; exact hv) h)]
    · obtain ⟨d1, d2, d3⟩ := (hC 𝕜 n g hv).2.2.2 y
      have hv' : (g * ur y).val (Fin.last n) 0 ≠ 0 := by rw [d1]; exact hv
      unfold TT
      rw [dif_neg hv, dif_neg hv', d2, d3]
      have : Units.mk0 _ hv' = Units.mk0 _ hv := Units.ext d1
      rw [this, d1]

end GeneralLinearForms.Proofs₂.BigCellInducedSection
