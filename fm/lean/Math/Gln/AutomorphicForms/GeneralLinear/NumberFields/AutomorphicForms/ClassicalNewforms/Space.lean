import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Basic

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (HasEigenvalue Whittaker Rapid ex)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace Space
open InnerProductSpace Laplacian
variable (κ : ArchimedeanType) {f f' : ℍ → ℂ} {g : M2} {μ : ℂ}

lemma eig_star (H : HasEigenvalue μ f) (hμ : conj μ = μ) : HasEigenvalue μ (star f) := by
  have e : star f ∘ ofComplex = conjCLE ∘ (f ∘ ofComplex) := rfl
  refine ⟨e ▸ conjCLE.contDiff.comp_contDiffOn H.1, fun z => ?_⟩
  have := congrArg conj (H.2 z)
  rw [e, laplacian_CLE_comp_left]
  simpa [hμ] using this

lemma eig_J (H : HasEigenvalue μ f) : HasEigenvalue μ fun z => f (J • z) := by
  let L : ℂ ≃L[ℝ] ℂ := conjCLE.trans (.neg ℝ)
  have hL (z : ℂ) : L z = -conj z := rfl
  have e : Set.EqOn ((fun z => f (J • z)) ∘ ofComplex) ((f ∘ ofComplex) ∘ L) {z : ℂ | 0 < z.im} := fun z hz => by
    simp only [Function.comp, hL]
    rw [← ofComplex_apply (J • _), coe_J_smul, ofComplex_apply_of_im_pos hz]
  refine ⟨(H.1.comp L.contDiff.contDiffOn fun z hz => by simpa [hL] using hz).congr e, fun z => ?_⟩
  have := H.2 (J • z)
  rw [(laplacian_congr_nhds (e.eventuallyEq_of_mem (isOpen_upperHalfPlaneSet.mem_nhds z.2))).eq_of_nhds, ← this,
    show (J • z).im = z.im by rw [← coe_im, coe_J_smul]; simp, coe_J_smul, ← hL]
  have := L.iteratedFDerivWithin_comp_right (f ∘ ofComplex) uniqueDiffOn_univ (Set.mem_univ (L z)) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at this
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, this, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply]
  simp [hL]

lemma norm_act (hg : g.det ≠ 0) (f : ℍ → ℂ) (z : ℍ) :
    ‖act κ f g z‖ * √z.im ^ κ.k = ‖f (gl g • z)‖ * √(gl g • z).im ^ κ.k := by
  rw [act_apply' κ f hg, UpperHalfPlane.im_smul_eq_div_normSq, gl_det hg, ← denom_gl hg, normSq_eq_norm_sq,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (abs_nonneg _), div_zpow, mul_zpow]
  simp only [norm_mul, norm_zpow, norm_inv, norm_σ, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), zpow_neg]
  ring
lemma le_act (hg : g.det ≠ 0) {C : ℝ} (H : IsWeightedBoundedBy κ f C) : IsWeightedBoundedBy κ (act κ f g) C := fun z => by rw [norm_act κ hg]; exact H _

lemma conj_mu (t : ℝ) : conj (1 / 4 + (t : ℂ) ^ 2) = 1 / 4 + (t : ℂ) ^ 2 := by simp [map_ofNat]
lemma sol_act (hg : g.det ≠ 0) (H : Sol κ f) : Sol κ (act κ f g) := by
  cases κ with
  | hol w => exact (MDifferentiable.slash H _ _).const_smul _
  | maass t =>
    have pos {f : ℍ → ℂ} {g : M2} (hg : 0 < g.det) (H : Sol (.maass t) f) : Sol (.maass t) (act (.maass t) f g) := by
      have : act (.maass t) f g = fun z => f (gl g • z) := by ext z; simp [act_apply _ _ hg, ArchimedeanType.k]
      rw [this]
      refine HasEigenvalue.comp_gl H ?_
      have := gl_det hg.ne'
      rw [Matrix.GeneralLinearGroup.val_det_apply] at this
      rw [this]; exact_mod_cast hg
    refine hg.lt_or_gt.elim (fun h => ?_) (pos · H)
    rw [show g = dg (-1) 1 * (dg (-1) 1 * g) by rw [← mul_assoc]; simp [dg, ← Matrix.one_fin_two],
      act_mul _ _ (by simp) (by simp [hg])]
    refine pos (by simp [h]) ?_
    rw [show act (.maass t) f (dg (-1) 1) = star fun z => f (J • z) from funext (act_J _ _)]
    exact eig_star (eig_J H) (conj_mu t)

lemma Gamma_le {M N : ℕ} (h : M ∣ N) : Γ(N) ≤ Γ(M) := fun γ hγ => by
  rw [Gamma_mem] at hγ ⊢
  have c (x : ℤ) : (x : ZMod M) = ZMod.castHom h (ZMod M) (x : ZMod N) := by simp
  simp only [c, hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2, map_one, map_zero, and_self]

lemma inV_act (hg : g.det ≠ 0) (H : InV κ f) : InV κ (act κ f g) := by
  obtain ⟨h1, ⟨C, h2⟩, M, hM, h3⟩ := H
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨N, hN, h⟩ := exists_Gamma_le_conj (.mkOfDetNeZero g hg) M
  refine ⟨sol_act κ hg h1, ⟨C, le_act κ hg h2⟩, N, Nat.pos_of_ne_zero hN, fun γ hγ => ?_⟩
  obtain ⟨δ, hδ, e⟩ := h γ hγ
  rw [act_slash κ f hg (δ := δ), h3 δ hδ]
  exact (congrArg Units.val (eq_mul_inv_iff_mul_eq.1 e)).symm

lemma inV_iff : f ∈ V κ ↔ InV κ f := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem f h => exact h
  | zero =>
    refine ⟨?_, ⟨0, fun z => by simp⟩, 1, one_pos, fun γ _ => by simp⟩
    cases κ with
    | hol w => exact mdifferentiable_const
    | maass t => exact HasEigenvalue.zero
  | add f f' _ _ h h' =>
    obtain ⟨h1, ⟨C, h2⟩, M, hM, h3⟩ := h
    obtain ⟨h1', ⟨C', h2'⟩, M', hM', h3'⟩ := h'
    refine ⟨?_, ⟨C + C', fun z => ?_⟩, M * M', mul_pos hM hM', fun γ hγ => ?_⟩
    · cases κ with
      | hol w => exact MDifferentiable.add h1 h1'
      | maass t => exact HasEigenvalue.add h1 h1'
    · refine le_trans ?_ (add_le_add (h2 z) (h2' z))
      rw [← add_mul]; gcongr; exact norm_add_le _ _
    · rw [SlashAction.add_slash, h3 γ (Gamma_le (dvd_mul_right _ _) hγ), h3' γ (Gamma_le (dvd_mul_left _ _) hγ)]
  | smul c f _ h =>
    obtain ⟨h1, ⟨C, h2⟩, M, hM, h3⟩ := h
    refine ⟨?_, ⟨‖c‖ * C, fun z => ?_⟩, M, hM, fun γ hγ => ?_⟩
    · cases κ with
      | hol w => exact MDifferentiable.const_smul _ h1
      | maass t => exact HasEigenvalue.smul h1 c
    · rw [Pi.smul_apply, norm_smul, mul_assoc]; gcongr; exact h2 z
    · rw [ModularForm.SL_smul_slash, h3 γ hγ]

lemma act_mem (hg : g.det ≠ 0) (H : f ∈ V κ) : act κ f g ∈ V κ := (inV_iff κ).2 (inV_act κ hg ((inV_iff κ).1 H))
lemma slash_mem (γ : SL(2, ℤ)) (H : f ∈ V κ) : f ∣[κ.k] γ ∈ V κ := act_ratCastSL_eq_slash κ f γ ▸ act_mem κ (by simp) H

lemma star_slash (f : ℍ → ℂ) (γ : SL(2, ℤ)) : star f ∣[(0 : ℤ)] γ = star (f ∣[(0 : ℤ)] γ) := by
  ext z; simp [ModularForm.SL_slash_apply]

lemma refl_mem (H : f ∈ V κ) : κ.refl f ∈ V κ := by
  cases κ with
  | hol w => exact H
  | maass t =>
    obtain ⟨h1, ⟨C, h2⟩, M, hM, h3⟩ := (inV_iff _).1 (act_mem _ (g := dg (-1) 1) (by simp) H)
    rw [refl_maass]
    exact (inV_iff _).2 ⟨eig_star h1 (conj_mu t), ⟨C, fun z => by simpa using h2 z⟩, M, hM, fun γ hγ =>
      (star_slash _ γ).trans (congrArg star (h3 γ hγ))⟩

lemma cont (H : f ∈ V κ) : Continuous f := by
  have := ((inV_iff κ).1 H).1
  cases κ with
  | hol w => exact MDifferentiable.continuous this
  | maass t => exact HasEigenvalue.continuous this

lemma refl_act (hg : g.det ≠ 0) (h : g 0 1 = 0 ∧ g 1 0 = 0 ∨ g 0 0 = 0 ∧ g 1 1 = 0) (f : ℍ → ℂ) :
    κ.refl (act κ f g) = act κ (κ.refl f) g := by
  cases κ with
  | hol w => rfl
  | maass t =>
    ext z
    have : gl g • J • z = J • gl g • z := by
      rw [← mul_smul, ← mul_smul]
      rcases h with h | h
      · congr 1; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, gl_apply hg, h]
      · rw [← UpperHalfPlane.neg_smul]; congr 1; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, gl_apply hg, h]
    simp [ArchimedeanType.refl, act_apply' _ _ hg, ArchimedeanType.k, this]

end Space

theorem s_space : ∀ κ, St_space κ := fun κ =>
  ⟨fun _ => Space.inV_iff κ, fun f g h H => act_mul κ f (by intro e; simp [e] at H) (by intro e; simp [e] at H),
    fun f _ hx => act_scalar κ f hx,
    fun f _ hg => ⟨fun _ => Space.le_act κ hg, Space.sol_act κ hg, Space.act_mem κ hg, fun h => Space.refl_act κ hg h f⟩,
    fun _ H => ⟨Space.cont κ H, Space.refl_mem κ H⟩⟩
end GeneralLinearForms.ClassicalNewforms
