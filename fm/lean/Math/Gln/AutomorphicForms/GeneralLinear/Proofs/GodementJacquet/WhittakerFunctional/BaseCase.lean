import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.LowerTriangularValue

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerFunctionalBaseCase
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem ind_wd (hr1 : St_r1) {n : ℕ} (χ : ℕ → ℝˣ → ℂ) (f : GL (Fin n) ℝ → ℂ) (hi : Ind χ f) (hs : IsSmoothOnRealGroup f) :
    ∀ w : List (Fin n × Fin n), Ind χ (wd w f) ∧ IsSmoothOnRealGroup (wd w f) := by
  intro w
  induction w with
  | nil => exact ⟨hi, hs⟩
  | cons p w ih =>
    obtain ⟨h1, h2, -⟩ := (hr1 n (wd w f) ih.2).2.2.2.1 p
    exact ⟨h2 χ ih.1, h1⟩

theorem ub (hr1 : St_r1) {n : ℕ} (χ : ℕ → ℝˣ → ℂ) (A : ℝ) (r : ℕ)
    (hA : ∀ (f : GL (Fin n) ℝ → ℂ), Ind χ f → IsSmoothOnRealGroup f →
      (∃ B, HasOrthogonalDerivativeBound 0 f B) ∧ ∀ (B : ℝ) (g : GL (Fin n) ℝ) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → HasOrthogonalDerivativeBound 0 f B →
        HasOrthogonalDerivativeBound 0 (fun x : GL (Fin n) ℝ => f (x * g)) (A * C ^ r * B))
    (htw : transposeInverse₃ (wl n : GL (Fin n) ℝ) = wl n)
    (f : GL (Fin n) ℝ → ℂ) (hi : Ind χ f) (hs : IsSmoothOnRealGroup f) (N : ℕ) (B : ℝ) (hB : HasOrthogonalDerivativeBound N f B) :
    HasDerivativeGrowthBound r N (A * B) (fun g => f (wl n * g)) := by
  intro w hw g C hC hg
  rw [wd_left]
  obtain ⟨hiw, hsw⟩ := ind_wd hr1 χ f hi hs w
  have h0 : HasOrthogonalDerivativeBound 0 (wd w f) B := by
    intro w' hw' x hx
    have : w' = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw')
    subst this
    exact hB w hw x hx
  have := (hA (wd w f) hiw hsw).2 B g C hC hg h0 [] le_rfl (wl n) htw
  calc ‖wd w f (wl n * g)‖ ≤ A * C ^ r * B := this
    _ = A * B * C ^ r := by ring

theorem main : ReductionTheory.St_mat → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → ConverseTheoremPreliminaries.St_r1 → ConverseTheoremPreliminaries.InducedDerivativeBounds → St_ext → LongElementTranslateInvariance := by
  intro _ hwl hr1 hr3 hext n c hc
  have hwl2 : (wl n : GL (Fin n) ℝ) * wl n = 1 := (hwl ℝ n).2.2.1
  have htw : transposeInverse₃ (wl n : GL (Fin n) ℝ) = wl n := (hwl ℝ n).2.1
  have hmod : ConverseTheoremPreliminaries.Mod (fun i => realQuasiCharacter₂ (c i)) := ((hext n c).1 hc).1
  obtain ⟨A, r, hA⟩ := hr3 n (fun i => realQuasiCharacter₂ (c i)) 0 hmod
  refine ⟨fun f _ f' _ c' => rfl, fun f y g => by simp only [mul_assoc],
    ⟨r, 0, fun N => ⟨A, fun f hf => ⟨⟨smo_comp_mul_left f _ hf.2, fun N' => ?_⟩,
      fun B hB => ub hr1 _ A r hA htw f hf.1 hf.2 N B hB⟩⟩⟩,
    fun f _ l' h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _), ⟨diagonalCharacterProduct₂ c, ?_, torusCharacter_one c, ?_⟩, ?_, ?_⟩
  · obtain ⟨A', r', hA'⟩ := hr3 n (fun i => realQuasiCharacter₂ (c i)) N' hmod
    obtain ⟨B, hB⟩ := (hA' f hf.1 hf.2).1
    exact ⟨A * B, ub hr1 _ A r hA htw f hf.1 hf.2 N' B hB⟩
  · refine continuousOn_finsetProd _ fun i _ => ?_
    intro γ hγ
    have hd : γ.val (Fin.rev i) (Fin.rev i) ≠ 0 := by
      have hu : ∀ a b : Fin n, b < a → (wl n * γ * wl n : GL (Fin n) ℝ).val a b = 0 := by
        intro a b hab
        rw [conj_apply, hγ _ _ (Or.inl (Fin.rev_lt_rev.2 hab)), if_neg]
        intro h; exact (ne_of_gt hab) (Fin.rev_injective h)
      have hdet : (wl n * γ * wl n : GL (Fin n) ℝ).val.det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).1 (wl n * γ * wl n).isUnit).ne_zero
      rw [det_of_isUpperTriangular (fun a b h => hu a b h)] at hdet
      rw [← conj_apply]; exact Finset.prod_ne_zero_iff.1 hdet i (Finset.mem_univ _)
    have hcont : Continuous fun γ : GL (Fin n) ℝ => γ.val (Fin.rev i) (Fin.rev i) := by
      have h0 : Continuous fun g : GL (Fin n) ℝ => (g.val : Matrix (Fin n) (Fin n) ℝ) := Units.continuous_val
      exact (continuous_apply _).comp ((continuous_apply _).comp h0)
    exact ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := om1 (c i) i)
      (f := fun γ : GL (Fin n) ℝ => γ.val (Fin.rev i) (Fin.rev i)) (continuousAt_om1 (c i) i hd) hcont.continuousAt)
  · intro f hf _ γ hγ
    show f (wl n * γ) = diagonalCharacterProduct₂ c γ * f (wl n * 1)
    rw [mul_one]
    exact low_eq hwl2 c f hf.1 γ hγ
  · intro f _ hz
    exact hz 1 (subgroup_condition_one n)
  · intro f _ _ hp
    have h1 := hp 1 (subgroup_condition_one n)
    rw [sup_one, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at h1
    refine ⟨h1, fun h => ?_⟩
    show 0 < (f (wl n * 1)).re
    rwa [mul_one]

end GeneralLinearForms.GodementJacquet.WhittakerFunctionalBaseCase
