import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.EntryFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinRecursion.ConjugateCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.Properties

open Filter Complex MeasureTheory Set Matrix
open scoped Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.CapelliOperatorAdjoint
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet RamanujanSelberg GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def Off (K : Set (Mx n 𝕜)) (F : GL (Fin n) 𝕜 → ℂ) : Prop := ∀ g, vl g ∉ K → F g = 0

theorem extendByZero_eq_zero_of_vanishesOff {K : Set (Mx n 𝕜)} {F : GL (Fin n) 𝕜 → ℂ} (h : Off K F) {x : Mx n 𝕜} (hx : x ∉ K) : ex0 F x = 0 := by
  by_cases hu : IsUnit (Matrix.of x)
  · rw [ex0, dif_pos hu]; exact h _ hx
  · rw [ex0, dif_neg hu]

theorem extendByZero_eventuallyEq_zero {K : Set (Mx n 𝕜)} {F : GL (Fin n) 𝕜 → ℂ} (hK : IsClosed K) (h : Off K F) {x : Mx n 𝕜} (hx : x ∉ K) :
    ex0 F =ᶠ[𝓝 x] fun _ => 0 :=
  Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hx) fun _ hy => extendByZero_eq_zero_of_vanishesOff h hy

theorem vanishesOff_partialDeriv {K : Set (Mx n 𝕜)} {F : GL (Fin n) 𝕜 → ℂ} (hK : IsClosed K) (h : Off K F) (k b : Fin n) : Off K (pd k b F) := by
  intro g hg
  have e : fderiv ℝ (ex0 F) (vl g) = 0 := by
    rw [(extendByZero_eventuallyEq_zero hK h hg).fderiv_eq]; simp
  rw [partialDeriv_eq_entryDeriv_extendZero, P, D, D, e]; simp

theorem smoothGL_partialDeriv_of_smooth {F : GL (Fin n) 𝕜 → ℂ} (h : Sm F) (k b : Fin n) : Sm (pd k b F) :=
  smooth_of_contDiffOn (partialDeriv_eq_entryDeriv_extendZero k b F) (contDiffOn_entryDeriv ((smooth_iff_contDiffOn_extendZero F).1 h) k b)

theorem fold {K : Set (Mx n 𝕜)} {F : GL (Fin n) 𝕜 → ℂ} (hK : IsClosed K) (h : Off K F) (hs : Sm F) (c : Fin n → Fin n) (l : List (Fin n)) :
    Sm (l.foldr (fun b h => pd (c b) b h) F) ∧ Off K (l.foldr (fun b h => pd (c b) b h) F) := by
  induction l with
  | nil => exact ⟨hs, h⟩
  | cons b l ih => exact ⟨smoothGL_partialDeriv_of_smooth ih.1 _ _, vanishesOff_partialDeriv hK ih.2 _ _⟩

theorem Sm_pdet_of_Sm {F : GL (Fin n) 𝕜 → ℂ} (hs : Sm F) : Sm (partialDerivDet F) := by
  refine smooth_of_contDiffOn (Ψ := fun x => ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) * ex0 ((List.finRange n).foldr (fun b h => pd (σ b) b h) F) x) ?_ ?_
  · intro g; simp only [extendZero_apply_toMatrix]; rfl
  · refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
    exact (smooth_iff_contDiffOn_extendZero _).1 (fold (K := univ) isClosed_univ (fun g hg => absurd (mem_univ _) hg) hs _ _).1

theorem Off_pdet_of_isClosed {K : Set (Mx n 𝕜)} {F : GL (Fin n) 𝕜 → ℂ} (hK : IsClosed K) (h : Off K F) (hs : Sm F) : Off K (partialDerivDet F) := by
  intro g hg
  unfold partialDerivDet
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [(fold hK h hs _ _).2 g hg, mul_zero]

theorem smoothGL_mul_of_smooth {F G : GL (Fin n) 𝕜 → ℂ} (hF : Sm F) (hG : Sm G) : Sm (fun g => F g * G g) := by
  rw [smooth_iff_contDiffOn_extendZero, extendZero_mul₄]; exact ((smooth_iff_contDiffOn_extendZero F).1 hF).mul ((smooth_iff_contDiffOn_extendZero G).1 hG)

theorem glob {K : Set (Mx n 𝕜)} {F : GL (Fin n) 𝕜 → ℂ} (hs : Sm F) (hK : IsCompact K) (hU : K ⊆ U n 𝕜) (h : Off K F) :
    Cpt (ex0 F) ∧ ContDiff ℝ (⊤ : ℕ∞) (ex0 F) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (ex0 F) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ K
    · exact ((smooth_iff_contDiffOn_extendZero F).1 hs).contDiffAt (U_open.mem_nhds (hU hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (extendByZero_eventuallyEq_zero hK.isClosed h hx)
  refine ⟨⟨hc.continuous, HasCompactSupport.intro hK fun x hx => extendByZero_eq_zero_of_vanishesOff h hx, ?_⟩, hc⟩
  have : tsupport (ex0 F) ⊆ K := closure_minimal (fun x hx => by
    by_contra hn; exact hx (extendByZero_eq_zero_of_vanishesOff h hn)) hK.isClosed
  intro x hx
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hU (this hx)))

theorem groupIntegral_eq_integral_extendByZero [MeasurableSpace 𝕜] (μ : Measure 𝕜) (A : GL (Fin n) 𝕜 → ℂ) :
    GeneralLinearIntegral μ A = ∫ x, ex0 (fun g => A g / md g.val.det ^ n) x ∂muM μ n n := by
  unfold GeneralLinearIntegral
  congr 1; ext x
  by_cases h : IsUnit (Matrix.of x)
  · simp only [ex0, dif_pos h]; rfl
  · simp [ex0, h]

theorem ch_zero_natCast_eq_md_pow (t : 𝕜ˣ) : ch ((0, (n : ℂ)) : CharacterEntry) t = md t.val ^ n := by
  have hp : 0 < md t.val := (GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.main GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜).2.1 _ t.ne_zero
  unfold ch
  rw [zpow_zero, one_mul, Complex.exp_nat_mul, ← ofReal_exp, Real.exp_log hp]

end GeneralLinearForms.Proofs₂.CapelliOperatorAdjoint
