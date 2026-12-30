import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Transitivity.SuperdiagonalContinuity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellBumpSections
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev StrictUpperIndex (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def px (z : StrictUpperIndex (n + 1) → 𝕜) : Fin n → 𝕜 := fun j => z ⟨(0, j.succ), Fin.succ_pos j⟩
def py (z : StrictUpperIndex (n + 1) → 𝕜) : StrictUpperIndex n → 𝕜 := fun p => z ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.2 p.2⟩

theorem px_jn_eq (x : Fin n → 𝕜) (y : StrictUpperIndex n → 𝕜) : px (jn x y) = x := by funext j; simp [px, jn]
theorem py_jn_eq (x : Fin n → 𝕜) (y : StrictUpperIndex n → 𝕜) : py (jn x y) = y := by funext p; simp [py, jn, p.2]
theorem jn_px_py (z : StrictUpperIndex (n + 1) → 𝕜) : jn (px z) (py z) = z := by
  funext ⟨⟨a, b⟩, h⟩
  revert h
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;> intro h
  · simp at h
  · simp [jn, px]
  · simp at h
  · have h' : a < b := Fin.succ_lt_succ_iff.1 h
    simp [jn, py, h']

theorem restriction_longWeyl_mul_upperUnipotent (Nj : LongestWeylUnipotentFactorisation) (F : GL (Fin (n + 1)) 𝕜 → ℂ) (z : StrictUpperIndex (n + 1) → 𝕜) : res F (px z) (wl n * nN (py z)) = F (wl (n + 1) * nN z) := by
  unfold JacquetFunctionals.res
  rw [← Nj, jn_px_py, mp, JacquetFunctionalTransitivity.md_det_wl_mul_uni_eq_one _ (GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_uni _)]
  simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_prod_jn : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : (E × (Fin n → 𝕜)) × (StrictUpperIndex n → 𝕜) => (q.1.1, jn q.1.2 q.2) := by
  refine ContDiff.prodMk (contDiff_fst.comp contDiff_fst) (contDiff_pi.2 ?_)
  rintro ⟨⟨a, b⟩, h⟩
  revert h
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;> intro h
  · simp at h
  · simp only [jn, Fin.cases_zero, Fin.cases_succ]
    fun_prop
  · simp at h
  · have h' : a < b := Fin.succ_lt_succ_iff.1 h
    simp only [jn, Fin.cases_succ, dif_pos h']
    fun_prop

theorem Bp_comp_jn {φ : E × (StrictUpperIndex (n + 1) → 𝕜) → ℂ} (hφ : IsSmoothCompactlySupported φ) : IsSmoothCompactlySupported fun q : (E × (Fin n → 𝕜)) × (StrictUpperIndex n → 𝕜) => φ (q.1.1, jn q.1.2 q.2) := by
  refine ⟨hφ.1.comp contDiff_prod_jn, ?_⟩
  have hc : Continuous fun q : E × (StrictUpperIndex (n + 1) → 𝕜) => ((q.1, px q.2), py q.2) := by
    unfold px py; fun_prop
  refine HasCompactSupport.intro (hφ.2.image hc) fun q hq => image_eq_zero_of_notMem_tsupport fun hm => hq ⟨_, hm, ?_⟩
  simp only [px_jn_eq, py_jn_eq]

theorem main : CellSectionSmoothFamily → LongestWeylUnipotentFactorisation → ExponentListShiftRules → BigCellBumpExtension := by
  intro celq Nj _ 𝕜 _ n L
  induction n with
  | zero =>
    intro E _ _ _ φ hφ
    refine ⟨fun e _ => φ (e, 0), ⟨fun q => φ (q.1, 0), (hφ.1.comp (contDiff_fst.prodMk contDiff_const)).contDiffOn, fun _ _ => rfl⟩,
      fun e => ⟨fun _ => ⟨fun _ => φ (e, 0), contDiffOn_const, fun _ => rfl⟩, fun y t g _ => by simp⟩,
      ⟨Prod.fst '' tsupport φ, hφ.2.image continuous_fst, fun e he => ?_⟩, fun e x => ?_⟩
    · funext g
      exact image_eq_zero_of_notMem_tsupport fun hm => he ⟨_, hm, rfl⟩
    · have : x = 0 := funext fun p => p.1.1.elim0
      rw [this]
  | succ n ih =>
    intro E _ _ _ φ hφ
    obtain ⟨f', j', m', k', v'⟩ := ih (E × (Fin n → 𝕜)) _ (Bp_comp_jn hφ)
    obtain ⟨c1, c2, c3, c4⟩ := celq 𝕜 n L E f' j' m' k'
    refine ⟨_, c1, c2, c3, fun e z => ?_⟩
    have h := congrFun (c4 e (px z)) (wl n * nN (py z))
    rw [v', restriction_longWeyl_mul_upperUnipotent Nj, jn_px_py] at h
    exact h

end GeneralLinearForms.Proofs₂.BigCellBumpSections
