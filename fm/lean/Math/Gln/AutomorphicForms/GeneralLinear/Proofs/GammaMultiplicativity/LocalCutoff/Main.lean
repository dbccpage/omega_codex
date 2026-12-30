import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalCutoff.DeterminantNearOne
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.CutoffVector

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffVectorConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

open GeneralLinearForms.Proofs₂.TorusLaurentExpansion

theorem diagonal_one_eq_one {R : Type} [CommRing R] (m : ℕ) : dg (fun _ : Fin m => (1 : Rˣ)) = 1 := by
  apply Units.ext; simp [dg]

theorem uni_one {R : Type} [CommRing R] (m : ℕ) : Uni (1 : GL (Fin m) R) := fun a b _ => by simp [Matrix.one_apply]

theorem main : St_w0 → IndicatorMeanNeZero → ReductionTheory.ReductionTheoryDef3 → AdelicAnalysis.St_dif → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.LocalIwasawaDecomposition₃ → WhittakerRays.St_cut → ExistsCutoffVector := by
  intro hw0 hpos _ _ hb hc hp hm _ hiwa hcut k _ _ _ u m c ϖ t₀ c0 m0 hϖ t00 t01 hψ
  obtain ⟨μ, t, A, t0, t1, hKA, hlev, H⟩ := exists_cutoff_act hb hc hp hm hcut u m c t₀ c0 m0 t00 t01 hψ
  obtain ⟨w₀, a1, a2, a3⟩ := hw0 k u (m + 1) c t₀ t01 hψ
  have pne : ∀ x : Ad k, psi x ≠ 0 := fun x hx => by have := (hp k).2.1 x; rw [hx, norm_zero] at this; exact zero_ne_one this
  have p0 : psi (0 : Ad k) = 1 := by have := (hp k).2.2.2.1 0; rwa [map_zero] at this
  have hA : ∀ h, h ∈ A ↔ act μ w₀ (up m.le_succ h) ≠ 0 := by
    intro h
    constructor
    · intro hh
      obtain ⟨b, η, -, -, -, e⟩ := (H w₀ a1 a2).2 h hh
      rw [e, a3, mul_one]; exact pne _
    · intro hh; by_contra h1; exact hh ((H w₀ a1 a2).1 h h1)
  have inv : ∀ h, ∀ κ ∈ PrincipalCongruenceSubgroup₉ u m t, h * κ ∈ A ↔ h ∈ A := by
    intro h κ hκ
    have := up_kl hb hm t1 hκ
    rw [hA, hA, map_mul, hlev w₀ a2 _ this.1 this.2]
  have V0 := hpos k u m A t t0 inv (hKA 1 ⟨one_mem _, fun a b => by simp⟩)
  refine ⟨μ, _, V0, fun w w' ξ s hw hs hw' hs' hξ => ?_⟩
  have val : ∀ h, GammaMultiplicativity.lf u (act μ w) w' ξ s h = (if h ∈ A then 1 else 0) * (w 1 * w' 1) := by
    intro h
    unfold GammaMultiplicativity.lf
    by_cases hh : h ∈ A
    · obtain ⟨b, η, hUb, hη, e, e2⟩ := (H w hw hs).2 h hh
      have d1 : GeneralLinearGroup.det h = GeneralLinearGroup.det η := by rw [e, map_mul, ((hm _ m).z0 b).2.2.2.2.2.2 hUb, one_mul]
      have d2 : ‖(GeneralLinearGroup.det η).val‖ = 1 := norm_det_eq_one_of_mem_maximalCompact₆ hb u hη.1
      have d3 : ‖(GeneralLinearGroup.det η).val - 1‖ ≤ ‖t₀‖ := by
        rw [GeneralLinearGroup.val_det_apply]; exact det_near (hb k) _ (norm_nonneg _) t01 hη.2
      have e3 : w' h = psi (-(algebraMap k _ c * ev u (sup 0 b))) * w' 1 := by
        have h1 := hs' η hη.1 hη.2 1
        rw [one_mul] at h1
        rw [e, hw' b η hUb, h1, map_neg, neg_mul]
      have e4 : psi (algebraMap k _ c * ev u (sup 0 b)) * psi (-(algebraMap k _ c * ev u (sup 0 b))) = 1 := by
        rw [← (hp k).1, add_neg_cancel, p0]
      rw [if_pos hh, e2, e3, d1, hξ _ d2 d3, d2]
      simp only [ofReal_one, one_cpow, mul_one, one_mul]
      linear_combination (w 1 * w' 1) * e4
    · rw [if_neg hh, (H w hw hs).1 h hh]; ring
  unfold LocalTorusSeries
  rw [tsum_eq_single (0 : Fin m → ℤ)]
  · have e1 : (fun j : Fin m => ϖ ^ (0 : Fin m → ℤ) j) = fun _ => 1 := by funext j; simp
    have e2 : twoRhoPairing (0 : Fin m → ℤ) = 0 := by simp [twoRhoPairing]
    rw [e1, diagonal_one_eq_one, e2, zpow_zero, one_mul]
    simp only [one_mul, val]
    rw [compactMean_mul_const]; ring
  · intro l hl
    rw [compactMean_eq_zero hc u, mul_zero]
    intro κ hκ
    rw [val, if_neg, zero_mul]
    intro hh
    obtain ⟨b, η, hUb, hη, e, -⟩ := (H w hw hs).2 _ hh
    apply hl
    refine (hiwa k u m ϖ hϖ (dg (fun j => ϖ ^ l j) * κ)).unique ⟨1, κ, uni_one m, hκ, by rw [one_mul]⟩ ⟨b, η, hUb, hη.1, ?_⟩
    have e1 : (fun j : Fin m => ϖ ^ (0 : Fin m → ℤ) j) = fun _ => 1 := by funext j; simp
    rw [e1, diagonal_one_eq_one, mul_one]; exact e

end GeneralLinearForms.Proofs₂.CutoffVectorConstruction
