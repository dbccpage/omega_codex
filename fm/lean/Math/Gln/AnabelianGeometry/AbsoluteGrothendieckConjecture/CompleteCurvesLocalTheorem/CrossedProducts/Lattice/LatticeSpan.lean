import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Statements.Tower

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.CU
export _root_.AbsoluteGrothendieck.TowerFormsPoints.CU (exists_algebraMap_eq_of_fixed_by_open₂ chi_ne_zero₃ mem_cyc_of_conj_mem_cyc_conj mul_comm_of_mem_cyc₄ cyc_le_of_isOpen_of_mem form_add_right₂ form_sum_smul₃ additiveOn_apply_padicPower additiveOn_apply_inv
  continuous_zc_cuspGroups)
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.CU

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_weightHoms_one_of_algebraic {X : Ctx p} (A : Arith X.toBase) {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₂ A V) :
    (fun v : V => w v) ∈ HomsOfWeight₂ p X.ρ V 1 := by
  obtain ⟨hwc, hwa, U, hU, hUa⟩ := hw
  refine ⟨(U.comap (padicInertiaSubgroup p).subtype) ⊓ X.H0, ?_, inf_le_right, ⟨?_, ?_⟩, ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_comap]
    exact (hU.preimage continuous_subtype_val).inter X.hyp.1.2.1
  · exact hwc.comp_continuous continuous_subtype_val (fun v => v.2)
  · intro u v; exact hwa u u.2 v v.2
  · intro σ hσ u hu
    have hσU : ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ∈ U := hσ.1
    let g : A.G1 := ⟨((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem σ).1 σ.2⟩
    have hres : A.ρ1 g = X.ρ σ := A.res σ g rfl
    obtain ⟨-, he⟩ := hUa g hσU u u.2
    show w (X.ρ σ (u : X.F)) = _
    rw [← hres, he, zpow_one]
    rfl

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.CU
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints
noncomputable section
variable {p : ℕ} [Fact p.Prime]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.CU
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem point_form_mem_algebraic_functions {X : Ctx p} (A : Arith X.toBase) (M : Mod X) (z : Pt M) (hz : (ClosedSurfaceGroupGalois.L0.Pt.Alg z) A) (j : Fin (M.d + 1)) :
    (fun v => form (z.c j) (M.ab v)) ∈ WeightOneHoms₂ A M.V := by
  obtain ⟨U, hU, hUa⟩ := hz
  refine ⟨?_, fun v hv v' hv' => by simp only [ab_mul_of_mem₃ M hv hv', form_add_right₂], U, hU,
    fun u hu v hv => ⟨(hUa u hu v hv).1, (hUa u hu v hv).2 j⟩⟩
  show ContinuousOn (fun v => ∑ i, GaussFieldAbelConverse.zc p (M.ab v i) * z.c j i) M.V
  exact continuousOn_finsetSum _ fun i _ =>
    (continuous_zc_cuspGroups.comp_continuousOn (isHom_ab_coord₆ M i).1).mul continuousOn_const

theorem algebraicFormsSpan_holds₆ (p : ℕ) [Fact p.Prime] (h : In p) : AlgebraicFormsSpan p := by
  intro X A M z hz
  refine ⟨point_form_mem_algebraic_functions A M z hz, fun w hw hor => ?_⟩
  have h0 : ∀ v ∈ M.V, M.ab v = 0 → w v = 0 := by
    intro v hv hv0
    rcases hor with hF | hK
    · exact ((hF ⟨v, hv⟩).1 hv0) _ (mem_weightHoms_one_of_algebraic A hw)
    · exact hK v hv hv0
  obtain ⟨c, hc⟩ := additive_factor_through_ab_form M hw.1 hw.2.1 h0
  have hWt : M.ClosedFormHasWeight 1 c := by
    have := mem_weightHoms_one_of_algebraic A hw
    have he : (fun v : M.V => form c (M.ab v)) = fun v : M.V => w v :=
      funext fun v => (hc v v.2).symm
    show (fun v : M.V => form c (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V 1
    rw [he]; exact this
  have hspan := (((h.ex.2.2.2 X).2.2 M).2.2.2.2 z).1 c hWt
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 hspan
  have hwb : ∀ v ∈ M.V, w v = ∑ j, b j * form (z.c j) (M.ab v) := by
    intro v hv; rw [hc v hv, ← hb, form_sum_smul₃]
  obtain ⟨-, -, U1, hU1, hU1a⟩ := hw
  obtain ⟨U2, hU2, hU2a⟩ := hz
  let U : Subgroup (padicAbsGaloisGroup p) := U1 ⊓ U2 ⊓ A.G1
  have hUo : IsOpen (U : Set (padicAbsGaloisGroup p)) := by
    show IsOpen (((U1 ⊓ U2 ⊓ A.G1 : Subgroup (padicAbsGaloisGroup p))) : Set (padicAbsGaloisGroup p))
    rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hU1.inter hU2).inter A.G1_open
  have hfix : ∀ u ∈ U, ∀ j, u⁻¹ • b j = b j := by
    intro u hu
    let g : A.G1 := ⟨u, hu.2⟩
    have hgu : (g : padicAbsGaloisGroup p) = u := rfl
    have hd : ∀ v ∈ M.V, ∑ j, (u⁻¹ • b j - b j) * form (z.c j) (M.ab v) = 0 := by
      intro v hv
      obtain ⟨hρV, hwρ⟩ := hU1a g hu.1.1 v hv
      obtain ⟨-, hfρ⟩ := hU2a g hu.1.2 v hv
      rw [hwb _ hρV, hwb v hv] at hwρ
      simp only [hfρ, hgu, padicAbsGalois_smul_def, map_sum, map_mul] at hwρ
      have e1 : chi p u * ∑ j, (b j - galoisExtendCompletion u (b j)) * (galoisExtendCompletion u (form (z.c j) (M.ab v))) = 0 := by
        rw [Finset.mul_sum]
        rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hwρ
        rw [← hwρ]
        exact Finset.sum_congr rfl fun j _ => by ring
      have e1' := (mul_eq_zero.1 e1).resolve_left (chi_ne_zero₃ u)
      have hinv : ∀ x : ℂ_[p], galoisExtendCompletion u⁻¹ (galoisExtendCompletion u x) = x := fun x => by
        rw [← padicAbsGalois_smul_def, ← padicAbsGalois_smul_def]
        exact inv_smul_smul u x
      have e2 := congrArg (galoisExtendCompletion u⁻¹) e1'
      simp only [map_sum, map_mul, map_sub, hinv, map_zero] at e2
      simp only [padicAbsGalois_smul_def]
      exact e2
    intro j
    have := congrFun (eq_zero_of_sum_form_ab_eq_zero M z _ hd) j
    simp only [Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  choose a ha using fun j => exists_algebraMap_eq_of_fixed_by_open₂ U hUo (b j) (fun u hu => by
    have := hfix u⁻¹ (U.inv_mem hu) j
    rwa [inv_inv] at this)
  refine ⟨a, fun v hv => ?_⟩
  rw [hwb v hv]
  exact Finset.sum_congr rfl fun j _ => by rw [ha j]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.CU
end
