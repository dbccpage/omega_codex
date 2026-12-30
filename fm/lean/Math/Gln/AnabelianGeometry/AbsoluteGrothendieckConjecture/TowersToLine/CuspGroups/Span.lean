import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.AdditiveFunctionForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.FixedElementsAlgebraic

namespace AbsoluteGrothendieck.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem form_sum_smul₃ {h n : ℕ} (b : Fin n → ℂ_[p]) (c : Fin n → Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form (∑ j, b j • c j) a = ∑ j, b j * form (c j) a := by
  simp only [form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem form_ab_mem_weightOne {X : Ctx p} (A : Arith X) (M : Mod X) (z : Pt M) (hz : z.Alg A) (j : Fin (M.d + 1)) :
    (fun v => form (z.c j) (M.ab v)) ∈ WeightOneHomomorphisms A M.V := by
  obtain ⟨U, hU, hUa⟩ := hz
  refine ⟨?_, fun v hv v' hv' => by simp only [ab_mul₃ M hv hv', form_add_right₂], U, hU,
    fun u hu v hv => ⟨(hUa u hu v hv).1, (hUa u hu v hv).2 j⟩⟩
  show ContinuousOn (fun v => ∑ i, GaussFieldAbelConverse.zc p (M.ab v i) * z.c j i) M.V
  exact continuousOn_finsetSum _ fun i _ =>
    (continuous_zc_cuspGroups.comp_continuousOn (isHom_ab_apply₅ M i).1).mul continuousOn_const

theorem chi_ne_zero₃ (σ : padicAbsGaloisGroup p) : chi p σ ≠ 0 := by
  intro h0
  have := AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂ ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p])
  rw [show GaussFieldAbelConverse.zc p ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p]) = chi p σ from rfl, h0, norm_zero] at this
  exact Units.ne_zero _ (norm_eq_zero.1 this.symm)

theorem eq_zero_of_sum_mul_form_eq_zero₂ {X : Ctx p} (M : Mod X) (z : Pt M) (d : Fin (M.d + 1) → ℂ_[p])
    (hd : ∀ v ∈ M.V, ∑ j, d j * form (z.c j) (M.ab v) = 0) : d = 0 := by
  classical
  have h1 : ∑ j, d j • z.c j = 0 := by
    funext i
    obtain ⟨v, hv, hab⟩ := exists_mem_ab_eq₅ M (Pi.single i 1)
    have := hd v hv
    rw [hab] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [form, Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  funext j
  exact Fintype.linearIndependent_iff.1 z.c_ind d h1 j

theorem algebraicFormsSpan_of_in (p : ℕ) [Fact p.Prime] (h : In p) : AlgebraicFormsSpan p := by
  intro X A M z hz
  refine ⟨form_ab_mem_weightOne A M z hz, fun w hw hor => ?_⟩
  have h0 : ∀ v ∈ M.V, M.ab v = 0 → w v = 0 := by
    intro v hv hv0
    rcases hor with hF | hK
    · exact ((hF ⟨v, hv⟩).1 hv0) _ (restrict_mem_weightOneHom₂ A hw)
    · exact hK v hv hv0
  obtain ⟨c, hc⟩ := additive_factor_through_form M hw.1 hw.2.1 h0
  have hWt : M.FormHasWeight 1 c := by
    have := restrict_mem_weightOneHom₂ A hw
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
    have := congrFun (eq_zero_of_sum_mul_form_eq_zero₂ M z _ hd) j
    simp only [Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  choose a ha using fun j => exists_algebraMap_eq_of_fixed_by_open₂ U hUo (b j) (fun u hu => by
    have := hfix u⁻¹ (U.inv_mem hu) j
    rwa [inv_inv] at this)
  refine ⟨a, fun v hv => ?_⟩
  rw [hwb v hv]
  exact Finset.sum_congr rfl fun j _ => by rw [ha j]

end
end AbsoluteGrothendieck.TowerFormsPoints.CU
