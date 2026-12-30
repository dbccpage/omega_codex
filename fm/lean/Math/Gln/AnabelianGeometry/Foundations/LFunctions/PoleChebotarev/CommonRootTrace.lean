import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PoleChebotarev.ContinuityConstants
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Tau
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.Density
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter

noncomputable section

open scoped Topology Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem tau_near_four_of_common_root {l p : ℕ} [Fact l.Prime] (hp : p.Prime) (hlp : l ≠ p) {ka K : Type} [Field ka]
    [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (hK : B.IsFunField ka K)
    (pi : B.HPlace ka K → Kˣ) {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (hW : IsUnramifiedOneModCube l W)
    (s : HE.GK K →* (EllAdicAlgClosure l)ˣ) (hsc : Continuous (fun g => (s g : EllAdicAlgClosure l)))
    (hs2 : ∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E)))
    (hs1 : ∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2)
    (f : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (et : HE.GK K →* (PadicAlgCl l)ˣ)
    (hH : IsHecke f ch) (hGal : GalOf pi f ch et)
    (b : EllAdicAlgClosure l) (S : Finset (B.HPlace ka K)) (hS : ∀ x, x ∉ S → twistedFrobeniusCharpolyEval pi j W s ch x b = 0)
    (h : HE.GK K) (hh : h ∈ HE.barPart p ⊤) (he : et h = 1) (ε : ℝ) (hε : 0 < ε) :
    ‖j (HE.tau W h) - 4‖ ≤ ε := by
  have hb : ‖b‖ = 1 := by
    obtain ⟨x0, hx0, -⟩ := cFDenL_holds p hp ka K hK ⊤ (by simp) 1 S
    have hq := hS x0 hx0
    unfold twistedFrobeniusCharpolyEval at hq
    obtain ⟨n, hn, hchn⟩ := hH.1
    have hcn : ((ch (piE pi (Finsupp.single x0 1)) : EllAdicAlgClosure l)) ^ n = 1 := by
      have := congrArg Units.val (hchn (piE pi (Finsupp.single x0 1)))
      simpa using this
    have hc : ‖(ch (piE pi (Finsupp.single x0 1)) : EllAdicAlgClosure l)‖ = 1 := by
      have := congrArg norm hcn
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp this
    exact norm_eq_one_of_pow_root_quadratic b _ _ x0.deg (place_deg_pos_of_isFunField hp hK x0) hc
      (norm_normalizedTrace_le_one j W hW s hs1 _) hq
  set δ : ℝ := min ε (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨R, hR, hbR⟩ := exists_norm_pow_sub_one_le_of_norm_eq_one b hb δ hδ0
  obtain ⟨u, hu⟩ := exists_unit_orderOf_eq l R hR
  obtain ⟨et0, hiff, hopen0, -, hfr⟩ := existsDegreeCharacter_holds l p hp ka K hK R hR u hu
  have he0 : et0 h = 1 := (hiff h).mpr (geometric_apply_eq_self_of_pow_card_pow_eq hp R hR h hh)
  have hcont : Continuous fun v : HE.GK K => j (HE.tau W (h * v)) :=
    (continuous_tau₂ j W hW).comp (continuous_mul_left h)
  have hnhd : (fun v : HE.GK K => j (HE.tau W (h * v))) ⁻¹' Metric.closedBall (j (HE.tau W h)) ε ∈
      𝓝 (1 : HE.GK K) := by
    apply hcont.continuousAt.preimage_mem_nhds
    simp only [mul_one]
    exact Metric.closedBall_mem_nhds _ hε
  obtain ⟨F, hF, hFs⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) _).mp hnhd
  set N : Subgroup (HE.GK K) := et.ker ⊓ et0.ker ⊓ F.fixingSubgroup with hN
  have hNo : IsOpen (N : Set (HE.GK K)) := by
    rw [hN, Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hGal.1.inter hopen0).inter F.fixingSubgroup_isOpen
  obtain ⟨x, hx, ph, hph, hmem⟩ := cFDenL_holds p hp ka K hK N hNo h (S ∪ f)
  have hxS : x ∉ S := fun h' => hx (Finset.mem_union_left _ h')
  have hxf : x ∉ f := fun h' => hx (Finset.mem_union_right _ h')
  rw [hN, Subgroup.mem_inf, Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at hmem
  obtain ⟨⟨hm1, hm2⟩, hm3⟩ := hmem
  have hph_eq : ph = h * (h⁻¹ * ph) := by group
  have hetph : et ph = 1 := by rw [hph_eq, map_mul, he, hm1, one_mul]
  have het0ph : et0 ph = 1 := by rw [hph_eq, map_mul, he0, hm2, one_mul]
  have hch : (ch (piE pi (Finsupp.single x 1)) : EllAdicAlgClosure l) = 1 := by
    rw [← hGal.2.2 x hxf ph hph, hetph]; rfl
  have hdiv : R ∣ x.deg := by
    rw [← hu]; apply orderOf_dvd_of_pow_eq_one
    rw [← hfr x ph hph, het0ph]
  have hclose : ‖j (HE.tau W ph) - j (HE.tau W h)‖ ≤ ε := by
    have := hFs hm3
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, mul_inv_cancel_left] at this
    exact this
  obtain ⟨w, hw, hfrob⟩ := hph
  have htau := bTau_holds l p hp hlp ka K hK E j W hW s hsc hs2 hs1 x w hw ph hfrob
  have hq := hS x hxS
  unfold twistedFrobeniusCharpolyEval at hq
  rw [hch] at hq
  obtain ⟨k, hk⟩ := hdiv
  have hβ : ‖b ^ x.deg - 1‖ ≤ δ := by
    rw [hk, pow_mul]
    refine (norm_pow_sub_one_le_norm_sub_one _ (by rw [norm_pow, hb, one_pow]) k).trans hbR
  have hsq := norm_sq_sub_four_le_of_root_near_one (b ^ x.deg) (y0 j W s (frX x)) δ hδ1 hβ (by linear_combination hq)
  rw [htau] at hsq
  have e : j (HE.tau W h) - 4 = -(j (HE.tau W ph) - j (HE.tau W h)) + (j (HE.tau W ph) - 4) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_neg]; exact hclose
  · exact hsq.trans (min_le_left _ _)

end FunctionFieldLFunctionRoots
end G
end PadicSections
