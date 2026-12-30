import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.RegularAwayFromPoint

noncomputable section

open Classical

namespace PadicSections.G.EvaluationBasis

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.RegularFunctionValues

theorem gb : PadicSections.G.GeneratorsFromValues.OnePointPoleStatement := by
  intro p k Ω _ _ _ hp hU C hC V₀ N S hS
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  set S' := S \ {V₀} with hS'
  have hS'inf : S'.Infinite := hS.sdiff (Set.finite_singleton V₀)
  set U := B.LSp ((N : ℤ) • C.pnt V₀) with hUdef
  haveI : FiniteDimensional Ω U := (hC.2.1.1 _).1
  have hreg : ∀ V ∈ S', ∀ u ∈ U, u ∈ V.1 := fun V hV => regular_of_mem_riemannRochSpace_nsmul_point C hF V₀ V hV.2 N
  let ev : S' → Module.Dual Ω U := fun V =>
    { toFun := fun u => C.vl V.1 (u : C.F)
      map_add' := fun u w => by
        simp only [Submodule.coe_add]
        exact curveValue_add C hF V.1 _ _ (hreg _ V.2 _ u.2) (hreg _ V.2 _ w.2)
      map_smul' := fun c u => by
        simp only [Submodule.coe_smul, RingHom.id_apply, smul_eq_mul]
        exact curveValue_smul C hF V.1 c _ (hreg _ V.2 _ u.2) }
  set t := Set.range ev
  have htop : Submodule.span Ω t = ⊤ := by
    set W := Submodule.span Ω t
    have hco : W.dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      rw [Submodule.mem_dualCoannihilator] at hu
      rw [Submodule.mem_bot]
      by_contra hu0
      have hu0' : (u : C.F) ≠ 0 := fun h => hu0 (Subtype.ext h)
      have hfin := PadicSections.G.PlaceZerosFinite.zeros_finite hF hu0'
      apply hS'inf
      refine hfin.subset fun V hV => ?_
      have h1 := hu (ev ⟨V, hV⟩) (Submodule.subset_span ⟨⟨V, hV⟩, rfl⟩)
      have h2 := valuation_sub_curveValue_lt_one C hF V u (hreg V hV u u.2)
      have h3 : C.vl V u = 0 := h1
      rw [h3, map_zero, sub_zero] at h2
      exact h2
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hco,
      Submodule.dualAnnihilator_bot]
  obtain ⟨b, hbt, hbspan, hbli⟩ := exists_linearIndependent Ω t
  have hbfin : Finite b := hbli.finite
  haveI : Fintype b := Fintype.ofFinite b
  have hbtop : ⊤ ≤ Submodule.span Ω (Set.range ((↑) : b → Module.Dual Ω U)) := by
    rw [Subtype.range_coe, hbspan, htop]
  let bB := Module.Basis.mk hbli hbtop
  set r := Fintype.card b
  let e : Fin r ≃ b := (Fintype.equivFin b).symm
  have hch : ∀ φ : b, ∃ V : S', ev V = φ := fun φ => hbt φ.2
  choose Vof hVof using hch
  let P : Fin r → C.CurvePlace₂ := fun a => (Vof (e a)).1
  let fU : Fin r → U := fun c => (Module.evalEquiv Ω U).symm (bB.dualBasis (e c))
  have hfU : ∀ (φ : Module.Dual Ω U) c, φ (fU c) = bB.dualBasis (e c) φ := by
    intro φ c
    have : Module.evalEquiv Ω U (fU c) = bB.dualBasis (e c) := by simp [fU]
    rw [← this]
    rfl
  have hdual : ∀ a c, ((e a : b) : Module.Dual Ω U) (fU c) = if a = c then 1 else 0 := by
    intro a c
    rw [hfU]
    have : ((e a : b) : Module.Dual Ω U) = bB (e a) := by simp [bB]
    rw [this, Module.Basis.dualBasis_apply_self]
    by_cases h : a = c
    · subst h
      simp
    · rw [if_neg (fun h' => h (e.injective h')), if_neg h]
  have hev : ∀ a (u : U), C.vl (P a) (u : C.F) = ((e a : b) : Module.Dual Ω U) u := by
    intro a u
    rw [← hVof (e a)]
    rfl
  refine ⟨r, P, fun c => (fU c : C.F), fun a => ⟨(Vof (e a)).2.1, (Vof (e a)).2.2⟩,
    fun c => (fU c).2, ?_, fun a u hu => hreg _ (Vof (e a)).2 u hu, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg a
    have hg' : ∑ c, g c • fU c = 0 := Subtype.ext (by simpa using hg)
    have := congrArg ((e a : b) : Module.Dual Ω U) hg'
    simp only [map_sum, map_smul, hdual, smul_eq_mul, mul_ite, mul_one, mul_zero, map_zero] at this
    rw [Finset.sum_ite_eq] at this
    simpa using this
  · intro u hu
    set w : U := ⟨u, hu⟩ - ∑ c, C.vl (P c) u • fU c
    have hw : ∀ φ : Module.Dual Ω U, φ w = 0 := by
      intro φ
      have hrep := bB.sum_repr φ
      rw [← hrep, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [LinearMap.smul_apply]
      have hbi : bB i = (i : Module.Dual Ω U) := by simp [bB]
      rw [hbi]
      obtain ⟨a, rfl⟩ := e.surjective i
      have : ((e a : b) : Module.Dual Ω U) w = 0 := by
        simp only [w, map_sub, map_sum, map_smul, hdual, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, if_true]
        rw [← hev a ⟨u, hu⟩]
        simp
      rw [this, smul_zero]
    have hw0 : w = 0 := (Module.forall_dual_apply_eq_zero_iff Ω w).1 hw
    have := congrArg Subtype.val hw0
    simp only [w, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at this
    exact sub_eq_zero.1 this

end PadicSections.G.EvaluationBasis
