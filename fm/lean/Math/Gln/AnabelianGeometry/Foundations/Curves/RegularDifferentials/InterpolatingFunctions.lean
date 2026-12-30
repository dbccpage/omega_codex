import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.RiemannRochEvaluation

noncomputable section

open Classical

namespace PadicSections.G.Mv.InterpolatingFunctionExistence

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance PadicSections.G.Mv.PointDivisorDegreeEll PadicSections.G.Mv.RationalPointChoice PadicSections.G.Mv.DifferentialKernelMembership
  PadicSections.G.Mv.DiagonalFunctionData PadicSections.G.Mv.RegularEvaluationKernel

theorem consW_of : ConsW := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJac C hC' hNH S hΔ hπ hOK hOn hFind n E v α hD
  obtain ⟨hE, hEp, hn, hℓ, hv, hvL, hvu, hα, hdu⟩ := hD
  subst hn
  have hC : C.IsCurveModel := hOK.1
  have hF : IsFunField Ω C.F := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  set L0 := k0 K k Ω with hL0
  obtain ⟨hRR, hdegK⟩ := PadicSections.G.Mv.riemannRoch_and_deg_canonical hU hC S.Δ₁
  set N : ℤ := 3 * (C.g : ℤ) with hN
  have hdE := deg_sum hU hC E
  have hℓM : C.ℓ (C.nInf N) = 2 * C.g + 1 := by
    have h := hRR (C.nInf N)
    rw [ell_zero_of_neg (D := S.Δ₁.K₀ - C.nInf N) hC (by rw [deg_sub, hdegK, deg_nInf hU hC]; omega),
      deg_nInf hU hC] at h
    omega
  have hℓD : C.ℓ (C.nInf N - ∑ i, C.pnt (E i)) = C.g + 1 := by
    have hd : HDiv.deg (C.nInf N - ∑ i, C.pnt (E i)) = 2 * C.g := by
      rw [deg_sub, deg_nInf hU hC, hdE]; ring
    have h := hRR (C.nInf N - ∑ i, C.pnt (E i))
    rw [ell_zero_of_neg (D := S.Δ₁.K₀ - (C.nInf N - ∑ i, C.pnt (E i))) hC
      (by rw [deg_sub, hdegK, hd]; omega), hd] at h
    omega
  have hFM : FiniteDimensional Ω (LSp (C.nInf N)) := (hC.2.1.1 (C.nInf N)).1
  have hFD : FiniteDimensional Ω (LSp (C.nInf N - ∑ i, C.pnt (E i))) :=
    (hC.2.1.1 (C.nInf N - ∑ i, C.pnt (E i))).1
  set ev := evM hF hΩ L0 E hEp N with hev
  have hsurj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h1 := LinearMap.finrank_range_add_finrank_ker ev
    have h2 : Module.finrank Ω (LinearMap.ker ev) ≤ C.g + 1 := by
      rw [← Submodule.finrank_map_subtype_eq, ← hℓD]
      apply Submodule.finrank_mono
      rintro y ⟨x, hx, rfl⟩
      apply mem_riemannRochSpace_sub_of_value_eq_zero hF hΩ hE hEp N x.2
      intro j
      have := congrFun (LinearMap.mem_ker.1 hx) j
      rwa [evalMap_apply_eq_value] at this
    have h3 := Submodule.finrank_le (LinearMap.range ev)
    rw [Module.finrank_fin_fun] at h3 ⊢
    have h4 : Module.finrank Ω (LSp (C.nInf N)) = 2 * C.g + 1 := hℓM
    omega
  have hsp : Submodule.span Ω {x : LSp (C.nInf N) | (x : C.F) ∈ C.FunctionSubfieldOver L0} = ⊤ := by
    apply Submodule.map_injective_of_injective (LSp (C.nInf N)).injective_subtype
    rw [Submodule.map_span, Submodule.map_subtype_top]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro y ⟨x, -, rfl⟩; exact x.2
    · have e : C.nInf N = C.nInf (((3 * C.g : ℕ) : ℤ)) := by rw [hN]; push_cast; rfl
      have hsp0 := hC.2.2.2.2.2.2.2.2.2.2 (3 * C.g)
      rw [← e] at hsp0
      refine le_trans (le_of_eq hsp0) ?_
      apply Submodule.span_mono
      rintro y ⟨hy1, hy2⟩
      exact ⟨⟨y, hy1⟩, Subfield.subset_closure (Or.inl hy2), rfl⟩
  obtain ⟨w', hwP, hwe⟩ := PadicSections.G.Mv.DualFamilyDescent.desc' L0.toSubfield
    {x : LSp (C.nInf N) | (x : C.F) ∈ C.FunctionSubfieldOver L0} (C.FunctionSubfieldOver L0).zero_mem
    (fun x hx y hy => (C.FunctionSubfieldOver L0).add_mem hx hy)
    (fun a ha x hx => by
      show ((a • x : LSp (C.nInf N)) : C.F) ∈ C.FunctionSubfieldOver L0
      rw [Submodule.coe_smul, Algebra.smul_def]
      exact (C.FunctionSubfieldOver L0).mul_mem (algebraMap_mem_functionsOver₂ L0 ha) hx)
    hsp ev hsurj
    (fun x hx j => by
      rw [hev, evalMap_apply_eq_value]
      exact PadicSections.G.Mv.PlaceValueBasics.vl_mem_of_pt_of_mem_FL (hEp j).1 hx (reg (hEp j).1 (hEp j).2 N x.2))
  refine ⟨fun j => (w' j : C.F), fun j => ⟨(w' j).2, hwP j, fun i => ?_⟩⟩
  have := hwe j i
  rw [hev, evalMap_apply_eq_value] at this
  rw [this]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, if_neg (Ne.symm hij)]

end PadicSections.G.Mv.InterpolatingFunctionExistence
