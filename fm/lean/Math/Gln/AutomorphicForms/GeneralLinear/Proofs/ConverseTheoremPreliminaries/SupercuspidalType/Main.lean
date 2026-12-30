import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SupercuspidalTypeExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m : ℕ} (v : Pl k) (δ ϖ : (v.adicCompletion k)ˣ)

def TypeSubgroup₂ (h1 : St_ty1) : Subgroup (GL (Fin m) (v.adicCompletion k)) where
  carrier := {x | ∃ u, InJ v δ u x}
  one_mem' := ⟨1, (h1 k m v δ).1⟩
  mul_mem' := by
    rintro x y ⟨u, hu⟩ ⟨u', hu'⟩
    exact ⟨u * u', ((h1 k m v δ).2.2 u x hu).2.2 u' y hu'⟩
  inv_mem' := by
    rintro x ⟨u, hu⟩
    exact ⟨u⁻¹, ((h1 k m v δ).2.2 u x hu).2.1⟩

def XX (x : GL (Fin m) (v.adicCompletion k)) : ℂ :=
  if h : ∃ u, InJ v δ u x then chi v δ ϖ h.choose x else 1

theorem XX_eq_chi_of_inJ (h2 : St_ty2) (hm : 2 ≤ m) (hv : HasAddCharConductorMaximalIdeal v δ) (hϖ : Unif v ϖ) {u : v.adicCompletion k}
    {x : GL (Fin m) (v.adicCompletion k)} (hx : InJ v δ u x) : XX v δ ϖ x = chi v δ ϖ u x := by
  have h : ∃ u, InJ v δ u x := ⟨u, hx⟩
  rw [XX, dif_pos h]
  exact (h2 k m v δ ϖ hm hv hϖ u x hx).1 _ h.choose_spec

theorem ev_zero : ev v (0 : v.adicCompletion k) = algebraMap k (Ad k) 0 := by
  rw [map_zero]; simp [ev]; rfl

theorem chi_diag (B : St_base) (hm : 2 ≤ m) (u : v.adicCompletion k) (x : GL (Fin m) (v.adicCompletion k))
    (h : ∀ a b : Fin m, a ≠ b → x.val a b = 0) : chi v δ ϖ u x = 1 := by
  have h1 : ∀ a b : Fin m, a.val + 1 = b.val → x.val a b = 0 := fun a b hab => h a b (fun e => by subst e; omega)
  have h2 : ∀ a b : Fin m, a.val + 1 = m → b.val = 0 → x.val a b = 0 := fun a b ha hb => h a b (fun e => by subst e; omega)
  unfold chi sup
  simp (config := {contextual := true}) [h1, h2]
  rw [ev_zero]
  exact (B.psi k).2.2.2.1 0

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.St_base → GeneralLinearForms.ConverseTheoremPreliminaries.St_ty1 → GeneralLinearForms.ConverseTheoremPreliminaries.St_ty2 → GeneralLinearForms.ConverseTheoremPreliminaries.SimpleTypeSubgroupCompact → GeneralLinearForms.ConverseTheoremPreliminaries.SimpleTypeNormalisingElement → GeneralLinearForms.ConverseTheoremPreliminaries.SimpleTypeUnipotentRadicalConj →
    GeneralLinearForms.ConverseTheoremPreliminaries.SimpleSupercuspidalTypeExists := by
  intro B h1 h2 h3 h4 h5 k _ _ m v δ ϖ hm hv hϖ
  obtain ⟨g, hg, hgm, hgd, hgn⟩ := h4 k m v δ ϖ hm hϖ
  have X : ∀ {u : v.adicCompletion k} {x : GL (Fin m) (v.adicCompletion k)}, InJ v δ u x →
      XX v δ ϖ x = chi v δ ϖ u x := fun hx => XX_eq_chi_of_inJ v δ ϖ h2 hm hv hϖ hx
  have Xn : ∀ x ∈ TypeSubgroup₂ (m := m) v δ h1, ‖XX v δ ϖ x‖ = 1 := by
    rintro x ⟨u, hu⟩
    rw [X hu]; exact (B.psi k).2.1 _
  have Xm : ∀ x ∈ TypeSubgroup₂ (m := m) v δ h1, ∀ y ∈ TypeSubgroup₂ (m := m) v δ h1, XX v δ ϖ (x * y) = XX v δ ϖ x * XX v δ ϖ y := by
    rintro x ⟨u, hu⟩ y ⟨u', hu'⟩
    rw [X (((h1 k m v δ).2.2 u x hu).2.2 u' y hu'), X hu, X hu']
    exact (h2 k m v δ ϖ hm hv hϖ u x hu).2 u' y hu'
  have X1 : XX v δ ϖ (1 : GL (Fin m) (v.adicCompletion k)) = 1 := by
    rw [X (h1 k m v δ).1]
    exact chi_diag v δ ϖ B hm _ _ (fun a b hab => by simp [Matrix.one_apply_ne hab])
  refine ⟨TypeSubgroup₂ (m := m) v δ h1, XX v δ ϖ, g, ⟨fun x => Iff.rfl, fun u x hx => X hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro x hx
    obtain ⟨u, hu⟩ := hx
    exact ⟨Xn x ⟨u, hu⟩, ((h1 k m v δ).2.2 u x hu).1, Xm x ⟨u, hu⟩⟩
  · refine ⟨(h3 k m v δ ϖ hm hv hϖ).1, ?_⟩
    let H : Subgroup (GL (Fin m) (v.adicCompletion k)) :=
      { carrier := {x | x ∈ TypeSubgroup₂ (m := m) v δ h1 ∧ XX v δ ϖ x = 1}
        one_mem' := ⟨(TypeSubgroup₂ (m := m) v δ h1).one_mem, X1⟩
        mul_mem' := by
          rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
          exact ⟨(TypeSubgroup₂ (m := m) v δ h1).mul_mem hx hy, by rw [Xm x hx y hy, hx', hy', one_mul]⟩
        inv_mem' := by
          rintro x ⟨hx, hx'⟩
          refine ⟨(TypeSubgroup₂ (m := m) v δ h1).inv_mem hx, ?_⟩
          have := Xm x hx _ ((TypeSubgroup₂ (m := m) v δ h1).inv_mem hx)
          rw [mul_inv_cancel, X1, hx', one_mul] at this
          exact this.symm }
    have hH : (H : Set (GL (Fin m) (v.adicCompletion k))) ∈ 𝓝 1 := by
      refine Filter.mem_of_superset (h3 k m v δ ϖ hm hv hϖ).2 ?_
      rintro x ⟨hx1, hx2⟩
      exact ⟨⟨1, hx1⟩, by rw [X hx1]; exact hx2⟩
    exact Subgroup.isOpen_of_mem_nhds H hH
  · refine ⟨⟨-1, (h1 k m v δ).2.1⟩, ?_⟩
    rw [X (h1 k m v δ).2.1]
    exact chi_diag v δ ϖ B hm _ _ (fun a b hab => by simp [Matrix.one_apply_ne hab])
  · rintro y ⟨u, hu⟩ hy
    have hy1 : InJ v δ 1 y := by
      refine ⟨norm_one, fun a b => ?_⟩
      split_ifs with hab hab'
      · have := hu.2 a b; rw [if_pos hab] at this; exact this
      · subst hab'; rw [hy a a le_rfl, if_pos rfl, sub_self, norm_zero]; exact one_pos
      · rw [hy a b (not_lt.mp hab), if_neg hab', norm_zero]
        exact zpow_pos (norm_pos_iff.mpr (Units.ne_zero δ)) _
    rw [X hy1]
    have hc : ∀ a b : Fin m, a.val + 1 = m → b.val = 0 → y.val a b = 0 := fun a b ha hb => by
      rw [hy a b (by rw [Fin.le_def]; omega), if_neg (fun e => by subst e; omega)]
    unfold chi
    simp (config := {contextual := true}) [hc]
  · exact ⟨fun x => ⟨fun hx => Units.ext (Matrix.ext fun a b => (hx a b).trans (hg a b).symm), fun e => e ▸ hg⟩, hgm, hgd⟩
  · rintro x ⟨u, hu⟩
    have := hgn u x hu
    exact ⟨⟨u, this.1⟩, by rw [X this.1, X hu, this.2]⟩
  · intro h i hi him
    obtain ⟨x, hx1, hx2⟩ := h5 k m v δ ϖ hv hϖ h i hi him
    exact ⟨x, ⟨1, hx1⟩, by rw [X hx1]; exact hx2⟩

end GeneralLinearForms.Proofs₂.SupercuspidalTypeExistence
