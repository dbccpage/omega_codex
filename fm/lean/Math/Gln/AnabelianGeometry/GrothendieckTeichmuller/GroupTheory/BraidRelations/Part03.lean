import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P]

def profiniteCharacterDiv (u v : P →ₜ* ProfiniteInt₃) : P →ₜ* ProfiniteInt₃ where
  toFun g := u g * (v g)⁻¹
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, map_mul, mul_inv_rev, ← mul_assoc, mul_assoc (u g) (u h),
      mul_assoc (u g), (profiniteInt_commute (u h * (v h)⁻¹) (v g)⁻¹).eq, ← mul_assoc]
  continuous_toFun := u.continuous.mul v.continuous.inv

omit [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] in
theorem profiniteCharacterDiv_apply (u v : P →ₜ* ProfiniteInt₃) (g : P) : profiniteCharacterDiv u v g = u g * (v g)⁻¹ := rfl

def BraidEndomorphismRelation (m : ProfiniteInt₃) (f : F2) (β : P →ₜ* P) (D : P →ₜ* F2) : Prop :=
  ∃ u, ∀ g, D (β g) = u * act m f (D g) * u⁻¹

def A4Ker (D : P →ₜ* F2) (r : P) : Prop :=
  ∀ g, D g = 1 → Commute g r → g ∈ Set.range (zp r)

theorem a4_th_act {m : ProfiniteInt₃} {f : F2} (h : HexagonConditions m f) (w : F2) :
    ev fy fx (act m f w) = f * act m f (ev fy fx w) * f⁻¹ := by
  have h2 : ev fy fx f = f⁻¹ := (eq_inv_of_mul_eq_one_right h.two)
  refine f2_ext ((ev fy fx).comp (act m f)) ((cj f).comp ((act m f).comp (ev fy fx))) ?_ ?_ w
  · simp [act, lp_map, mul_assoc]
  · simp [act, lp_map, h2, lp_conj]

omit [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] in
theorem BraidEndomorphismRelation.th {m : ProfiniteInt₃} {f : F2} (h : HexagonConditions m f) {β : P →ₜ* P} {D : P →ₜ* F2}
    (e : BraidEndomorphismRelation m f β D) : BraidEndomorphismRelation m f β ((ev fy fx).comp D) := by
  obtain ⟨u, hu⟩ := e
  refine ⟨ev fy fx u * f, fun g => ?_⟩
  simp [hu, a4_th_act h, mul_assoc]

theorem A4Ker.th {D : P →ₜ* F2} {r : P} (e : A4Ker D r) : A4Ker ((ev fy fx).comp D) r := by
  intro g hg
  refine e g ?_
  have h1 : ev fy fx (D g) = 1 := hg
  have := congrArg (ev fy fx) h1
  rw [ev_map, map_one] at this
  simpa [ev_id] using this

theorem a4_asm (hC : Cyc) {m : ProfiniteInt₃} {f : F2} (h : HexagonConditions m f) (β : P →ₜ* P) (r0 r1 r2 r3 r4 : P)
    (D E F : P →ₜ* F2)
    (c0 : Commute r0 r1) (c1 : Commute r1 r2) (c2 : Commute r2 r3) (c3 : Commute r3 r4)
    (c4 : Commute r4 r0)
    (j0 : IsConj (lp r0 m) (β r0)) (j1 : IsConj (lp r1 m) (β r1)) (j2 : IsConj (lp r2 m) (β r2))
    (j3 : IsConj (lp r3 m) (β r3)) (j4 : IsConj (lp r4 m) (β r4))
    (hD : D r0 = fx ∧ D r1 = 1 ∧ D r2 = fy ∧ D r3 = fy ∧ D r4 = 1)
    (hE : E r0 = 1 ∧ E r1 = fy ∧ E r2 = fy ∧ E r3 = 1 ∧ E r4 = fx)
    (hF : F r0 = fx ∧ F r1 = fx ∧ F r2 = 1 ∧ F r3 = fy ∧ F r4 = 1)
    (eD : BraidEndomorphismRelation m f β D) (eE : BraidEndomorphismRelation m f β E) (eF : BraidEndomorphismRelation m f β F)
    (k0 : A4Ker E r0) (k1 : A4Ker D r1) (k2 : A4Ker F r2) (k3 : A4Ker E r3) (k4 : A4Ker D r4) :
    ev r4 r1 f * ev r3 r0 f * ev r2 r4 f * ev r1 r3 f * ev r0 r2 f = 1 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := hD
  obtain ⟨e0, e1, e2, e3, e4⟩ := hE
  obtain ⟨f0, f1, f2, f3, f4⟩ := hF
  have key := hC m f h P β (![r0, r1, r2, r3, r4] : Fin 5 → P)
    (![E, D, F, (ev fy fx).comp E, (ev fy fx).comp D] : Fin 5 → P →ₜ* F2)
    (![(ev o 1).comp D, profiniteCharacterDiv ((ev o 1).comp F) ((ev o 1).comp D),
      profiniteCharacterDiv ((ev 1 o).comp D) ((ev 1 o).comp F), (ev 1 o).comp F, (ev o 1).comp E] :
        Fin 5 → P →ₜ* ProfiniteInt₃) ?_ ?_ ?_ ?_ ?_ ?_
  · exact key
  · intro k; fin_cases k
    exacts [c0, c1, c2, c3, c4]
  · intro k; fin_cases k
    exacts [j0, j1, j2, j3, j4]
  · intro k; fin_cases k
    · exact ⟨e4, e1⟩
    · exact ⟨d0, d2⟩
    · exact ⟨f1, f3⟩
    · exact ⟨(congrArg (ev fy fx) e2).trans (ev_y _ _), (congrArg (ev fy fx) e4).trans (ev_x _ _)⟩
    · exact ⟨(congrArg (ev fy fx) d3).trans (ev_y _ _), (congrArg (ev fy fx) d0).trans (ev_x _ _)⟩
  · intro k; fin_cases k
    exacts [eE, eD, eF, eE.th h, eD.th h]
  · intro k; fin_cases k
    exacts [k0, k1, k2, k3.th, k4.th]
  · show ∀ k l : Fin 5, _ = if k = l then o else 1
    intro k l
    fin_cases k <;> fin_cases l <;> simp [profiniteCharacterDiv_apply, *]

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
