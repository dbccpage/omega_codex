import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part10

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X.D
open unitInterval
section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem clc_mem_P (γ : C(I, X)) {x y : X} (h0 : γ 0 = x) (h1 : γ 1 = y) : curveClass₂ γ ∈ P x y := by
  subst h0 h1; exact cls_mem _

theorem profinitePathMap_clc (f : C(X, Y)) (γ : C(I, X)) : profinitePathMap f (curveClass₂ γ) = curveClass₂ (f.comp γ) := by
  rw [curveClass₂, gmap_cls_eq_cls_map]; rfl

theorem curveClass_square (H : C(I × I, X)) (a b c d : C(I, X)) (ha : ∀ s, H (1, s) = a s) (hb : ∀ s, H (s, 0) = b s)
    (hc : ∀ s, H (s, 1) = c s) (hd : ∀ s, H (0, s) = d s) : curveClass₂ a * curveClass₂ b = curveClass₂ c * curveClass₂ d := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let p1 : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun s => (1, s), by fun_prop⟩, rfl, rfl⟩
  let p2 : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun s => (s, 0), by fun_prop⟩, rfl, rfl⟩
  let p3 : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun s => (s, 1), by fun_prop⟩, rfl, rfl⟩
  let p4 : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun s => (0, s), by fun_prop⟩, rfl, rfl⟩
  have := congrArg (profinitePathMap H) (cls_hom (SimplyConnectedSpace.paths_homotopic (p2.trans p1) (p4.trans p3)))
  rw [cls_trans, cls_trans, map_mul, map_mul, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map] at this
  rw [curveClass₂, curveClass₂, curveClass₂, curveClass₂, ← cls_congr (p1.map H.continuous) ⟨a, rfl, rfl⟩ ha, ← cls_congr (p2.map H.continuous) ⟨b, rfl, rfl⟩ hb,
    ← cls_congr (p3.map H.continuous) ⟨c, rfl, rfl⟩ hc, ← cls_congr (p4.map H.continuous) ⟨d, rfl, rfl⟩ hd, this]

theorem eq_profinitePathMap_clc_of_cv {J : Type} {h : ℝ → J → ℂ} {g : G (M J)} (r : Cv h g) {F : C(X, M J)} {f : X → J → ℂ} (hF : Rep F f)
    (γ : C(I, X)) (e : ∀ s, f (γ s) = h s) : g = profinitePathMap F (curveClass₂ γ) :=
  cv_unique₂ r ⟨F.comp γ, fun s => by obtain ⟨a, t, t'⟩ := hF (γ s); exact ⟨a, t.trans (e s), t'⟩, profinitePathMap_clc _ _⟩
end

theorem continuous_unitCirclePoint₂ : Continuous unitCirclePoint₂ := by unfold unitCirclePoint₂; fun_prop
theorem unitCirclePoint_zero₂ : unitCirclePoint₂ 0 = 1 := by simp [unitCirclePoint₂]
theorem circleLoop_one : unitCirclePoint₂ 1 = 1 := by simp [unitCirclePoint₂]
theorem norm_unitCirclePoint₂ (s : ℝ) : ‖unitCirclePoint₂ s‖ = 1 := by
  rw [unitCirclePoint₂, show (2 * Real.pi * Complex.I * s : ℂ) = (2 * Real.pi * s : ℝ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

abbrev AuxiliarySpace : Type := Metric.closedBall (0 : ℂ) 1
abbrev SecondAuxiliarySpace : Type := {z : AuxiliarySpace // z.1 ≠ 0}

theorem mul_unitCirclePoint_mem_closedBall (x : I × I) : ((x.1 : ℝ) : ℂ) * unitCirclePoint₂ x.2 ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_mul, norm_unitCirclePoint₂, mul_one, Complex.norm_real, Real.norm_of_nonneg x.1.2.1]
  exact x.1.2.2

def po : C(I × I, AuxiliarySpace) := ⟨fun x => ⟨_, mul_unitCirclePoint_mem_closedBall x⟩, Continuous.subtype_mk (by have := continuous_unitCirclePoint₂; fun_prop) _⟩

theorem norm_po_eq_fst (x : I × I) : ‖(po x).1‖ = x.1 := by
  change ‖((x.1 : ℝ) : ℂ) * unitCirclePoint₂ x.2‖ = _
  rw [norm_mul, norm_unitCirclePoint₂, mul_one, Complex.norm_real, Real.norm_of_nonneg x.1.2.1]

theorem po_ne_zero_of_fst_ne_zero {x : I × I} (h : x.1 ≠ 0) : (po x).1 ≠ 0 := fun e => h (Subtype.ext (by
  rw [← norm_po_eq_fst, e, norm_zero]; rfl))

theorem po_one_eq_po_zero (r : I) : po (r, 1) = po (r, 0) := Subtype.ext (by
  change _ * unitCirclePoint₂ 1 = _ * unitCirclePoint₂ 0; rw [circleLoop_one, unitCirclePoint_zero₂])

theorem po_zero_left_eq_zero (s : I) : (po (0, s)).1 = 0 := by rw [← norm_eq_zero, norm_po_eq_fst]; rfl

theorem tube {T : Type} [Finite T] {τ : ℂ → T → ℂ} (hτ : Continuous τ) {Q : ℂ × I → ℂ} (hQ : Continuous Q)
    (h : ∀ s, Q (0, s) ∉ Set.range (τ 0)) : ∃ ε : I, ε ≠ 0 ∧ ∀ z s, ‖z‖ ≤ ε → Q (z, s) ∉ Set.range (τ z) := by
  have op : IsOpen {x : ℂ × I | ∀ t, τ x.1 t ≠ Q x} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun t => isOpen_ne_fun (by fun_prop) hQ
  have ev : ∀ᶠ z in nhds (0 : ℂ), ∀ s ∈ (Set.univ : Set I), ∀ t, τ z t ≠ Q (z, s) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun s _ => op.mem_nhds fun t e => h s ⟨t, e⟩
  obtain ⟨δ, d0, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ev
  refine ⟨⟨min δ 1, by positivity, min_le_right _ _⟩, fun e => ?_, fun z s hz ⟨t, e⟩ => ?_⟩
  · exact (lt_min d0 one_pos).ne' (congrArg Subtype.val e)
  · exact hδ (mem_closedBall_zero_iff.2 (hz.trans (min_le_left _ _))) s trivial t e

end PadicSections.GrothendieckTeichmullerTheory.X.D
