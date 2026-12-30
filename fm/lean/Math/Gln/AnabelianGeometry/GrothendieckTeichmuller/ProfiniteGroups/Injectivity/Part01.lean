import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace LoopPolarLift

theorem cir_add_int (n : ℤ) (s : ℝ) : unitCirclePoint₂ (s + n) = unitCirclePoint₂ s := by
  unfold unitCirclePoint₂
  push_cast
  rw [mul_add, Complex.exp_add, mul_comm _ (n : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem profinitePathMap_line_mem_zpowers {X : Type} [TopologicalSpace X] (E : C(ℝ, X)) (g : G X)
    (h : ∀ n : ℤ, profinitePathMap E (cls (Path.segment (n : ℝ) ((n + 1 : ℤ) : ℝ))) = g) (n : ℤ) :
    ∀ q : Path (0 : ℝ) (n : ℝ), profinitePathMap E (cls q) ∈ Subgroup.zpowers g := by
  induction n using Int.induction_on with
  | zero =>
    intro q
    rw [cls_hom (SimplyConnectedSpace.paths_homotopic q ((Path.refl (0 : ℝ)).cast rfl (by simp))),
      cls_cast, cls_refl, map_one]
    exact one_mem _
  | succ k ih =>
    intro q
    rw [cls_hom (SimplyConnectedSpace.paths_homotopic q
      ((Path.segment 0 (((k : ℤ) : ℝ))).trans (Path.segment _ _))), cls_trans, map_mul, h]
    exact mul_mem (Subgroup.mem_zpowers g) (ih _)
  | pred k ih =>
    intro q
    have e : (((-(k : ℤ) : ℤ)) : ℝ) = ((-(k : ℤ) - 1 + 1 : ℤ) : ℝ) := by push_cast; ring
    have := ih ((q.trans (Path.segment _ ((-(k : ℤ) - 1 + 1 : ℤ) : ℝ))).cast rfl e)
    rw [cls_cast, cls_trans, map_mul, h] at this
    exact (Subgroup.mul_mem_cancel_left _ (Subgroup.mem_zpowers g)).1 this

theorem exists_polar_angle_path (f : C(unitInterval, ℂ)) (hf : ∀ s, f s ≠ 0) (h0 : f 0 = 1) (h1 : f 1 = 1) :
    ∃ (n : ℤ) (q : Path (0 : ℝ) (n : ℝ)), ∀ s, ∃ r : ℝ, 0 < r ∧ f s = r * unitCirclePoint₂ (q s) := by
  obtain ⟨L, hL, hL0⟩ := Complex.isCoveringMap_exp.exists_path_lifts
    ⟨fun s => ⟨f s, hf s⟩, f.continuous.subtype_mk _⟩ 0 (Subtype.ext (by simpa using h0))
  have hL' : ∀ s, Complex.exp (L s) = f s := fun s => congrArg Subtype.val (congrFun hL s)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 ((hL' 1).trans h1)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨n, ⟨⟨fun s => (L s).im / (2 * Real.pi), by fun_prop⟩, ?_, ?_⟩, fun s =>
    ⟨Real.exp (L s).re, Real.exp_pos _, ?_⟩⟩
  · simp [hL0]
  · simp [hn]
  · change _ = _ * unitCirclePoint₂ ((L s).im / (2 * Real.pi))
    rw [← hL', unitCirclePoint₂, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
    push_cast
    field_simp
    rw [mul_comm]
    exact (Complex.re_add_im _).symm

end LoopPolarLift
open LoopPolarLift

theorem TowerInjectivity.cyclic_auxiliary_statement_holds : TowerInjectivity.PuncturedConvexSetLoops := by
  intro U z b γ hU hγ p
  have hb : b.1 - z ≠ 0 := sub_ne_zero.2 b.2.2
  have hE : ∀ θ : ℝ, z + unitCirclePoint₂ θ * (b.1 - z) ∈ U \ {z} := fun θ => by
    have := (γ ⟨Int.fract θ, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).2
    rw [hγ, ← cir_add_int ⌊θ⌋] at this
    simpa using this
  let E : C(ℝ, ↥(U \ {z})) := ⟨fun θ => ⟨_, hE θ⟩, Continuous.subtype_mk (by unfold unitCirclePoint₂; fun_prop) _⟩
  have hEv : ∀ θ, (E θ).1 = z + unitCirclePoint₂ θ * (b.1 - z) := fun _ => rfl
  have hc0 : unitCirclePoint₂ 0 = 1 := by simp [unitCirclePoint₂]
  obtain ⟨n, q, hq⟩ := exists_polar_angle_path ⟨fun s => ((p s).1 - z) / (b.1 - z), by fun_prop⟩
    (fun s => div_ne_zero (sub_ne_zero.2 (p s).2.2) hb) (by simp [hb]) (by simp [hb])
  have e0 : b = E 0 := Subtype.ext (by rw [hEv, hc0]; ring)
  have e1 : b = E n := Subtype.ext (by
    rw [hEv, ← zero_add (n : ℝ), cir_add_int, hc0]; ring)
  have key := profinitePathMap_line_mem_zpowers E (cls γ) (fun m => by
    rw [gmap_cls_eq_cls_map]
    refine cls_congr _ _ fun s => Subtype.ext ?_
    rw [hγ, ← cir_add_int m]
    change z + unitCirclePoint₂ (AffineMap.lineMap _ _ (s : ℝ)) * _ = _
    simp [AffineMap.lineMap_apply]) n q
  rw [gmap_cls_eq_cls_map, ← cls_cast _ e0 e1] at key
  set p' : Path b b := (q.map E.continuous).cast e0 e1 with hp'
  have hv : ∀ s, (p' s).1 = z + unitCirclePoint₂ (q s) * (b.1 - z) := fun _ => rfl
  have hm : ∀ x : unitInterval × unitInterval,
      (1 - (x.1 : ℝ)) • (p x.2).1 + (x.1 : ℝ) • (p' x.2).1 ∈ U \ {z} := by
    rintro ⟨t, s⟩
    refine ⟨hU (p s).2.1 (p' s).2.1 (sub_nonneg.2 t.2.2) t.2.1 (by ring), ?_⟩
    obtain ⟨r, hr, e⟩ := hq s
    have e' : (p s).1 - z = r * unitCirclePoint₂ (q s) * (b.1 - z) := (div_eq_iff hb).1 e
    have hpos : (0 : ℝ) < (1 - t) * r + t := by
      rcases t.2.1.eq_or_lt with h | h
      · rw [← h]; simpa using hr
      · have := mul_nonneg (sub_nonneg.2 t.2.2) hr.le
        linarith
    have hne : (((1 - t) * r + t : ℝ) : ℂ) * unitCirclePoint₂ (q s) * (b.1 - z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by exact_mod_cast hpos.ne') (Complex.exp_ne_zero _)) hb
    intro h
    apply hne
    rw [Set.mem_singleton_iff, hv, Complex.real_smul, Complex.real_smul] at h
    push_cast at h ⊢
    linear_combination h - (1 - ((t : ℝ) : ℂ)) * e'
  have H : p.Homotopic p' := ⟨{
    toFun := fun x => ⟨_, hm x⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun s => Subtype.ext (by simp)
    map_one_left := fun s => Subtype.ext (by simp)
    prop' := fun t s hs => Subtype.ext (by
      rcases hs with rfl | rfl
      · simp; ring
      · simp; ring) }⟩
  rw [cls_hom H]
  exact key

end PadicSections.GrothendieckTeichmullerTheory
