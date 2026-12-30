import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.Z
open Polynomial Filter Topology PadicSections.GrothendieckTeichmullerTheory.X

section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ}
theorem mem_boxRegion_of_memBoxAtRoot {z ε δ} (g : IsGoodBox D ι z ε δ) {u : ℂ × ℂ} (h : MemBoxAtRoot d z ε δ u) (n : u.1 ≠ z ∨ fa d u ≠ 0) :
    u ∈ BoxRegion D ι := by
  obtain ⟨b1, b2, -, b4⟩ := g.bad _ h.1
  have pl : ∀ l : D.Pl, fv ι (zf D (some l)) u = 0 → (u.1 - ι l.1.1) * u.2 = l.1.2.eval₂ ι u.1 :=
    fun l h => sub_eq_zero.1 ((fv_g2_sub D ι l _).symm.trans h)
  have np : ∀ l : D.Pl, fa d u = 0 → fv ι (zf D (some l)) u ≠ 0 := fun l h h' => by
    have : u.2 = u.1 ^ d := sub_eq_zero.1 h
    exact n.elim (fun k => k (b2 (Or.inr ⟨l.1, l.2, this ▸ pl l h'⟩))) fun k => k h
  refine ⟨b1, fun k a b => h.2.trans (b4 k a b), ?_⟩
  rintro (_ | i) (_ | j) hij <;> rw [or_iff_not_imp_left, not_not]
  · exact (hij rfl).elim
  · exact fun k => np j ((fv_om_eq_sub_pow ι _).symm.trans k)
  · exact fun k k' => np i ((fv_om_eq_sub_pow ι _).symm.trans k') k
  · intro k k'
    have e := ((g.one u h).2 _ i.2 (pl i k)).trans ((g.one u h).2 _ j.2 (pl j k')).symm
    by_cases s : i.1.1 = j.1.1
    · rw [s] at e
      exact hij (congrArg some (Subtype.ext (Prod.ext s (sub_right_injective e))))
    · have e' := congrArg (eval₂ ι u.1) e
      simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, ← pl i k, ← pl j k'] at e'
      refine np i ((mul_eq_zero.1 (?_ : (ι i.1.1 - ι j.1.1) * fa d u = 0)).resolve_left
        (sub_ne_zero.2 fun x => s (ι.injective x))) k
      unfold fa; linear_combination e'

theorem hom_loop_eq_one_in_punctured_box (fh : FreelyHomotopicConjugate) {A : Type} [CommGroup A] {z : ℂ} {ε δ : ℝ} (hε : 0 < ε)
    (k : PathGroupoidUniversalGroup {u : ℂ × ℂ | MemBoxAtRoot d z ε δ u ∧ (u.1 ≠ z ∨ fa d u ≠ 0)} →* A) {x} (γ : Path x x)
    (h : ∀ s, (γ s).1.1 ≠ z) : k (discretePathClass γ) = 1 := by
  have ne : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have n0 : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  let F : C(unitInterval × unitInterval, {u : ℂ × ℂ | MemBoxAtRoot d z ε δ u ∧ (u.1 ≠ z ∨ fa d u ≠ 0)}) :=
    ⟨fun x => ⟨((γ x.2).1.1, (γ x.2).1.1 ^ d + ((1 - (x.1 : ℝ)) • ((γ x.2).1.2 - (γ x.2).1.1 ^ d) +
      (x.1 : ℝ) • ((ε / 2 : ℝ) : ℂ))), ⟨(γ x.2).2.1.1, by
        unfold fa; rw [add_sub_cancel_left]
        exact mem_ball_zero_iff.1 (convex_ball 0 _ (mem_ball_zero_iff.2 (γ x.2).2.1.2)
          (mem_ball_zero_iff.2 ne) (sub_nonneg.2 x.1.2.2) x.1.2.1 (sub_add_cancel _ _))⟩, Or.inl (h _)⟩,
      by fun_prop⟩
  have hb : ∀ s, (γ s).1.1 ∈ Metric.ball z δ := fun s => mem_ball_iff_norm.2 (γ s).2.1.1
  have := (convex_ball z δ).contractibleSpace ⟨_, hb 0⟩
  let e : C(Metric.ball z δ, {u : ℂ × ℂ | MemBoxAtRoot d z ε δ u ∧ (u.1 ≠ z ∨ fa d u ≠ 0)}) :=
    ⟨fun t => ⟨(t.1, t.1 ^ d + ((ε / 2 : ℝ) : ℂ)), ⟨mem_ball_iff_norm.1 t.2, by
      unfold fa; rwa [add_sub_cancel_left]⟩, Or.inr (by unfold fa; rwa [add_sub_cancel_left])⟩, by fun_prop⟩
  let η : Path (⟨_, hb 0⟩ : Metric.ball z δ) ⟨_, hb 0⟩ :=
    ⟨⟨fun s => ⟨_, hb s⟩, by fun_prop⟩, rfl, Subtype.ext (by simp)⟩
  rw [map_ucls_eq_of_free_homotopy fh k F γ (η.map e.continuous) (fun r => Subtype.ext (by simp [F])) fun s =>
    ⟨Subtype.ext (by simp [F]), Subtype.ext (by simp [F, e, η])⟩, ← discretePathMap_discretePathClass_eq_map, discretePathClass_loop_eq_one_of_simplyConnected, map_one, map_one]
end

theorem xiClauseNine_holds : xiClauseNine := by
  intro tl wr km fh kh wz l4 b0 b2 b4 K _ ι d f h1 h2 h3 h4 h5 D y a ty z ε δ θ n u v p q gb lu hu
    ⟨ϑ, w1, w2⟩ mc lv N χ ch
  obtain ⟨k, hk⟩ := kh K ι d f h1 h2 h3 h4 h5 D y a ty θ n N χ ch.1
  have zc := hom_vertical_circle_eq_one b0 b2 b4 K ι d f h1 h2 h3 h4 h5 D y a ty θ n N χ k ch hk
  obtain ⟨x, γ, hγ, π, hπ, rfl⟩ := exists_loop_of_Lo n lu
  obtain ⟨x', γ', hγ', π', hπ', rfl⟩ := exists_loop_of_Lo n lv
  rw [← hk x γ π hπ, ← hk x' γ' π' hπ']
  have fe : ∀ u, fv ι (zf D (some D.j0)) u = fb D ι u := fv_g2_sub D ι D.j0
  let φ : C(TubeAboutPowerCurve D ι, ℂ) := ⟨fun x => fv ι (zf D (some D.j0)) x.1.1, (continuous_fv₂ ι _).comp (by fun_prop)⟩
  obtain ⟨w, hw⟩ := wz _ φ fun x => x.1.2 _ (zf_mem_Fo D _)
  let k2 : PathGroupoidUniversalGroup (TubeAboutPowerCurve D ι) →* ProfiniteLoopLemmas.MultiplicativeZMod N := k * (zpowersHom _ (k (discretePathClass γ'))⁻¹).comp w
  have e2 : ∀ g m, w g = Multiplicative.ofAdd m → k2 g = k g * (k (discretePathClass γ'))⁻¹ ^ m := fun g m h => by
    simp [k2, h]
  have ca : Continuous (fa d) := by unfold fa; fun_prop
  obtain ⟨k', hk'⟩ := exists_hom_extending_on_loops D ι km k2 (U := {u : ℂ × ℂ | MemBoxAtRoot d z ε δ u ∧ (u.1 ≠ z ∨ fa d u ≠ 0)})
    (IsOpen.and (IsOpen.and (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt ca.norm continuous_const))
      ((isOpen_ne_fun continuous_fst continuous_const).union (isOpen_ne_fun ca continuous_const)))
    (fun u h => mem_boxRegion_of_memBoxAtRoot gb h.1 h.2) fun j t c r lo hU x η hη => by
      have hc := hU c (Metric.mem_closedBall_self lo.1.le)
      have sl : t - ι D.j0.1.1 ≠ 0 := sub_ne_zero.2 ((gb.bad t hc.1.1).1 _ (D.sl _ D.j0.2).1)
      have nr : ‖(r : ℂ)‖ = r := by simp [abs_of_pos lo.1]
      have r0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 lo.1.ne'
      have val : ∀ s, φ (η s) = fb D ι (t, c) + (t - ι D.j0.1.1) * r * unitCirclePoint₂ s := fun s => by
        change fv ι _ (η s).1.1 = _
        rw [fe, hη]; unfold fb; ring
      by_cases hj : zf D j = zf D (some D.j0)
      · rw [hj] at lo
        obtain ⟨ϑ, a1, a2⟩ := wr (φ.comp η.toContinuousMap) ((t - ι D.j0.1.1) * r) 1 (by simp) fun s => by
          change ‖φ (η s) - _‖ < _
          rw [val, ← fe, lo.2.1]; simpa using mul_pos (norm_pos_iff.2 sl) (abs_pos.2 lo.1.ne')
        rw [e2 _ 1 (hw _ η ϑ 1 a1 a2), zpow_one, mul_inv_eq_one]
        exact isConj_iff_eq.1 (k.map_isConj (l4 K ι d f h1 h2 h3 h4 h5 D z ε δ _ v _ _ η γ' gb
          ⟨t, c, r, r0, rfl, nr.symm ▸ lo, fun p hp => (hU p (nr ▸ hp)).1⟩ mc fun s => ⟨hη s, hγ' s⟩))
      · obtain ⟨ϑ, a1, a2⟩ := wr (φ.comp η.toContinuousMap) (fb D ι (t, c)) 0 (by simp) fun s => by
          change ‖φ (η s) - _‖ < _
          rw [val, zpow_zero, mul_one, add_sub_cancel_left, norm_mul, xa_norm, mul_one, norm_mul, nr]
          by_contra hh
          refine lo.2.2 _ (zf_mem_Fo D _) (Ne.symm hj) (c - fb D ι (t, c) / (t - ι D.j0.1.1)) ?_ ?_
          · rw [mem_closedBall_iff_norm, sub_sub_cancel_left, norm_neg, norm_div,
              div_le_iff₀' (norm_pos_iff.2 sl)]
            exact not_lt.1 hh
          · rw [fe]; unfold fb; field_simp; ring
        rw [e2 _ 0 (hw _ η ϑ 0 a1 a2), zpow_zero, mul_one]
        exact zc j t c r (fun h => hj (h ▸ rfl)) lo x η hη
  have hm : ∀ s, (γ s).1.1 ∈ {u : ℂ × ℂ | MemBoxAtRoot d z ε δ u ∧ (u.1 ≠ z ∨ fa d u ≠ 0)} := fun s => by
    rw [hγ]; exact ⟨(hu s).1, Or.inl (hu s).2⟩
  let η : Path (⟨_, hm 0⟩ : {u : ℂ × ℂ | MemBoxAtRoot d z ε δ u ∧ (u.1 ≠ z ∨ fa d u ≠ 0)}) ⟨_, hm 0⟩ :=
    ⟨⟨fun s => ⟨_, hm s⟩, by fun_prop⟩, rfl, Subtype.ext (by simp)⟩
  have := (hk' _ γ _ η fun _ => rfl).symm.trans (hom_loop_eq_one_in_punctured_box fh gb.pos.1 k' η fun s => by
    change (γ s).1.1.1 ≠ z
    rw [hγ]; exact (hu s).2)
  rwa [e2 _ 1 (hw _ γ ϑ 1 (fun s => by change fv ι _ (γ s).1.1 = _; rw [fe, hγ, w1]) w2), zpow_one,
    mul_inv_eq_one] at this

end PadicSections.GrothendieckTeichmullerTheory.Z
