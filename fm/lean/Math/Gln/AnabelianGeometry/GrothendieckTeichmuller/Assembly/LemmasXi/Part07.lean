import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part04

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.Z
open Polynomial Filter Topology PadicSections.GrothendieckTeichmullerTheory.X

theorem assemblyTenthImplication_holds : assemblyTenthImplication := by
  intro gb l1 l2 l3 l5 b0 b2 K _ ι d f h1 h2 h3 h4 h5 D y a ty z hz
  obtain ⟨⟨ε, δ, g⟩, G⟩ := gb K ι d f h1 h2 h3 h4 h5 D z hz
  obtain ⟨-, -, B⟩ := b0 K ι d f h1 h2 h3 h4 h5 D y a ty
  filter_upwards [G ε δ g, l3 K ι d f h1 h2 h3 h4 h5 D y a ty z ε δ g, self_mem_nhdsWithin]
    with ρ ⟨bx, wa, wb, η, hη, wc⟩ L hρ θ n
  obtain ⟨v, v', p, q, lo, cm, bv, wv, mc, lq⟩ := L θ n
  have lp : n.Lo (fun s => arc z ρ d (unitCirclePoint₂ s)) (fun s => arc z ρ d (unitCirclePoint₂ s)) p p := by
    obtain ⟨a1, -, -, γ, _, a2, π, a3, a4, -⟩ := lo
    exact ⟨a1, a1, rfl, γ, γ, fun s => ⟨(a2 s).1, (a2 s).1⟩, π, a3, a4, a4⟩
  have nz : ∀ s : ℝ, z + ρ * unitCirclePoint₂ s ≠ z := fun s h =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt hρ)) (Complex.exp_ne_zero _) (add_eq_left.1 h)
  have L5 := l5 K ι d f h1 h2 h3 h4 h5 D y a ty z ε δ θ n
  have L1 := l1 K ι d f h1 h2 h3 h4 h5 D y a ty z ε δ θ n _ p g lp (fun s => bx s) wa
  refine ⟨a.Φ q, p, ?_, lp, cm.map a.Φ, L1.1, L1.2, l2 K ι d f h1 h2 h3 h4 h5 D y a ty z ε δ θ n _ v p q g lo
    (fun s => ⟨bx s, bv s⟩) wb wv, fun N χ ch => ?_⟩
  · obtain ⟨t, c, e, -, rfl, ln, -⟩ := mc
    exact b2 K ι d f h1 h2 h3 h4 h5 D y a ty _ t c e q ln ((B θ n).2.2.2.1 _ _ _ _ lq).1
  have e1 := L5 _ v' p q g lp (fun s => ⟨bx s, nz s⟩) wb mc lq N χ ch
  refine ⟨e1, fun r hr => ?_⟩
  obtain ⟨w, ⟨p', lw, rfl⟩, hw⟩ := (B θ n).2.2.2.2.1 _ r hr (min ε η) (lt_min g.pos.1 hη)
  obtain ⟨x, γ, hγ, -⟩ := exists_loop_of_Lo n lw
  obtain ⟨ϑ, t1, t2⟩ := wc ⟨fun s => (γ s).1.1, by fun_prop⟩ (by simp) fun s => by
    simp only [ContinuousMap.coe_mk, hγ, fa, add_sub_cancel_left, true_and]
    exact (hw s).1.trans_le (min_le_right _ _)
  refine (L5 _ v' p' q g lw (fun s => ⟨⟨(bx s).1, ?_⟩, nz s⟩) ⟨ϑ, fun s => ?_, t2⟩ mc lq N χ ch).trans e1.symm
  · simp only [fa, add_sub_cancel_left]
    exact (hw s).1.trans_le (min_le_left _ _)
  · rw [← t1, Set.IccExtend_val, ContinuousMap.coe_mk, hγ]

theorem exists_curve_in_Nb_of_Ann {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {R : ℝ} (hR : 0 < R)
    (u : C(unitInterval, ℂ × ℂ)) (h : ∀ s, Ann D ι (u s).1 R ∧ ‖(u s).2 - (u s).1 ^ d‖ = R) :
    ∃ γ : C(unitInterval, TubeAboutPowerCurve D ι), ∀ s, (γ s).1.1 = u s := by
  suffices H : ∀ s, ∀ g ∈ D.SurfaceFormSet, fv ι g (u s) ≠ 0 from
    ⟨⟨fun s => ⟨⟨u s, H s⟩, fun g a b => (h s).2.trans_lt ((h s).1.2.1 g a b)⟩, by fun_prop⟩, fun _ => rfl⟩
  intro s
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := h s
  rintro _ ((⟨x, rfl⟩ | ⟨g, rfl⟩) | ⟨l, rfl⟩) e
  · exact a1 (Or.inl ⟨x, x.2, sub_eq_zero.1 ((fv_g0_sub D ι x _).symm.trans e)⟩)
  · have e' := sub_eq_zero.1 ((fv_g1_sub D ι g _).symm.trans e)
    by_cases hg : g.1 = X ^ d
    · rw [e', hg] at a4; simp at a4; exact hR.ne a4
    · exact (a2 _ g.2 hg).ne (e' ▸ a4.symm)
  · exact (a3 _ l.2 _ (sub_eq_zero.1 ((fv_g2_sub D ι l _).symm.trans e)) a4.le).1.ne a4

theorem xiClauseFive_holds : xiClauseFive := by
  intro e7 b0 fb K _ ι d f h1 h2 h3 h4 h5 D y a ty
  obtain ⟨pc, -, B⟩ := b0 K ι d f h1 h2 h3 h4 h5 D y a ty
  filter_upwards [eventually_all.2 fun x : Option D.S => e7 K ι d f h1 h2 h3 h4 h5 D (x.map Subtype.val),
    self_mem_nhdsWithin] with θ hθ θ0
  filter_upwards [eventually_all.2 hθ, self_mem_nhdsWithin] with ρ hρ ρ0 n x
  replace hρ := hρ x
  generalize x.map Subtype.val = x at hρ ⊢
  replace θ0 : 0 < θ := θ0
  replace ρ0 : 0 < ρ := ρ0
  have R0 : 0 < θ * x.elim 1 fun _ => ρ ^ d := by cases x <;> simp <;> positivity
  have nv : ∀ w η : ℂ, ‖w‖ = 1 → ‖η‖ = 1 → ‖(X.tor d θ ρ (x.map ι) w η).2 - (X.tor d θ ρ (x.map ι) w η).1 ^ d‖ =
      θ * x.elim 1 fun _ => ρ ^ d := fun w η a b => by
    cases x <;> simp [X.tor, a, b, abs_of_pos θ0, abs_of_pos ρ0]
  have cc : Continuous fun s : unitInterval => unitCirclePoint₂ s := by unfold unitCirclePoint₂; fun_prop
  have ci : Continuous fun s : unitInterval => ((ρ : ℂ) * unitCirclePoint₂ s)⁻¹ := (continuous_const.mul cc).inv₀ fun s =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 ρ0.ne') (Complex.exp_ne_zero _)
  constructor
  · obtain ⟨γ, hγ⟩ := exists_curve_in_Nb_of_Ann (D := D) (ι := ι) R0 ⟨fun s => X.tor d θ ρ (x.map ι) (unitCirclePoint₂ s) 1, by
      cases x
      · exact ci.prodMk ((ci.pow d).add continuous_const)
      · simp only [X.tor, Option.map]; fun_prop⟩ fun s => ⟨(hρ _ (xa_norm s)).1, nv _ _ (xa_norm s) norm_one⟩
    obtain ⟨δ, hδ⟩ := exists_curve_in_Nb_of_Ann (D := D) (ι := ι) R0 ⟨fun s => X.tor d θ ρ (x.map ι) 1 (unitCirclePoint₂ s), by
      cases x <;> simp only [X.tor, Option.map] <;> fun_prop⟩ fun s =>
        ⟨by have := (hρ 1 norm_one).1; cases x <;> exact this, nv _ _ norm_one (xa_norm s)⟩
    obtain ⟨π, hπ⟩ := xa_ne n.b (γ 0)
    exact ⟨_, _, by simp [unitCirclePoint_apply_zero, unitCirclePoint_apply_one], by simp [unitCirclePoint_apply_zero, unitCirclePoint_apply_one], by simp [unitCirclePoint_apply_zero], γ, δ,
      fun s => ⟨hγ s, hδ s⟩, π, hπ, rfl, rfl⟩
  · rintro p q g ⟨a1, -, -, γ, _, a2, π, a3, a4, -⟩ hg N χ ch
    obtain ⟨w, uw, hw⟩ := (B θ n).2.2.2.2.1 _ g hg _ R0
    refine fb K ι d f h1 h2 h3 h4 h5 D y a ty θ n _ w (fun s => (X.tor d θ ρ (x.map ι) (unitCirclePoint₂ s) 1).2 -
      (X.tor d θ ρ (x.map ι) (unitCirclePoint₂ s) 1).1 ^ d) (fun _ => 2 * θ * x.elim 1 fun _ => ρ ^ d) g _
      continuous_const rfl uw ⟨p, ?_, rfl⟩ (fun s => ⟨by linarith [(hw s).1], ?_, (hρ _ (xa_norm s)).2⟩) N χ ch
    · simp only [add_sub_cancel, Prod.mk.eta]
      exact ⟨a1, a1, rfl, γ, γ, fun s => ⟨(a2 s).1, (a2 s).1⟩, π, a3, a4, a4⟩
    · rw [nv _ _ (xa_norm s) norm_one]; linarith

end PadicSections.GrothendieckTeichmullerTheory.Z
