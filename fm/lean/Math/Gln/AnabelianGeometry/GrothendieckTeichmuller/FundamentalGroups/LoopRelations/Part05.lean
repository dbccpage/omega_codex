import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part04
noncomputable section
open Polynomial Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.X

theorem xiClauseSeven_holds : Z.xiClauseSeven := fun L b0 K _ ι d f h1 h2 h3 h4 h5 D y a ht z ε δ gb => by
  classical
  obtain ⟨pc, -, -⟩ := b0 K ι d f h1 h2 h3 h4 h5 D y a ht
  obtain ⟨φ, ω, cφ, cω, hf, n1, n2, n3⟩ := exists_factor_functions_ne_zero_at_root ι L.rt h1 h3 h4 h5 gb.pos.2.2
  set δ0 := ι D.j0.1.1 with hδ0
  have hF0 : (X - C D.j0.1.1) * X ^ d - D.j0.1.2 = f := by linear_combination -D.hj.1
  have sl : ∀ t, ‖t - z‖ < δ → ∀ l ∈ D.Pl, t - ι l.1 ≠ 0 := fun t h l hl =>
    sub_ne_zero.2 ((gb.bad t h).1 _ (D.sl l hl).1)
  have hz : ‖z - z‖ < δ := by simpa using gb.pos.2.1
  let Δ : Finset ℂ := (D.Pl.filter fun l => l ≠ D.j0.1 ∧ (X - C l.1) * X ^ d - l.2 = f).image
    fun l => ι l.1
  obtain ⟨Lg, l, ev⟩ := eventually_ne_zero_and_loopAuxiliaryCondition φ ω cφ cω z δ0 Δ ε gb.pos.1 (sl z hz _ D.j0.2) n1 n2
    (n3 _ _ (D.deg.2 _ D.j0.2) hF0) (by
      intro c hc
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨hm, hn, e⟩ := Finset.mem_filter.1 hm
      refine ⟨fun k => hn ?_, sl z hz m hm, n3 _ _ (D.deg.2 m hm) e⟩
      have k := ι.injective k
      refine Prod.ext k ?_
      rw [k] at e; linear_combination hF0 - e)
  obtain ⟨r, hr, ev⟩ := Metric.eventually_nhds_iff.1 ev
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr gb.pos.2.1)] with ρ hρ θ n
  obtain ⟨ρ0, hρ⟩ := hρ
  obtain ⟨ρr, ρδ⟩ := lt_min_iff.1 hρ
  let tt : ℝ → ℂ := fun s => z + ρ * unitCirclePoint₂ s
  have nt : ∀ s, ‖tt s - z‖ = ρ := fun s => by simp [tt, xa_norm, ρ0.le]
  have tz : ∀ s, tt s - z ≠ 0 := fun s => norm_pos_iff.1 (by rw [nt]; exact ρ0)
  have tδ : ∀ s, ‖tt s - z‖ < δ := fun s => by rw [nt]; exact ρδ
  have ev' := fun s => ev (y := tt s) (by rw [dist_eq_norm, nt]; exact ρr)
  let pp : ℂ → ℂ → ℂ := fun t κ => t ^ d + (t - z) * loopAuxiliaryValue φ ω δ0 t κ
  have pl : ∀ (m : K × K[X]) t κ, (X - C m.1) * X ^ d - m.2 = f →
      (t - ι m.1) * pp t κ - m.2.eval₂ ι t = (t - z) * (φ t + (t - ι m.1) * loopAuxiliaryValue φ ω δ0 t κ) := by
    intro m t κ e
    have := (hf t).1
    rw [← e] at this
    simp [eval₂_pow] at this
    simp only [pp]; linear_combination this
  have p0 : ∀ s κ, Z.fb D ι (tt s, pp (tt s) κ) = (tt s - z) * (φ (tt s) + (tt s - δ0) * ω (tt s)) * κ := by
    intro s κ
    have := sl _ (tδ s) _ D.j0.2
    rw [← hδ0] at this
    rw [Z.fb, pl _ _ _ hF0, ← hδ0, loopAuxiliaryValue]; field_simp; ring
  have bx : ∀ s κ, loopAuxiliaryCondition φ ω z δ0 Δ ε (tt s) κ → Z.MemBoxAtRoot d z ε δ (tt s, pp (tt s) κ) := fun s κ h =>
    ⟨tδ s, by simpa [Z.fa, pp] using h.2.1⟩
  have tb : ∀ s κ, loopAuxiliaryCondition φ ω z δ0 Δ ε (tt s) κ → ∀ g ∈ D.Gr, g ≠ X ^ d →
      ‖pp (tt s) κ - tt s ^ d‖ < ‖g.eval₂ ι (tt s) - tt s ^ d‖ := fun s κ h g hg hn =>
    (bx s κ h).2.trans ((gb.bad _ (tδ s)).2.2.2 g hg hn)
  have fo : ∀ s κ, loopAuxiliaryCondition φ ω z δ0 Δ ε (tt s) κ → ∀ g ∈ D.SurfaceFormSet, g ≠ D.g2 none - D.g2 (some D.j0) →
      fv ι g (tt s, pp (tt s) κ) ≠ 0 := by
    rintro s κ h _ ((⟨x, rfl⟩ | ⟨g, rfl⟩) | ⟨m, rfl⟩) hn e
    · exact (gb.bad _ (tδ s)).1 x x.2 (sub_eq_zero.1 ((fv_g0_sub D ι x _).symm.trans e))
    · have e := sub_eq_zero.1 ((fv_g1_sub D ι g _).symm.trans e)
      by_cases k : g.1 = X ^ d
      · rw [k] at e
        simp [pp, eval₂_pow, tz s, h.1] at e
      · have := tb s κ h g g.2 k
        rw [show pp (tt s) κ = _ from e] at this
        exact this.false
    · have e := (fv_g2_sub D ι m _).symm.trans e
      have hF := (gb.one _ (bx s κ h)).2 m m.2 (sub_eq_zero.1 e)
      rw [pl _ _ _ hF] at e
      refine h.2.2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨m.2, fun k => hn ?_, hF⟩))
        ((mul_eq_zero.1 e).resolve_left (tz s))
      rw [show m = D.j0 from Subtype.ext k]
  let T := {u : ℂ // Complex.exp u ∈ Complex.exp '' range l ∨ ‖Complex.exp u‖ ≤ ‖Complex.exp Lg‖}
  have sf : ∀ (s : ℝ) (u : T), ∀ g ∈ D.SurfaceFormSet, fv ι g (tt s, pp (tt s) (Complex.exp u.1)) ≠ 0 := by
    intro s u g hg
    by_cases k : g = D.g2 none - D.g2 (some D.j0)
    · rw [k, fv_g2_sub]
      exact (p0 s _).trans_ne (mul_ne_zero (mul_ne_zero (tz s) (ev' s).1) (Complex.exp_ne_zero _))
    · exact fo s _ ((ev' s).2 _ u.2) g hg k
  have ct : Continuous tt := by fun_prop
  have cv : Continuous fun w : unitInterval × T => Complex.exp w.2.1 :=
    Complex.continuous_exp.comp (continuous_subtype_val.comp continuous_snd)
  let Gm : C(unitInterval × T, TubeAboutPowerCurve D ι) :=
    ⟨fun w => ⟨⟨(tt w.1, pp (tt w.1) (Complex.exp w.2.1)), sf _ _⟩, tb _ _ ((ev' _).2 _ w.2.2)⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have c1 : Continuous fun w : unitInterval × ℂ => (tt w.1, pp (tt w.1) w.2) := by
        simp only [pp, loopAuxiliaryValue]
        fun_prop (disch := exact fun w => sl _ (tδ _) _ D.j0.2)
      exact c1.comp (continuous_fst.prodMk cv)⟩
  let c2 : ℂ := 2 * Real.pi * Complex.I
  have per : ∀ u, Complex.exp (u + c2) = Complex.exp u := fun u => Complex.exp_periodic u
  let l1 : C(unitInterval, T) := ⟨fun s => ⟨l s, Or.inl ⟨_, ⟨s, rfl⟩, rfl⟩⟩, by fun_prop⟩
  have e2 : ∀ s : ℝ, Complex.exp (Lg + c2 * s) = Complex.exp Lg * unitCirclePoint₂ s := fun s => Complex.exp_add _ _
  let l2 : C(unitInterval, T) := ⟨fun s => ⟨Lg + c2 * (s : ℝ), Or.inr (by
    rw [e2, norm_mul, xa_norm, mul_one])⟩, by fun_prop⟩
  let l3 : C(unitInterval, T) := ⟨fun s => ⟨l (unitInterval.symm s) + c2,
    Or.inl ⟨_, ⟨_, rfl⟩, (per _).symm⟩⟩, by fun_prop⟩
  let q1 : Path (l1 0) (l2 0) := ⟨l1, rfl, Subtype.ext (by simp [l1, l2])⟩
  let q2 : Path (l2 0) (l3 0) := ⟨l2, rfl, Subtype.ext (by simp [l3, l2])⟩
  let q3 : Path (l3 0) (l3 1) := ⟨l3, rfl, rfl⟩
  let Θ := q1.trans (q2.trans q3)
  have Θ0 : (Θ 0).1 = 0 := by rw [Θ.source]; simp [l1]
  have Θ1 : (Θ 1).1 = c2 := by rw [Θ.target]; simp [l3]
  have x1 : Complex.exp c2 = 1 := Complex.exp_two_pi_mul_I
  let g0 : C(T, TubeAboutPowerCurve D ι) := Gm.comp ⟨fun u => (0, u), by fun_prop⟩
  let γ : C(unitInterval, TubeAboutPowerCurve D ι) := Gm.comp ⟨fun s => (s, Θ 0), by fun_prop⟩
  let η : C(unitInterval, TubeAboutPowerCurve D ι) := g0.comp Θ.toContinuousMap
  have pp1 : ∀ t, pp t 1 = z ^ d := fun t => by
    simp only [pp, loopAuxiliaryValue]; linear_combination -(hf t).2
  have t01 : tt 1 = tt 0 := by simp [tt, unitCirclePoint_apply_zero, unitCirclePoint_apply_one]
  have cm : curveClass₂ γ * curveClass₂ η = curveClass₂ η * curveClass₂ γ :=
    L.sq _ (Gm.comp ⟨fun w => (w.1, Θ w.2), by fun_prop⟩) γ η γ η fun s => ⟨rfl,
      Subtype.ext (Subtype.ext (by
        show (tt s, pp (tt s) (Complex.exp (Θ 0).1)) = (tt s, pp (tt s) (Complex.exp (Θ 1).1))
        rw [Θ0, Θ1, x1, Complex.exp_zero])), rfl,
      Subtype.ext (Subtype.ext (by
        show (tt 0, pp (tt 0) _) = (tt 1, pp (tt 1) _)
        rw [t01]; rfl))⟩
  have eη : curveClass₂ η = (profinitePathMap g0 (cls q1))⁻¹ * curveClass₂ (g0.comp l2) * profinitePathMap g0 (cls q1) := by
    rw [← profinitePathMap_clc_of_apply_eq g0 Θ.toContinuousMap η fun _ => rfl, ← xa_cls, cls_trans, cls_trans, map_mul,
      map_mul, xa_cls q1, xa_cls q2, xa_cls q3, profinitePathMap_clc_of_apply_eq g0 _ (g0.comp l1) fun _ => rfl,
      profinitePathMap_clc_of_apply_eq g0 q2.toContinuousMap (g0.comp l2) fun _ => rfl,
      profinitePathMap_clc_of_apply_eq g0 q3.toContinuousMap (g0.comp l3) fun _ => rfl,
      xa_rev (g0.comp l1) (g0.comp l3) fun s => Subtype.ext (Subtype.ext (by
        show (tt 0, pp (tt 0) (Complex.exp (_ + c2))) = _
        rw [per]; rfl))]
  obtain ⟨π, hπ⟩ := xa_ne n.b (γ 0)
  let v : ℝ → ℂ × ℂ := fun s => (η (projIcc 0 1 zero_le_one s)).1.1
  have hv : ∀ s : unitInterval, v s = (tt 0, pp (tt 0) (Complex.exp (Θ s).1)) := fun s => by
    simp only [v, projIcc_val]; rfl
  have v0 : v 0 = (tt 0, z ^ d) := (hv 0).trans (by rw [Θ0, Complex.exp_zero, pp1])
  have v1 : v 1 = (tt 0, z ^ d) := (hv 1).trans (by rw [Θ1, x1, pp1])
  set u0 := (tt 0 - z) * (φ (tt 0) + (tt 0 - δ0) * ω (tt 0)) with hu0
  have u0n : u0 ≠ 0 := mul_ne_zero (tz 0) (ev' 0).1
  set β := u0 / (tt 0 - δ0) with hβ
  have βn : β ≠ 0 := div_ne_zero u0n (sl _ (tδ 0) _ D.j0.2)
  have lin : ∀ κ, pp (tt 0) κ = pp (tt 0) 0 + β * κ := fun κ => by
    simp only [pp, loopAuxiliaryValue, hβ, hu0]; ring
  have ball : ∀ p ∈ Metric.closedBall (pp (tt 0) 0) ‖β * Complex.exp Lg‖,
      ∃ κ, p = pp (tt 0) κ ∧ loopAuxiliaryCondition φ ω z δ0 Δ ε (tt 0) κ := fun p hp => by
    refine ⟨(p - pp (tt 0) 0) / β, by rw [lin (_ / _)]; field_simp; ring, (ev' 0).2 _ (Or.inr ?_)⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 βn), ← norm_mul, mul_comm, ← dist_eq_norm]
    exact hp
  have ηn := mul_ne_zero βn (Complex.exp_ne_zero Lg)
  have h2' : ∀ s, ((g0.comp l2) s).1.1 = (tt 0, pp (tt 0) 0 + β * Complex.exp Lg * unitCirclePoint₂ s) := fun s => by
    show (tt 0, pp (tt 0) (Complex.exp (Lg + c2 * (s : ℝ)))) = _
    rw [e2, lin (_ * _), mul_assoc]
  have eq : n.ψ (π⁻¹ * curveClass₂ η * π) =
      n.ψ ((profinitePathMap g0 (cls q1) * π)⁻¹ * curveClass₂ (g0.comp l2) * (profinitePathMap g0 (cls q1) * π)) := by
    rw [eη]; congr 1; group
  refine ⟨v, fun s => (tt 0, pp (tt 0) 0 + β * Complex.exp Lg * unitCirclePoint₂ s), _, _,
    ⟨by simp [unitCirclePoint_apply_zero, unitCirclePoint_apply_one], v0.trans v1.symm, v0.symm, γ, η, fun s => ⟨?_, (hv s).symm⟩,
      π, hπ, rfl, rfl⟩, ?_, fun s => ?_, ⟨⟨fun s => Complex.log u0 + (Θ s).1,
        continuous_const.add (continuous_subtype_val.comp Θ.continuous)⟩,
      fun s => ?_, ?_⟩, ⟨_, _, _, ηn, rfl, ⟨norm_pos_iff.2 ηn, ?_, fun g hg hn p hp => ?_⟩,
      fun p hp => ?_⟩, by simp [unitCirclePoint_apply_zero, unitCirclePoint_apply_one], by simp [unitCirclePoint_apply_zero, unitCirclePoint_apply_one], rfl, g0.comp l2,
      g0.comp l2, fun s => ⟨h2' s, h2' s⟩, _, P.mul (P.map g0 (cls_mem q1)) ?_, eq, eq⟩
  · show (tt s, pp (tt s) (Complex.exp (Θ 0).1)) = (tt s, z ^ d)
    rw [Θ0, Complex.exp_zero, pp1]
  · show _ * _ = _ * _
    rw [← psi_map_mul, ← psi_map_mul]
    congr 1
    calc _ = π⁻¹ * (curveClass₂ γ * curveClass₂ η) * π := by group
      _ = _ := by rw [cm]; group
  · rw [hv]; exact bx 0 _ ((ev' 0).2 _ (Θ s).2)
  · rw [hv, p0]
    show _ = Complex.exp (Complex.log u0 + (Θ s).1)
    rw [Complex.exp_add, Complex.exp_log u0n]
  · show Complex.log u0 + (Θ 1).1 - (Complex.log u0 + (Θ 0).1) = _
    rw [Θ0, Θ1]; simp [c2]
  · rw [fv_g2_sub]; exact (p0 0 0).trans (mul_zero _)
  · obtain ⟨κ, rfl, h⟩ := ball p hp
    exact fo 0 κ h g hg hn
  · obtain ⟨κ, rfl, h⟩ := ball p hp
    exact bx 0 κ h
  · rw [← Θ.source]; exact hπ

end PadicSections.GrothendieckTeichmullerTheory.X
