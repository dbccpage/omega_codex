import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part06
noncomputable section
open Polynomial Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.X

theorem lL2_holds : Z.lL2 := fun L K _ ι d f _ _ _ _ _ D y a _ z ε δ θ n u v p q gb lo bx wu wv k k0 k1 k2 => by
  obtain ⟨u01, v01, uv, γ, η, h, π, -, rfl, rfl⟩ := lo
  let Y := {w : ℝ × ℂ // w.1 ∈ (univ : Set ℝ) ∧ ‖w.2‖ ∈ Ioo (0 : ℝ) 1}
  have inj : ∀ w : Y, Function.Injective ![w.1.2, 0, 1] := fun w => by
    have h0 : w.1.2 ≠ 0 := norm_pos_iff.1 w.2.2.1
    have h1 : w.1.2 ≠ 1 := fun e => by simpa [e] using w.2.2.2
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have cv : Continuous fun w : Y => w.1.2 := continuous_snd.comp continuous_subtype_val
  let β : C(Y, M (Fin 3)) := mk.comp ⟨fun w => ⟨_, inj w⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let vl : C(TubeAboutPowerCurve D ι, FormSurface ι D.SurfaceFormSet) := ⟨Subtype.val, continuous_subtype_val⟩
  have cb : Continuous (Z.fb D ι) := by
    have := continuous_polynomial_eval2_complex ι D.j0.1.2
    unfold Z.fb; fun_prop
  have key : ∀ (γ : C(unitInterval, TubeAboutPowerCurve D ι)), (∀ s, Z.MemBoxAtRoot d z ε δ (γ s).1.1) →
      ∃ γ' : C(unitInterval, Y), (∀ s, (γ' s).1 = (0, Z.fb D ι (γ s).1.1)) ∧
        profinitePathMap (fg k) (profinitePathMap a.f2 (profinitePathMap vl (curveClass₂ γ))) = profinitePathMap β (curveClass₂ γ') := fun γ hb => by
    let γ' : C(unitInterval, Y) := ⟨fun s => ⟨(0, Z.fb D ι (γ s).1.1), trivial,
      norm_pos_iff.2 ((fv_g2_sub D ι D.j0 _).symm.trans_ne ((γ s).1.2 _ (Or.inr ⟨_, rfl⟩))),
      (gb.one _ (hb s)).1⟩, Continuous.subtype_mk (by fun_prop) _⟩
    refine ⟨γ', fun _ => rfl, ?_⟩
    rw [← profinitePathMap_comp, ← profinitePathMap_comp, profinitePathMap_clc_of_apply_eq β γ' (β.comp γ') fun _ => rfl]
    refine profinitePathMap_clc_of_apply_eq _ _ _ fun s => ?_
    obtain ⟨c, hc, e⟩ := a.rep.2.2 (γ s).1
    show fg k (a.f2 (γ s).1) = _
    rw [e, fg_mk]
    refine Quotient.sound ⟨1, -c.1 (some D.j0), one_ne_zero, fun i => ?_⟩
    show ![Z.fb D ι (γ s).1.1, 0, 1] i = 1 * c.1 (k i) + _
    fin_cases i
    · simp [k0, hc, fv, ClosedPlaneData.g2, Z.fb]; ring
    · simp [k1]
    · simp [k2, hc, fv, ClosedPlaneData.g2, D.hj.2.2]; ring
  obtain ⟨γ', h1, e1⟩ := key γ fun s => by rw [(h s).1]; exact (bx s).1
  obtain ⟨η', h2, e2⟩ := key η fun s => by rw [(h s).2]; exact (bx s).2
  have e : curveClass₂ γ' = curveClass₂ η' := by
    have a0 : η' 0 = γ' 0 := Subtype.ext (by rw [h1, h2, (h 0).1, (h 0).2]; exact congrArg _ (congrArg _ uv.symm))
    have a1 : η' 1 = γ' 1 := Subtype.ext (by
      rw [h1, h2, (h 1).1, (h 1).2]; exact congrArg _ (congrArg _ (v01.symm.trans (uv.symm.trans u01))))
    obtain ⟨t1, b1, c1⟩ := wu
    obtain ⟨t2, b2, c2⟩ := wv
    exact ((L.cyc ℝ univ (Ioo 0 1) convex_univ ordConnected_Ioo (by simp) _ _).1 ⟨γ', rfl, rfl⟩
      ⟨η', a0, a1⟩ _ ⟨t1, fun s => by rw [← b1, ← (h s).1]; exact congrArg Prod.snd (h1 s), c1⟩
      ⟨t2, fun s => by rw [← b2, ← (h s).2]; exact congrArg Prod.snd (h2 s), c2⟩).trans (xa_cls _)
  show profinitePathMap (fg k) (profinitePathMap a.f2 (_ * profinitePathMap vl _ * _)) = profinitePathMap (fg k) (profinitePathMap a.f2 (_ * profinitePathMap vl _ * _))
  simp only [map_mul, e1, e2, e]

theorem lL1_holds : Z.lL1 := fun L b0 K _ ι d f h1 h2 h3 h4 h5 D y a ht z ε δ θ n u p gb lo bx wu => by
  obtain ⟨-, -, hB⟩ := b0 K ι d f h1 h2 h3 h4 h5 D y a ht
  obtain ⟨-, -, -, τ, υ, e, hτ, -, he, e0, e1, -⟩ := L.th K ι d f h1 h2 h3 h4 h5 D y a
  obtain ⟨u01, -, -, γ, γ2, h, π, hπ, rfl, -⟩ := lo
  let Y := {w : ℂ × ℂ // w.1 ∈ Metric.ball z δ ∧ ‖w.2‖ ∈ Ioo (0 : ℝ) ε}
  have yb : ∀ w : Y, Z.MemBoxAtRoot d z ε δ (w.1.1, w.1.1 ^ d + w.1.2) := fun w =>
    ⟨mem_ball_iff_norm.1 w.2.1, by simpa [Z.fa] using w.2.2.2⟩
  have ya : ∀ w : Y, Z.fa d (w.1.1, w.1.1 ^ d + w.1.2) ≠ 0 := fun w => by simpa [Z.fa] using w.2.2.1
  have cg : Continuous fun s => ((γ s).1.1.1, Z.fa d (γ s).1.1) := by unfold Z.fa; fun_prop
  have cv : Continuous fun w : Y => w.1 := continuous_subtype_val
  let μ : C(Y, PuncturedLineFamily τ) := ⟨fun w => ⟨(⟨w.1.1, fun ⟨x, k⟩ => (gb.bad _ (yb w).1).1 x x.2 k.symm⟩,
      w.1.1 ^ d + w.1.2), fun ⟨g, k⟩ => snd_ne_eval_of_mem_box gb (yb w) (ya w) g g.2 (k.symm.trans (hτ _ _))⟩,
    Continuous.subtype_mk ((cv.fst.subtype_mk _).prodMk ((cv.fst.pow _).add cv.snd)) _⟩
  let vl : C(TubeAboutPowerCurve D ι, FormSurface ι D.SurfaceFormSet) := ⟨Subtype.val, continuous_subtype_val⟩
  set ξ := (PuncturedLineFamily.pr υ).comp e with hξ
  have key : ∀ (β : C(unitInterval, TubeAboutPowerCurve D ι)) (β' : C(unitInterval, Y)),
      (∀ s, (β s).1.1 = ((β' s).1.1, (β' s).1.1 ^ d + (β' s).1.2)) →
      profinitePathMap ξ (profinitePathMap vl (curveClass₂ β)) = profinitePathMap μ (curveClass₂ β') := fun β β' hb => by
    rw [← profinitePathMap_comp, profinitePathMap_clc_of_apply_eq μ β' (μ.comp β') fun _ => rfl]
    exact profinitePathMap_clc_of_apply_eq _ _ _ fun s => Subtype.ext (Prod.ext (Subtype.ext
      ((he _).1.trans (Prod.ext_iff.1 (hb s)).1)) ((he _).2.1.trans (Prod.ext_iff.1 (hb s)).2))
  let γ' : C(unitInterval, Y) := ⟨fun s => ⟨((γ s).1.1.1, Z.fa d (γ s).1.1),
      mem_ball_iff_norm.2 (by rw [(h s).1]; exact (bx s).1),
      norm_pos_iff.2 ((fv_om_eq_sub_pow ι _).symm.trans_ne ((γ s).1.2 _ (om_mem_fo D))),
      by rw [(h s).1]; exact (bx s).2⟩, cg.subtype_mk _⟩
  set t0 := (γ' 0).1.1 with ht0
  set a0 := (γ' 0).1.2 with ha0
  have n0 : ‖a0‖ ∈ Ioo 0 ε := (γ' 0).2.2
  have b0 : (γ 0).1.1 = (t0, t0 ^ d + a0) := by simp [ht0, ha0, γ', Z.fa]
  let Cr : Set ℂ := (fun l : K × K[X] => l.2.eval₂ ι t0 / (t0 - ι l.1) - t0 ^ d) '' D.Pl
  have fC : Cr.Finite := D.Pl.finite_toSet.image _
  have sl := sub_ne_zero_of_norm_sub_lt gb (yb (γ' 0)).1
  have aC : a0 * ((1 : ℝ) : ℂ) ∈ Crᶜ := by
    rintro ⟨l, hl, k⟩
    refine (γ 0).1.2 _ (Or.inr ⟨⟨l, hl⟩, rfl⟩) ?_
    have := sl l hl
    rw [fv_g2_sub, b0, show a0 = _ from by simpa using k.symm]
    show (t0 - ι l.1) * (t0 ^ d + _) - l.2.eval₂ ι t0 = 0
    rw [add_sub_cancel, mul_div_cancel₀ _ this, sub_self]
  obtain ⟨x0, hx0, hx⟩ := exists_Ioc_subset_of_mem_nhds' (ContinuousAt.preimage_mem_nhds
    (f := fun x : ℝ => a0 * (x : ℂ)) (by fun_prop) (fC.isClosed.isOpen_compl.mem_nhds aC)) zero_lt_one
  obtain ⟨x, x1, x2⟩ := (Ioo_infinite hx0.2).exists_notMem_finite (fC.image fun c => ‖c‖ / ‖a0‖)
  let σ : unitInterval → ℝ := fun r => 1 - r * (1 - x)
  have hσ : ∀ r, σ r ∈ Ioc x0 1 := fun r => by
    have := r.2.1; have := r.2.2; have := x1.1; have := x1.2
    constructor <;> simp only [σ] <;> nlinarith
  have nσ : ∀ r (s : ℝ), ‖a0 * (σ r : ℂ) * unitCirclePoint₂ s‖ = ‖a0‖ * σ r := fun r s => by
    rw [norm_mul, norm_mul, xa_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hx0.1.trans (hσ r).1.le)]
  let F : C(unitInterval × unitInterval, Y) := ⟨fun w => ⟨(t0, a0 * (σ w.1 : ℂ) * unitCirclePoint₂ w.2), (γ' 0).2.1, by
      rw [nσ]
      exact ⟨mul_pos n0.1 (hx0.1.trans_lt (hσ _).1), (mul_le_of_le_one_right n0.1.le (hσ _).2).trans_lt n0.2⟩⟩,
    Continuous.subtype_mk (by simp only [σ]; fun_prop) _⟩
  have lift : ∀ β' : C(unitInterval, Y), (∀ s, (β' s).1.1 = t0 ∧ (β' s).1.2 ∉ Cr) →
      ∃ β : C(unitInterval, TubeAboutPowerCurve D ι), ∀ s, (β s).1.1 = ((β' s).1.1, (β' s).1.1 ^ d + (β' s).1.2) := by
    intro β' hb
    have c1 := cv.comp β'.continuous
    refine ⟨⟨fun s => ⟨⟨_, fun g hg k => ?_⟩, norm_sub_pow_lt_of_bx gb (yb (β' s))⟩, Continuous.subtype_mk
      (Continuous.subtype_mk (c1.fst.prodMk ((c1.fst.pow _).add c1.snd)) _) _⟩, fun _ => rfl⟩
    obtain ⟨l, -, k⟩ := exists_pl_eq_of_fv_eq_zero gb (yb (β' s)) (ya _) g hg k
    refine (hb s).2 ⟨l, l.2, ?_⟩
    simp only [(hb s).1] at k
    show _ / _ - _ = _
    rw [← k, mul_div_cancel_left₀ _ (sl _ l.2), add_sub_cancel_left]
  let lb : C(unitInterval, Y) := F.comp ⟨fun s => (s, 0), by fun_prop⟩
  let c0 : C(unitInterval, Y) := F.comp ⟨fun s => (0, s), by fun_prop⟩
  let c1 : C(unitInterval, Y) := F.comp ⟨fun s => (1, s), by fun_prop⟩
  have sq := L.sq _ F lb c1 lb c0 fun s => ⟨rfl, Subtype.ext (by simp [lb, F, unitCirclePoint_apply_zero, unitCirclePoint_apply_one]), rfl, rfl⟩
  obtain ⟨l, hl⟩ := lift lb fun s => ⟨rfl, by simpa [lb, F, unitCirclePoint_apply_zero] using hx (hσ s)⟩
  obtain ⟨c, hc⟩ := lift c1 fun s => ⟨rfl, fun k => x2 ⟨_, k, by
    show ‖a0 * (σ 1 : ℂ) * unitCirclePoint₂ s‖ / _ = _
    rw [nσ, mul_div_cancel_left₀ _ n0.1.ne']; simp [σ]⟩⟩
  have eγ : curveClass₂ γ' = curveClass₂ c0 := by
    have an := norm_pos_iff.1 n0.1
    have g1 : γ 1 = γ 0 := Subtype.ext (Subtype.ext (by rw [(h 1).1, (h 0).1]; exact u01.symm))
    obtain ⟨t1, b1, c1⟩ := wu
    exact ((L.cyc ℂ _ (Ioo 0 ε) (convex_ball z δ) ordConnected_Ioo (by simp) _ _).1 ⟨γ', rfl, rfl⟩
      ⟨c0, Subtype.ext (by simp [c0, F, σ, unitCirclePoint_apply_zero, ht0, ha0]),
        Subtype.ext (by simp [c0, F, σ, unitCirclePoint_apply_one, ht0, ha0, γ', g1])⟩ _
      ⟨t1, fun s => by rw [← b1, ← (h s).1]; rfl, c1⟩
      ⟨⟨fun s => Complex.log a0 + 2 * Real.pi * Complex.I * (s : ℝ), by fun_prop⟩, fun s => by
        simp [c0, F, σ, Complex.exp_add, Complex.exp_log an, unitCirclePoint₂], by simp⟩).trans (xa_cls _)
  have hP : curveClass₂ l ∈ P (γ 0) (c 0) := clc_mem_p l
    (Subtype.ext (Subtype.ext (by rw [hl, b0]; simp [lb, F, σ, unitCirclePoint_apply_zero])))
    (Subtype.ext (Subtype.ext (by rw [hl, hc]; rfl)))
  have q := (hB θ n).2.2.2.2.2 t0 (a0 * (σ 1 : ℂ))
    (fun s => (t0, t0 ^ d + a0 * (σ 1 : ℂ) * unitCirclePoint₂ s)) _ _ ⟨by simp [unitCirclePoint_apply_zero, unitCirclePoint_apply_one],
    by simp [unitCirclePoint_apply_zero, unitCirclePoint_apply_one], rfl, c, c, fun s => ⟨hc s, hc s⟩, _, P.mul hP hπ, rfl, rfl⟩
  have E : profinitePathMap ξ (n.ψ (π⁻¹ * curveClass₂ γ * π)) = profinitePathMap ξ (n.ψ ((curveClass₂ l * π)⁻¹ * curveClass₂ c * (curveClass₂ l * π))) := by
    show profinitePathMap ξ (_ * profinitePathMap vl _ * _) = profinitePathMap ξ (_ * profinitePathMap vl _ * _)
    simp only [map_mul, map_inv]
    rw [key γ γ' fun s => by simp [γ', Z.fa], key l lb hl, key c c1 hc, eγ,
      eq_inv_mul_of_mul_eq sq, map_mul, map_mul, map_inv]
    group
  refine ⟨Eq.trans ?_ q.1, Eq.trans ?_ q.2⟩
  · show profinitePathMap a.f0 _ = profinitePathMap a.f0 _
    rw [show profinitePathMap a.f0 = profinitePathMap _ from congrArg _ e0, profinitePathMap_comp, profinitePathMap_comp _ ξ, E, ← profinitePathMap_comp, ← profinitePathMap_comp]
    rfl
  · show profinitePathMap a.f1 _ = profinitePathMap a.f1 _
    rw [show profinitePathMap a.f1 = profinitePathMap _ from congrArg _ e1, profinitePathMap_comp, E, ← profinitePathMap_comp]

end PadicSections.GrothendieckTeichmullerTheory.X
