import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasPhi.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part03
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.X
open PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
theorem k9_holds : K9 := fun L b0 fb K _ ι d f h1 h2 h3 h4 h5 D y a ht z hz hf => by
  obtain ⟨pc, -, b0⟩ := b0 K ι d f h1 h2 h3 h4 h5 D y a ht
  obtain ⟨Z, z1, -, ru⟩ := (L.ru K ι d f h1 h2 h3 h4 h5 D).2 y ht
  have r1 := (L.ru K ι d f h1 h2 h3 h4 h5 D).1
  let A : D.Gr ⊕ D.UnsplitPlanes → ℂ → ℝ := fun j t => ‖D.u ι j t - t ^ d‖
  have cA : ∀ j, ContinuousAt (A j) z := fun j => by
    refine (ContinuousAt.sub ?_ (by fun_prop)).norm
    cases j with
    | inl g => exact (continuous_polynomial_eval2_complex ι _).continuousAt
    | inr u => exact (continuous_polynomial_eval2_complex ι _).continuousAt.div (by fun_prop) (sub_ne_zero.2 (hz _ (D.sl _ u.1.2).1))
  obtain ⟨R, R0, hR⟩ := sep (fun j => A j z) 0 {j | 0 < A j z} fun _ h => h
  have e1 : ∀ᶠ t in 𝓝 z, t ∉ ι '' (D.S : Set K) ∧ (t ∈ Z → t = z) ∧ ∀ j, (A j z = 0 ∧ A j t < R / 2) ∨ R < A j t := by
    refine Eventually.and ((D.S.finite_toSet.image ι).isClosed.isOpen_compl.mem_nhds fun ⟨x, hx, e⟩ => hz x hx e.symm) (Eventually.and ?_
      (eventually_all.2 fun j => ?_))
    · filter_upwards [(ru.2.1.diff (t := {z})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with t h h'
      by_contra h''; exact h ⟨h', h''⟩
    · rcases (norm_nonneg (D.u ι j z - z ^ d)).eq_or_lt with c | c
      · exact ((cA j).eventually_lt continuousAt_const (show A j z < R / 2 from c.symm.trans_lt (half_pos R0))).mono fun t h => .inl ⟨c.symm, h⟩
      · exact (continuousAt_const.eventually_lt (cA j) (hR j c)).mono fun t h => .inr h
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 e1
  have gr : ∀ t, dist t z < δ → ∀ h ∈ D.Gr, h ≠ X ^ d → R < ‖h.eval₂ ι t - t ^ d‖ := fun t h g hg hn =>
    ((hδ h).2.2 (.inl ⟨g, hg⟩)).resolve_left fun c => by
      obtain ⟨x, hx, e⟩ := (L.rt K ι d h5 (g - X ^ d) (sub_ne_zero.2 hn) ((natDegree_sub_le _ _).trans
        (max_le (D.deg.1 g hg) (by simp)))).2 z (by simpa [eval₂_sub, A, ClosedPlaneData.u] using c.1)
      exact hz x (D.gg g hg _ D.mem.2.2.1 hn x hx) e
  have nR : ‖((R / 2 : ℝ) : ℂ)‖ = R / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (half_pos R0).le]
  filter_upwards [Ioo_mem_nhdsGT δ0] with ρ hρ θ n g hg N χ hχ
  have hd : ∀ (r : unitInterval) (s : ℝ), dist (z + (r : ℝ) * (ρ * unitCirclePoint₂ s)) z < δ := fun r s => by
    simp only [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, norm_unitCirclePoint_eq_one₂, Real.norm_of_nonneg r.2.1, Real.norm_of_nonneg hρ.1.le]
    nlinarith [r.2.1, r.2.2, hρ.1, hρ.2]
  have hd1 : ∀ s, dist (z + ρ * unitCirclePoint₂ s) z < δ := fun s => by simpa using hd 1 s
  have := continuous_unitCirclePoint
  let F : C(unitInterval × unitInterval, TubeAboutPowerCurve D ι) := ⟨fun x => ⟨⟨(z + (x.1 : ℝ) * (ρ * unitCirclePoint₂ x.2), (z + (x.1 : ℝ) * (ρ * unitCirclePoint₂ x.2)) ^ d + (R / 2 : ℝ)),
    (r1 _ (hδ (hd _ _)).1 _).2 fun j e => by
      have := (hδ (hd x.1 x.2)).2.2 j
      simp only [A, ← e, add_sub_cancel_left, nR] at this
      rcases this with c | c <;> linarith [c]⟩, fun h hh hn => by
      have := gr _ (hd x.1 x.2) h hh hn
      simp only [add_sub_cancel_left, nR]; linarith⟩, Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _⟩
  let γ : C(unitInterval, TubeAboutPowerCurve D ι) := F.comp ⟨fun s => (1, s), by fun_prop⟩
  have γ1 : curveClass₂ γ = 1 := by
    have := L.sq _ F (F.comp ⟨fun s => (s, 0), by fun_prop⟩) γ (F.comp ⟨fun s => (s, 0), by fun_prop⟩) (F.comp ⟨fun s => (0, s), by fun_prop⟩)
      fun s => ⟨rfl, Subtype.ext (Subtype.ext (by simp [F, circle_param_zero₂, circle_param_one₂])), rfl, rfl⟩
    rw [xa_const (F.comp ⟨fun s => (0, s), by fun_prop⟩) (F (0, 0)) fun s => Subtype.ext (Subtype.ext (by simp [F])), mul_one] at this
    exact right_eq_mul.1 this
  obtain ⟨π, hπ⟩ := xa_ne n.b (γ 0)
  obtain ⟨w, hw, hw'⟩ := (b0 θ n).2.2.2.2.1 _ g hg R R0
  have e : (1 : G (FormSurface ι D.SurfaceFormSet)) = n.ψ (π⁻¹ * curveClass₂ γ * π) := by simp [γ1, TubeData.ψ]
  rw [fb K ι d f h1 h2 h3 h4 h5 D y a ht θ n _ w (fun _ => (R / 2 : ℝ)) (fun _ => R) g 1 continuous_const rfl hw
    ⟨1, ⟨by simp [circle_param_zero₂, circle_param_one₂], by simp [circle_param_zero₂, circle_param_one₂], rfl, γ, γ, fun s => by simp [γ, F], π, hπ, e, e⟩, (map_one _).symm⟩
    (fun s => ⟨(hw' s).1, by rw [nR]; linarith, (hw' s).2, gr _ (hd1 s), fun l hl p hp hle => ?_⟩) N χ hχ]
  · have := hχ.1.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have sp : ∀ l' (h' : l' ∈ D.Pl), (z + ρ * unitCirclePoint₂ s - ι l'.1) * p = l'.2.eval₂ ι (z + ρ * unitCirclePoint₂ s) →
      ∃ u : D.UnsplitPlanes, u.1 = ⟨l', h'⟩ ∧ p = D.u ι (.inr u) (z + ρ * unitCirclePoint₂ s) := fun l' h' e =>
    (f3_split D ι ⟨l', h'⟩ (hδ (hd1 s)).1 e).resolve_left fun ⟨g, hg⟩ => by
      by_cases c : g.1 = X ^ d
      · exact (hw' s).2 (.inr ⟨l', h', by rw [← e, hg, c]; simp⟩)
      · exact (gr _ (hd1 s) _ g.2 c).not_ge (hg ▸ hle)
  obtain ⟨u, u1, u2⟩ := sp l hl hp
  have c := ((hδ (hd1 s)).2.2 (.inr u)).resolve_right (by simpa only [A, ← u2, not_lt] using hle)
  refine ⟨by have := c.2; simp only [A, ← u2] at this; linarith, fun e => hf ?_, fun l' h' e => ?_⟩
  · have h0 := sub_ne_zero.2 (hz _ (D.sl _ hl).1)
    have := c.1
    simp only [A, ClosedPlaneData.u, Sum.elim_inr, u1, norm_eq_zero, sub_eq_zero, div_eq_iff h0] at this
    rw [D.hj.1, ← e]; simp [eval₂_sub, eval₂_mul, this]; ring
  · obtain ⟨v, v1, v2⟩ := sp l' h' e
    have := (ru.2.2.2 _ fun h => by
      have := (hδ (hd1 s)).2.1 h
      simp [unitCirclePoint_ne_zero₂, hρ.1.ne'] at this).1 (v2.symm.trans u2)
    exact congrArg Subtype.val (v1.symm.trans ((congrArg Subtype.val (Sum.inr.inj this)).trans u1))
end PadicSections.GrothendieckTeichmullerTheory.X
