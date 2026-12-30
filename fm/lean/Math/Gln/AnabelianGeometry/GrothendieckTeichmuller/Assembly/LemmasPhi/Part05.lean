import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasPhi.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part02
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.X
open PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
theorem f2_sq {J : Type} (F : ℝ → ℝ → J → ℂ) (hc : Continuous fun x : ℝ × ℝ => F x.1 x.2)
    (hi : ∀ r s : unitInterval, Function.Injective (F r s)) (h01 : ∀ r, F r 1 = F r 0) {g} (H : Cv (F 0) g) (a : PlaneConfiguration J) (ha : a.1 = F 0 0) :
    ∃ (b : PlaneConfiguration J) (g' w : G (M J)), b.1 = F 1 0 ∧ Cv (F 1) g' ∧ w ∈ P (mk a) (mk b) ∧ g = w⁻¹ * g' * w := by
  obtain ⟨g', H'⟩ := exists_curve_class (F 1) (hc.comp (f := fun s : unitInterval => ((1 : ℝ), (s : ℝ))) (by fun_prop)) (hi 1)
  obtain ⟨w, V⟩ := exists_curve_class (fun r => F r 0) (hc.comp (f := fun s : unitInterval => ((s : ℝ), (0 : ℝ))) (by fun_prop)) (hi · 0)
  have := curve_class_square_comm F (hc.comp (f := fun x : unitInterval × unitInterval => ((x.1 : ℝ), (x.2 : ℝ))) (by fun_prop)) hi H H' V V
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun s => h01 s
  exact ⟨⟨_, hi 1 0⟩, g', w, rfl, H', curve_class_mem_paths V _ _ ha rfl, by rw [mul_assoc, ← this]; group⟩
theorem f2_ball {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (s : ℝ) : (r : ℂ) * unitCirclePoint₂ s ∈ Metric.closedBall (0 : ℂ) 1 := by
  simpa [norm_unitCirclePoint_eq_one₂, abs_of_nonneg h0] using h1
theorem f2_null {J : Type} (b : ℂ → J → ℂ) (hb : Continuous b) (hi : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective (b z))
    {g} (H : Cv (fun s => b (unitCirclePoint₂ s)) g) : g = 1 := by
  have := continuous_unitCirclePoint
  obtain ⟨c, g', w, hc, H', -, rfl⟩ := f2_sq (fun r s => b ((1 - r : ℝ) * unitCirclePoint₂ s)) (by fun_prop)
    (fun r s => hi _ (f2_ball (by linarith [r.2.2]) (by linarith [r.2.1]) _)) (fun r => by rw [circle_param_zero₂, circle_param_one₂]) (g := g) (by simpa using H)
    ⟨_, hi _ (f2_ball (r := 1 - 0) (by norm_num) (by norm_num) 0)⟩ rfl
  rw [curve_class_eq_one_of_const H' c fun s => by simp [hc]]; group
theorem f2_arc (hB : Base) {I : Type} [Finite I] (u : I) (b : ℂ → I → ℂ) (v : ℂ) (hv : v ≠ 0) (hb : Continuous b)
    (hi : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective (b z) ∧ ∀ i ≠ u, b z u + z * v ≠ b z i)
    {g} (H : Cv (fun s => DoubledPoint u (b (unitCirclePoint₂ s)) (unitCirclePoint₂ s * v)) g) (a : PlaneConfiguration (Option I)) (ha : a.1 = DoubledPoint u (b 1) v) :
    IsClusterTwist {none, some u} (mk a) g := by
  have := continuous_unitCirclePoint
  obtain ⟨η, e0, e1, e2⟩ := exists_uniform_scale_lt_norm_sub (u := u) (v := fun _ => v) (isCompact_closedBall (0 : ℂ) 1) hb.continuousOn continuousOn_const
    fun z hz => (hi z hz).1
  have e0' : (η : ℂ) ≠ 0 := by exact_mod_cast e0.ne'
  obtain ⟨c, g', w, hc, H', hw, rfl⟩ := f2_sq (fun r s => DoubledPoint u (b ((1 - r + r * η : ℝ) * unitCirclePoint₂ s)) ((1 - r + r * η : ℝ) * unitCirclePoint₂ s * v))
    (doubledPoint_cont u (by fun_prop) (by fun_prop)) (fun r s => by
      have p : 0 < 1 - r + r * η := by nlinarith [r.2.1, r.2.2]
      have q := hi _ (f2_ball p.le (by nlinarith [r.2.1, r.2.2]) s)
      exact doubledPoint_injective q.1 (mul_ne_zero (mul_ne_zero (by exact_mod_cast p.ne') (unitCirclePoint_ne_zero₂ _)) hv) q.2)
    (fun r => by rw [circle_param_zero₂, circle_param_one₂]) (g := g) (by simpa using H) a (by simpa [circle_param_zero₂] using ha)
  refine isT_mv' ?_ hw
  obtain ⟨c', g'', w', hc', H'', hw', rfl⟩ := f2_sq (fun r s => DoubledPoint u (b (((1 - r) * η : ℝ) * unitCirclePoint₂ s)) (unitCirclePoint₂ s * (η * v)))
    (doubledPoint_cont u (by fun_prop) (by fun_prop)) (fun r s => by
      have q := f2_ball (r := (1 - r) * η) (by nlinarith [r.2.1, r.2.2]) (by nlinarith [r.2.1, r.2.2]) s
      exact doubledPoint_injective (hi _ q).1 (mul_ne_zero (unitCirclePoint_ne_zero₂ _) (mul_ne_zero e0' hv)) fun i h => add_ne_of_norm_lt_norm_sub (by
        simpa [norm_unitCirclePoint_eq_one₂, abs_of_pos e0] using e2 i h _ q))
    (fun r => by rw [circle_param_zero₂, circle_param_one₂]) (g := g') (by simpa [mul_left_comm, mul_assoc] using H') c (by simpa [circle_param_zero₂] using hc)
  refine isT_mv' (isClusterTwist_doubledPoint hB u ⟨_, (hi 0 (by simp)).1⟩ (η * v) (mul_ne_zero e0' hv) (fun i h => by
    simpa [abs_of_pos e0] using e2 i h 0 (by simp)) c' (by simpa [circle_param_zero₂] using hc') (by simpa using H'')) hw'
theorem cv_profinitePathMap_clc {Y J : Type} [TopologicalSpace Y] {φ : C(Y, M J)} {h : Y → J → ℂ} (r : Rep φ h) (γ : C(unitInterval, Y)) (k : ℝ → J → ℂ)
    (e : ∀ s : unitInterval, h (γ s) = k s) : Cv k (profinitePathMap φ (curveClass₂ γ)) :=
  ⟨φ.comp γ, fun s => (r (γ s)).imp fun _ h => ⟨h.1.trans (e s), h.2⟩, profinitePathMap_clc_eq_clc_comp _ _⟩
theorem k2_holds₂ : K2 := fun L _ K _ ι d f h1 h2 h3 h4 h5 D y a _ j t c η p hl ⟨γ, _, hγ, π, hπ, e, _⟩ => by
  obtain ⟨-, -, -, τ, υ, -, t1, t2, -⟩ := L.th K ι d f h1 h2 h3 h4 h5 D y a
  have hη : η ≠ 0 := norm_pos_iff.1 hl.1
  have bl : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, c + η * z ∈ Metric.closedBall c ‖η‖ := fun z hz => by
    simpa using mul_le_of_le_one_right (norm_nonneg η) (by simpa using hz)
  have n0 : ∀ x : D.S, t - ι x ≠ 0 := fun x => by
    have := (γ 0).2 _ (.inl (.inl ⟨x, rfl⟩))
    rwa [fv_g0_sub, (hγ 0).1] at this
  let T : PuncturedLine (cf ι (Function.Embedding.subtype (· ∈ D.S))) := ⟨t, fun ⟨x, hx⟩ => n0 x (sub_eq_zero.2 hx.symm)⟩
  have n1 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, c + η * z ∉ Set.range (τ T).1 := fun z hz ⟨g, hg⟩ => by
    have := hl.2.2 _ (.inl (.inr ⟨g, rfl⟩)) (fun h => by simpa [ClosedPlaneData.g1, ClosedPlaneData.g2] using congrArg Prod.fst h) _ (bl z hz)
    rw [fv_g1_sub] at this
    exact this (sub_eq_zero.2 (hg.symm.trans (t1 T g)))
  have hc := hl.2.1
  rw [fv_g2_sub] at hc
  have m0 : curveClass₂ γ ∈ ProfiniteFundamentalGroup (γ 0) := clc_mem_profiniteFundamentalGroup γ rfl (Subtype.ext (by rw [(hγ 1).1, (hγ 0).1]; simp [circle_param_zero₂, circle_param_one₂]))
  have r0 : profinitePathMap a.f0 (curveClass₂ γ) = 1 := by
    obtain ⟨b, hb, -⟩ := a.rep.1 (γ 0)
    refine curve_class_eq_one_of_const (cv_profinitePathMap_clc a.rep.1 γ (fun _ => b.1) fun s => ?_) b fun _ => rfl
    rw [hb]; ext (_ | i) <;> simp [fv, ClosedPlaneData.g0, (hγ _).1]
  have r1 : profinitePathMap a.f1 (curveClass₂ γ) = 1 := f2_null (fun z o => o.elim (c + η * z) (τ T).1)
    (continuous_pi fun o => by cases o <;> simp only [Option.elim] <;> fun_prop) (fun z hz => elim_inj (τ T) ⟨_, n1 z hz⟩)
    (cv_profinitePathMap_clc a.rep.2.1 γ _ fun s => by ext (_ | i) <;> simp [fv, ClosedPlaneData.g1, (hγ _).1, t1, T])
  have k : ∀ z, (fun i => fv ι (D.g2 i) (t, c + η * z)) =
      DoubledPoint j (fun l : D.Pl => ι l.1.1 * (c + η * z) + l.1.2.eval₂ ι t) (z * ((t - ι j.1.1) * η)) := fun z => by
    ext (_ | i) <;> simp [fv, ClosedPlaneData.g2, DoubledPoint]
    linear_combination hc
  obtain ⟨b, hb, hb'⟩ := a.rep.2.2 (γ 0)
  have r2 := f2_arc L.lib.b j (fun z (l : D.Pl) => ι l.1.1 * (c + η * z) + l.1.2.eval₂ ι t) _
    (mul_ne_zero (n0 ⟨_, (D.sl _ j.2).1⟩) hη) (by fun_prop) (fun z hz => ⟨by
      have := (υ ⟨(T, _), n1 z hz⟩).2
      rwa [funext (t2 _)] at this, fun i hi h => hl.2.2 _ (.inr ⟨i, rfl⟩) (fun e => hi (by
        simpa [ClosedPlaneData.g2, ← Prod.ext_iff] using e)) _ (bl z hz) (by rw [fv_g2_sub]; linear_combination h + hc)⟩)
    (cv_profinitePathMap_clc a.rep.2.2 γ _ fun s => by simp only [(hγ _).1]; exact k _) b (by
      simp only [hb, (hγ _).1]; simpa [circle_param_zero₂] using k 1)
  subst e
  refine ⟨⟨_, pi_mv' m0 hπ, rfl⟩, ?_, ?_, ?_⟩
  · show profinitePathMap a.f0 _ = 1
    simp [r0]
  · show profinitePathMap a.f1 _ = 1
    simp [r1]
  · show IsClusterTwist _ _ (profinitePathMap a.f2 _)
    rw [map_mul, map_mul, map_inv]
    exact isT_mv' (hb' ▸ r2) (P.map _ hπ)
end PadicSections.GrothendieckTeichmullerTheory.X
