import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.IntegralDomain.SlitPlane

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.FunctionRingIntegralDomain
open Filter Topology

variable {G : Type} [Group G] {m : ℕ} {a : Fin m → ℂ} {g : Fin m → G} {f : ℂ → G → ℂ}

theorem row_analyticOnNhd_planeMinusHalfLines (hf : Row a g f) (x : G) : AnalyticOnNhd ℂ (fun u : ℂ => f u x) (PlaneMinusHalfLines a) := fun u hu => by
  have h := hf.1 u (notMem_range_of_mem_planeMinusHalfLines hu) x
  rw [jump_eq_one_of_notMem_halfLines g fun i hi => hu i ⟨hi.1, hi.2.le⟩] at h
  simpa only [one_mul, ite_self] using h

theorem glue_zero {F H : ℂ → ℂ} {u0 : ℂ} (hF : AnalyticAt ℂ F u0) {d : ℝ} (hd : d ≠ 0)
    (e : ∀ u : ℂ, 0 < (u.re - u0.re) * d → F u = H u) (h : ∀ u ∈ PlaneMinusHalfLines a, H u = 0) : ∀ᶠ u in 𝓝 u0, F u = 0 := by
  refine side hF hd ?_
  filter_upwards [eventually_mem_planeMinusHalfLines a u0] with u hu hp
  rw [e u hp]
  refine h u (hu fun e' => ?_)
  rw [e'] at hp
  simp at hp

theorem row_jump (ha : Function.Injective fun i : Fin m => (a i).re) (hf : Row a g f) (i : Fin m) (x : G) :
    (∀ u ∈ PlaneMinusHalfLines a, f u x = 0) ↔ ∀ u ∈ PlaneMinusHalfLines a, f u (g i * x) = 0 := by
  set u0 : ℂ := ⟨(a i).re, (a i).im - 1⟩ with hu0
  have h1 : u0.re = (a i).re := rfl
  have h2 : u0.im < (a i).im := sub_one_lt _
  have hn : u0 ∉ Set.range a := by
    rintro ⟨j, hj⟩
    have e : j = i := ha (show (a j).re = (a i).re by rw [hj])
    rw [← hj, e] at h2
    exact lt_irrefl _ h2
  have h := hf.1 u0 hn x
  rw [jump_eq_of_mem_halfLine ha g h1 h2] at h
  have el : ∀ u : ℂ, 0 < (u.re - u0.re) * (-1) → (if u.re ≤ u0.re then f u x else f u (g i * x)) = f u x :=
    fun u hu => if_pos (by linarith)
  have er : ∀ u : ℂ, 0 < (u.re - u0.re) * 1 → (if u.re ≤ u0.re then f u x else f u (g i * x)) = f u (g i * x) :=
    fun u hu => if_neg (not_le.2 (by linarith))
  exact ⟨fun z => spread a one_ne_zero (glue_zero h (by norm_num) el z) (row_analyticOnNhd_planeMinusHalfLines hf _) er,
    fun z => spread a (by norm_num) (glue_zero h one_ne_zero er z) (row_analyticOnNhd_planeMinusHalfLines hf _) el⟩

theorem row_zero (ha : Function.Injective fun i : Fin m => (a i).re) (hg : Subgroup.closure (Set.range g) = ⊤)
    (hf : Row a g f) (h0 : ∀ u ∈ PlaneMinusHalfLines a, f u 1 = 0) : ∀ u : ℂ, u ∉ Set.range a → ∀ x : G, f u x = 0 := by
  have key : ∀ y : G, y ∈ Subgroup.closure (Set.range g) →
      ∀ x : G, (∀ u ∈ PlaneMinusHalfLines a, f u x = 0) ↔ ∀ u ∈ PlaneMinusHalfLines a, f u (y * x) = 0 := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact row_jump ha hf i
    | one => intro x; rw [one_mul]
    | mul y z _ _ hy hz => intro x; rw [mul_assoc]; exact (hz x).trans (hy _)
    | inv y _ hy =>
      intro x
      have h := hy (y⁻¹ * x)
      rw [mul_inv_cancel_left] at h
      exact h.symm
  intro u hu x
  have hx : ∀ v ∈ PlaneMinusHalfLines a, f v x = 0 := by
    have h := (key x (hg ▸ Subgroup.mem_top x) 1).1 h0
    rwa [mul_one] at h
  have el : ∀ v : ℂ, 0 < (v.re - u.re) * (-1) → (if v.re ≤ u.re then f v x else f v (jmp a g u * x)) = f v x :=
    fun v hv => if_pos (by linarith)
  have h := (glue_zero (hf.1 u hu x) (by norm_num) el hx).self_of_nhds
  rwa [if_pos le_rfl] at h

theorem riemannExistence_integralDomain_holds : Dom_Cut := by
  intro G _ _ m a g f f' ha hg hf hf' h
  exact (AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (row_analyticOnNhd_planeMinusHalfLines hf 1) (row_analyticOnNhd_planeMinusHalfLines hf' 1)
    (fun u hu => h u (notMem_range_of_mem_planeMinusHalfLines hu) 1) (isPreconnected_planeMinusHalfLines a)).imp (row_zero ha.injective hg hf) (row_zero ha.injective hg hf')

end AbsoluteGrothendieck.RiemannExistenceFunctionRing.FunctionRingIntegralDomain
