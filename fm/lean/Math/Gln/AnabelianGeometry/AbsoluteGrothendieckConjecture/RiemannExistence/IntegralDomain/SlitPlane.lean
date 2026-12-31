import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Basic

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.FunctionRingIntegralDomain
open Filter Topology

def PlaneMinusHalfLines {m : ℕ} (a : Fin m → ℂ) : Set ℂ := {u : ℂ | ∀ i : Fin m, ¬ (u.re = (a i).re ∧ u.im ≤ (a i).im)}

theorem isPreconnected_planeMinusHalfLines {m : ℕ} (a : Fin m → ℂ) : IsPreconnected (PlaneMinusHalfLines a) := by
  obtain ⟨T, hT⟩ := (Set.finite_range fun i : Fin m => (a i).im).bddAbove
  have hH : IsPreconnected {z : ℂ | T < z.im} := (convex_halfSpace_im_gt T).isPreconnected
  refine isPreconnected_of_forall (⟨0, T + 1⟩ : ℂ) fun y hy => ?_
  have hc : Continuous fun s : ℝ => y + (s : ℂ) * Complex.I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine ⟨{z : ℂ | T < z.im} ∪ (fun s : ℝ => y + (s : ℂ) * Complex.I) '' Set.Ici 0, ?_, Or.inl ?_, Or.inr ?_, ?_⟩
  · rintro z (hz | ⟨s, hs, rfl⟩) i ⟨h1, h2⟩
    · have h3 : (a i).im ≤ T := hT ⟨i, rfl⟩
      have h4 : T < z.im := hz
      linarith
    · have h0 : (0 : ℝ) ≤ s := hs
      refine hy i ⟨by simpa using h1, ?_⟩
      have h5 : y.im + s ≤ (a i).im := by simpa using h2
      linarith
  · show T < T + 1
    linarith
  · exact ⟨0, Set.mem_Ici.2 le_rfl, by simp⟩
  · refine IsPreconnected.union (y + ((|T - y.im| + 1 : ℝ) : ℂ) * Complex.I) ?_
      ⟨|T - y.im| + 1, Set.mem_Ici.2 (by positivity), rfl⟩ hH (isPreconnected_Ici.image _ hc.continuousOn)
    show T < (y + ((|T - y.im| + 1 : ℝ) : ℂ) * Complex.I).im
    have h6 := le_abs_self (T - y.im)
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re]
    linarith

theorem eventually_mem_planeMinusHalfLines {m : ℕ} (a : Fin m → ℂ) (u0 : ℂ) : ∀ᶠ u in 𝓝 u0, u.re ≠ u0.re → u ∈ PlaneMinusHalfLines a := by
  have h : ∀ j : Fin m, ∀ᶠ u : ℂ in 𝓝 u0, (a j).re ≠ u0.re → u.re ≠ (a j).re := fun j => by
    by_cases hj : (a j).re = u0.re
    · exact Eventually.of_forall fun u h => absurd hj h
    · exact ((Complex.continuous_re.continuousAt (x := u0)).eventually_ne (Ne.symm hj)).mono fun u h _ => h
  filter_upwards [eventually_all.2 h] with u hu hne j hj
  by_cases e : (a j).re = u0.re
  · exact hne (hj.1.trans e)
  · exact hu j e hj.1

theorem notMem_range_of_mem_planeMinusHalfLines {m : ℕ} {a : Fin m → ℂ} {u : ℂ} (h : u ∈ PlaneMinusHalfLines a) : u ∉ Set.range a := by
  rintro ⟨i, rfl⟩
  exact h i ⟨rfl, le_rfl⟩

theorem tend (u0 : ℂ) (d : ℝ) : Tendsto (fun t : ℝ => u0 + ((t * d : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 u0) := by
  have hc : Continuous fun t : ℝ => u0 + ((t * d : ℝ) : ℂ) :=
    continuous_const.add (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))
  exact (hc.tendsto' 0 u0 (by simp)).mono_left nhdsWithin_le_nhds

theorem tend_pos (u0 : ℂ) {d t : ℝ} (hd : d ≠ 0) (ht : 0 < t) : 0 < ((u0 + ((t * d : ℝ) : ℂ)).re - u0.re) * d := by
  have h := mul_pos ht (mul_self_pos.2 hd)
  simp only [Complex.add_re, Complex.ofReal_re]
  nlinarith

theorem side {F : ℂ → ℂ} {u0 : ℂ} (hF : AnalyticAt ℂ F u0) {d : ℝ} (hd : d ≠ 0)
    (h : ∀ᶠ u in 𝓝 u0, 0 < (u.re - u0.re) * d → F u = 0) : ∀ᶠ u in 𝓝 u0, F u = 0 := by
  refine hF.eventually_eq_zero_or_eventually_ne_zero.resolve_right fun h1 => ?_
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨t, ⟨h2, h3⟩, ht⟩ := (((tend u0 d).eventually (h.and h1)).and self_mem_nhdsWithin).exists
  have hp := tend_pos u0 hd (show 0 < t from ht)
  refine h3 (fun e => ?_) (h2 hp)
  rw [Set.mem_singleton_iff.1 e] at hp
  simp at hp

theorem spread {m : ℕ} (a : Fin m → ℂ) {F H : ℂ → ℂ} {u0 : ℂ} {d : ℝ} (hd : d ≠ 0) (hF : ∀ᶠ u in 𝓝 u0, F u = 0)
    (hH : AnalyticOnNhd ℂ H (PlaneMinusHalfLines a)) (e : ∀ u : ℂ, 0 < (u.re - u0.re) * d → F u = H u) : ∀ u ∈ PlaneMinusHalfLines a, H u = 0 := by
  obtain ⟨t, ⟨h2, h3⟩, ht⟩ :=
    (((tend u0 d).eventually (hF.eventually_nhds.and (eventually_mem_planeMinusHalfLines a u0))).and self_mem_nhdsWithin).exists
  have hp := tend_pos u0 hd (show 0 < t from ht)
  have hc : Continuous fun y : ℂ => (y.re - u0.re) * d :=
    (Complex.continuous_re.sub continuous_const).mul continuous_const
  have hz : u0 + ((t * d : ℝ) : ℂ) ∈ PlaneMinusHalfLines a := h3 fun e => by
    rw [e] at hp
    simp at hp
  refine hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_planeMinusHalfLines a) hz ?_
  filter_upwards [h2, (hc.tendsto _).eventually (lt_mem_nhds hp)] with y h4 h5
  rw [← e y h5]
  exact h4

end AbsoluteGrothendieck.RiemannExistenceFunctionRing.FunctionRingIntegralDomain
