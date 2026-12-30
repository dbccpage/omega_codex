import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.UniformizationLemmas.Part01

noncomputable section
open Classical UpperHalfPlane Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem cm_rot (r θ : ℝ) (v : V) :
    cm (Complex.exp (θ * Complex.I) * r) v = r • rot θ v := by
  funext k
  fin_cases k <;>
    simp [cm, zz, rot, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring

theorem uniformizationThirdPartTwo_holds : uniformizationThirdPartTwo := by
  intro sq bu e K _ ρ u φ hφ
  let U : C(unitInterval × unitInterval, PlaneConfiguration K) :=
    ⟨fun z => ⟨fun i => Complex.exp ((2 * Real.pi * z.1 : ℝ) * Complex.I) * (u z.2).1 i,
      fun i j h => (u z.2).2 (mul_left_cancel₀ (Complex.exp_ne_zero _) h)⟩, by
      refine Continuous.subtype_mk (continuous_pi fun i => Continuous.mul (by fun_prop) ?_) _
      exact (continuous_apply i).comp (continuous_subtype_val.comp (u.continuous.comp continuous_snd))⟩
  filter_upwards [bu e K _ U] with ε hε
  obtain ⟨a, -, ha, -⟩ := hε
  rintro γ _ hγ ⟨τ, hτ, rfl⟩
  have h1 : profinitePathMap φ (curveClass₂ τ) = curveClass₂ (φ.comp τ) := by
    rw [curveClass₂, gmap_cls_eq_cls_map]; exact cls_congr _ _ fun _ => rfl
  have hb : ∀ s s', (u s').1 = (cf q0 ρ).1 → φ.comp τ s = a (s, s') := by
    intro s s' h
    refine Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
    · rw [(ha _).1, ContinuousMap.comp_apply, (hφ _).1, (hτ s).1]
    · rw [(ha _).2, ContinuousMap.comp_apply, (hφ _).2, (hτ s).2, ← cm_rot]
      change _ = v0 + cm (_ * (u s').1 i) _
      rw [h]; simp [cf]
  have hl : ∀ (s' s : unitInterval), Complex.exp ((2 * Real.pi * s' : ℝ) * Complex.I) = 1 →
      γ s = a (s', s) := by
    intro s' s h
    refine Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
    · rw [(ha _).1, (hγ s).1]
    · rw [(ha _).2, (hγ s).2]
      change _ = v0 + cm (_ * (u s).1 i) _
      rw [h, one_mul]
  rw [h1]
  exact (sq _ a (φ.comp τ) γ (φ.comp τ) γ fun s =>
    ⟨hb s 0 (by rw [u.source]), hb s 1 (by rw [u.target]), hl 0 s (by simp),
      hl 1 s (by simp [Complex.exp_two_pi_mul_I])⟩).symm

end PadicSections.GrothendieckTeichmullerTheory.R
