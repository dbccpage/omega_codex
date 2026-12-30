import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.UniformizationLemmas.Part01

noncomputable section
open Classical UpperHalfPlane
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem Ok_rot_dg_half (θ r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1 / 2) :
    IsAdmissibleTuple (fun _ : Unit => rot θ (dg r)) := by
  refine ⟨fun _ h => ?_, fun i j hij => (hij rfl).elim⟩
  obtain ⟨m, hm⟩ := h 0
  obtain ⟨n, hn⟩ := h 1
  simp only [rot, dg, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hm hn
  have k : ((m ^ 2 + n ^ 2 : ℤ) : ℝ) = 2 * r ^ 2 := by
    push_cast
    rw [← hm, ← hn]
    linear_combination (2 * r ^ 2) * Real.cos_sq_add_sin_sq θ
  have k0 : (0 : ℝ) < ((m ^ 2 + n ^ 2 : ℤ) : ℝ) := by rw [k]; positivity
  have k1 : ((m ^ 2 + n ^ 2 : ℤ) : ℝ) < 1 := by rw [k]; nlinarith
  have a : (0 : ℤ) < m ^ 2 + n ^ 2 := by exact_mod_cast k0
  have b : m ^ 2 + n ^ 2 < (1 : ℤ) := by exact_mod_cast k1
  omega

private theorem rot0 (v : V) : rot (2 * Real.pi * ((0 : unitInterval) : ℝ)) v = v := by
  funext k; fin_cases k <;> simp [rot]

private theorem rot_two_pi_mul_one (v : V) : rot (2 * Real.pi * ((1 : unitInterval) : ℝ)) v = v := by
  funext k; fin_cases k <;> simp [rot]

private theorem ext_unit_point {x y : X Unit} (h : x.1.1 = y.1.1) (h' : x.1.2 () = y.1.2 ()) : x = y :=
  Subtype.ext (Prod.ext h (funext fun _ => h'))

private theorem curveClass_mem_paths₂ {Y : Type} [TopologicalSpace Y] (γ : C(unitInterval, Y)) {x y : Y}
    (h0 : γ 0 = x) (h1 : γ 1 = y) : curveClass₂ γ ∈ P x y := by
  subst h0 h1; exact cls_mem _

theorem uniformizationFirst_holds : uniformizationStatement1 := by
  rintro sq ε h0 h1 w t hw ⟨γ, hγ, rfl⟩
  have g0 : γ 0 = w := ext_unit_point (by rw [(hγ 0).1, hw.1]) (by rw [(hγ 0).2, hw.2, rot0])
  have g1 : γ 1 = w := ext_unit_point (by rw [(hγ 1).1, hw.1]) (by rw [(hγ 1).2, hw.2, rot_two_pi_mul_one])
  refine ⟨mem_Pi.2 (curveClass_mem_paths₂ γ g0 g1), ?_⟩
  let F : C(unitInterval × unitInterval, X Unit) :=
    ⟨fun z => ⟨(I, fun _ => rot (2 * Real.pi * z.1) (dg ((1 - z.2) / 2 + z.2 * ε))),
      Ok_rot_dg_half _ _ (by nlinarith [z.2.2.1, z.2.2.2]) (by nlinarith [z.2.2.1, z.2.2.2])⟩, by
      refine Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun _ =>
        continuous_pi fun k => ?_)) _
      fin_cases k <;> simp [rot, dg] <;> fun_prop⟩
  have F1 : ∀ z, (F z).1.1 = I := fun _ => rfl
  have F2 : ∀ z, (F z).1.2 () = rot (2 * Real.pi * z.1) (dg ((1 - z.2) / 2 + z.2 * ε)) :=
    fun _ => rfl
  let T : C(unitInterval, X Unit) := F.comp ⟨fun s => (s, 1), by fun_prop⟩
  let L : C(unitInterval, X Unit) := F.comp ⟨fun s => (0, s), by fun_prop⟩
  have hT : ∀ s, T s = F (s, 1) := fun _ => rfl
  have hL : ∀ s, L s = F (0, s) := fun _ => rfl
  have hL' : ∀ s, L s = F (1, s) := fun s =>
    ext_unit_point rfl (by rw [hL, F2, F2, rot0, rot_two_pi_mul_one])
  have hb : ∀ s, γ s = F (s, 0) := fun s =>
    ext_unit_point (hγ s).1 (by rw [(hγ s).2, F2]; simp)
  have k := sq _ F γ L T L fun s => ⟨hb s, hT s, hL s, hL' s⟩
  refine ⟨F (0, 1), curveClass₂ T, curveClass₂ L, ⟨rfl, by rw [F2, rot0]; simp⟩,
    ⟨T, fun s => ⟨rfl, by rw [hT, F2]; simp⟩, rfl⟩,
    ⟨L, fun s => ⟨rfl, by rw [hL, F2, rot0]⟩, rfl⟩,
    curveClass_mem_paths₂ L (by rw [hL, ← hb, g0]) rfl,
    mem_Pi.2 (curveClass_mem_paths₂ T rfl (by rw [hT, ← hL', hL])), ?_⟩
  rw [← k, mul_inv_cancel_right]

end PadicSections.GrothendieckTeichmullerTheory.R
