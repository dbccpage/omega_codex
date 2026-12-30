import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part16

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

section
variable {I : Type} (A : Set I) (b : PlaneConfiguration I) (c : ℂ) (h : I → ℂ[X])

def PolynomialConfMap {S : Set ℂ} (hS : ∀ z ∉ S, Function.Injective fun i => (h i).eval z) :
    C(Lf S, PlaneConfiguration I) :=
  ⟨fun z => ⟨fun i => (h i).eval z.1, hS z.1 z.2⟩,
    (continuous_pi fun i => (h i).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem exists_circle_loop_avoiding_collisions (hA : ∀ i ∈ A, h i = C c + C (b.1 i - c) * X)
    (hN : ∀ i ∉ A, h i = C (b.1 i)) (ρ : ℝ) (hρ : 0 < ρ)
    (H : ∀ i ∈ A, ∀ j ∉ A, ‖b.1 i - c‖ * ρ < ‖b.1 j - c‖) :
    ∃ (z : Lf ({0} ∪ {z | ¬ Function.Injective fun i => (h i).eval z})) (γ : Path z z),
      z.1 = ρ ∧ Circ 0 γ := by
  have hn : ‖(ρ : ℂ)‖ = ρ := by simp [abs_of_pos hρ]
  have key : ∀ s ∈ ({0} ∪ {z | ¬ Function.Injective fun i => (h i).eval z} : Set ℂ),
      s ≠ 0 → ρ < ‖s‖ := by
    rintro s (hs | hs) h0
    · exact absurd hs h0
    · exact lt_norm_of_not_injective_eval A b c h hA hN ρ H s hs h0
  have hne : ∀ s ∈ ({0} ∪ {z | ¬ Function.Injective fun i => (h i).eval z} : Set ℂ),
      ‖s‖ ≠ ρ := by
    intro s hs
    by_cases h0 : s = 0
    · rw [h0, norm_zero]; exact hρ.ne
    · exact (key s hs h0).ne'
  let z : Lf ({0} ∪ {z | ¬ Function.Injective fun i => (h i).eval z}) :=
    ⟨(ρ : ℂ), fun hm => hne _ hm hn⟩
  refine ⟨z, CircleLoopThrough z (fun s hs => by rw [show z.1 = (ρ : ℂ) from rfl, hn]; exact hne s hs),
    rfl, Or.inl rfl, fun s hs h0 => ?_, fun u => ?_⟩
  · rw [sub_zero, sub_zero, show z.1 = (ρ : ℂ) from rfl, hn]; exact key s hs h0
  · rw [circleLoopThrough_val]; ring
end

theorem turnIsCircleImage_holds : TurnIsCircleImage := by
  intro I _ A b c h hb hA hN S hS
  subst hS
  have hev : ∀ i ∈ A, ∀ z, (h i).eval z = c + (b.1 i - c) * z := fun i hi z => by
    rw [hA i hi]; simp
  have hev' : ∀ i ∉ A, ∀ z, (h i).eval z = b.1 i := fun i hi z => by rw [hN i hi]; simp
  have hinj : ∀ z ∉ ({0} ∪ {z | ¬ Function.Injective fun i => (h i).eval z} : Set ℂ),
      Function.Injective fun i => (h i).eval z := fun z hz => by
    by_contra hn; exact hz (Or.inr hn)
  refine ⟨finite_collision_parameters A b c h hb hA hN, PolynomialConfMap h hinj, fun z i => rfl, ?_, ?_⟩
  · have := Fintype.ofFinite I
    set M : ℝ := 1 + ∑ i, ‖b.1 i - c‖ with hMdef
    have hM : ∀ i, ‖b.1 i - c‖ < M := fun i => by
      have := Finset.single_le_sum (f := fun j => ‖b.1 j - c‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ i)
      linarith
    have hevt : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ε ∈ Set.Ioi 0 ∧ ∀ j, j ∉ A → M * ε < ‖b.1 j - c‖ := by
      refine eventually_mem_nhdsWithin.and ?_
      rw [Filter.eventually_all]
      intro j
      by_cases hj : j ∈ A
      · exact Filter.Eventually.of_forall fun _ hj' => absurd hj hj'
      · have hp : 0 < ‖b.1 j - c‖ := norm_pos_iff.2 (sub_ne_zero.2 (hb j hj))
        have ht : Filter.Tendsto (fun ε : ℝ => M * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          ((continuous_const.mul continuous_id : Continuous fun ε : ℝ => M * ε).tendsto' 0 0
            (by simp)).mono_left nhdsWithin_le_nhds
        exact (ht.eventually (gt_mem_nhds hp)).mono fun _ hx _ => hx
    obtain ⟨ε, hε, hεj⟩ := hevt.exists
    have hε' : (0 : ℝ) < ε := hε
    obtain ⟨z, γ, hz, hc⟩ := exists_circle_loop_avoiding_collisions A b c h hA hN ε hε' (fun i _ j hj =>
      lt_trans (mul_lt_mul_of_pos_right (hM i) hε') (hεj j hj))
    refine ⟨z, γ, hc, c, M * ε, fun i hi => ?_, fun i hi => ?_, fun s => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · show ‖(h i).eval z.1 - c‖ < M * ε
      rw [hev i hi, hz, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hε']
      exact mul_lt_mul_of_pos_right (hM i) hε'
    · show M * ε < ‖(h i).eval z.1 - c‖
      rw [hev' i hi]; exact hεj i hi
    · show (h i).eval (γ s).1 = c + _ * ((h i).eval z.1 - c)
      rw [hc.2.2 s, hev i hi, hev i hi]; unfold ex; ring
    · show (h i).eval (γ s).1 = (h i).eval z.1
      rw [hev' i hi, hev' i hi]
  · intro r hin hout
    obtain ⟨z, γ, hz, hc⟩ := exists_circle_loop_avoiding_collisions A b c h hA hN 1 one_pos (fun i hi j hj => by
      rw [mul_one]; exact lt_trans (hin i hi) (hout j hj))
    exact ⟨z, γ, by rw [hz]; simp, hc⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
