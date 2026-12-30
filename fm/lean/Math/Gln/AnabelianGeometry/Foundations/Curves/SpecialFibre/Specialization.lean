import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.ReductionKernel
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ValuationChartEvaluation
open ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem red_chart_ne_algebraMap {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (i : Fin M.n) (c : κ) : M.red i u ≠ algebraMap κ (M.Fb i) c := by
  rcases hu with rfl | rfl
  · exact reduction_parameter_ne_algebraMap M i c
  · rw [red_t_inv M]
    intro h
    by_cases hc : c = 0
    · rw [hc, map_zero, inv_eq_zero] at h
      have := red_tt M i; rw [h, zero_mul] at this; exact zero_ne_one this
    · apply reduction_parameter_ne_algebraMap M i c⁻¹
      rw [map_inv₀, ← h, inv_inv]
theorem unit_inv {e : b.O} (h : IsUnit e) : e.1 ≠ 0 ∧ e.1⁻¹ ∈ b.O := by
  obtain ⟨v, hv⟩ := h
  have h1 : ((v : b.O) * ((v⁻¹ : b.Oˣ) : b.O)).1 = 1 := by rw [Units.mul_inv]; rfl
  rw [hv] at h1
  change e.1 * _ = 1 at h1
  have he : e.1 ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨he, ?_⟩
  rw [← eq_inv_of_mul_eq_one_right h1]; exact ((v⁻¹ : b.Oˣ) : b.O).2
theorem w_of_psi (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (ψ : IntegralClosureSubalgebra.I b u →+* κ)
    (hψ : ∀ c, ψ (cst u c) = b.r c) (hk : ∀ x, (∀ i, rh M hM1 hu i x = 0) → ψ x = 0) :
    ∃ w : M.SpecialFibrePlace, M.red w.1 u ∈ w.2.1 ∧ ∀ x : IntegralClosureSubalgebra.I b u, Val w.2 (M.red w.1 x.1) (ψ x) := by
  obtain ⟨i, hi⟩ := part_ex M hM1 hu ψ hk
  obtain ⟨W, hW1, hW2⟩ := pt_core M hM1 hu ψ i hi
  have hκ : ∀ c : κ, algebraMap κ (M.Fb i) c ∈ W := fun c => by
    obtain ⟨e, rfl⟩ := b.ok.2.1 c
    rw [← rh_cst_eq_algebraMap M hM1 hu i e]; exact hW1 _
  obtain ⟨c0, hc0⟩ := b.ok.2.1 (ψ ⟨u, IntegralClosureSubalgebra.mem_u u⟩)
  set x0 : IntegralClosureSubalgebra.I b u := ⟨u, IntegralClosureSubalgebra.mem_u u⟩ - cst u c0
  have hx0 : ψ x0 = 0 := by rw [map_sub, hψ, hc0, sub_self]
  have hne : rh M hM1 hu i x0 ≠ 0 := by
    rw [map_sub, rh_cst_eq_algebraMap, rh_eq_red, sub_ne_zero]; exact red_chart_ne_algebraMap M hu i _
  have hWt : W ≠ ⊤ := by
    intro h
    rcases (W.mem_nonunits_iff_or).1 (hW2 x0 hx0) with h0 | h1
    · exact hne h0
    · exact h1 (by rw [h]; exact ValuationSubring.mem_top _)
  refine ⟨⟨i, ⟨W, hκ, hWt⟩⟩, hW1 ⟨u, IntegralClosureSubalgebra.mem_u u⟩, fun x => ?_⟩
  obtain ⟨c, hc⟩ := b.ok.2.1 (ψ x)
  have hy : ψ (x - cst u c) = 0 := by rw [map_sub, hψ, hc, sub_self]
  have := (W.mem_nonunits_iff).1 (hW2 _ hy)
  rw [map_sub, rh_cst_eq_algebraMap, rh_eq_red] at this
  show W.valuation (M.red i x.1 - algebraMap κ (M.Fb i) (ψ x)) < 1
  rw [← hc]; exact this
theorem cl2 (hM1 : M1) (Q : HPlace Ω F) : ∃ w, M.PlaceReducesTo₂ Q w := by
  by_cases ht : M.t ∈ cQ M Q
  · obtain ⟨w, hwu, hw⟩ := w_of_psi M hM1 (Or.inl rfl) (b.r.comp (rho M Q ht))
      (fun c => by rw [RingHom.comp_apply, rho_cst]) (fun x hx => hkQ M hM1 (Or.inl rfl) Q ht x hx)
    refine ⟨w, fun a ha => ?_⟩
    rw [ch_eq_t_of_red_mem M hwu] at ha
    exact ⟨rho M Q ht ⟨a, ha⟩, rho_spec M Q ht ⟨a, ha⟩, hw ⟨a, ha⟩⟩
  · have hti : M.t⁻¹ ∈ cQ M Q := ((cQ M Q).mem_or_inv_mem M.t).resolve_left ht
    obtain ⟨w, hwu, hw⟩ := w_of_psi M hM1 (Or.inr rfl) (b.r.comp (rho M Q hti))
      (fun c => by rw [RingHom.comp_apply, rho_cst]) (fun x hx => hkQ M hM1 (Or.inr rfl) Q hti x hx)
    have hz : b.r (rho M Q hti ⟨M.t⁻¹, IntegralClosureSubalgebra.mem_u _⟩) = 0 := by
      by_contra hne
      have := b.ok.1.2.2
      have := b.ok.1.1
      obtain ⟨he0, hei⟩ := unit_inv (isUnit_of_map_unit b.r _ (isUnit_iff_ne_zero.2 hne))
      have := @cmp_unit Ω F _ _ _ b.ok.1.1 M.ff.1 b.O Q _ _ (rho_spec M Q hti ⟨M.t⁻¹, IntegralClosureSubalgebra.mem_u _⟩) he0 hei
      rw [inv_inv] at this; exact ht this
    have hv := hw ⟨M.t⁻¹, IntegralClosureSubalgebra.mem_u _⟩
    rw [RingHom.comp_apply, hz] at hv
    have hnt : M.red w.1 M.t ∉ w.2.1 := by
      intro hm
      have hi : M.red w.1 M.t⁻¹ ∈ w.2.1 := hwu
      rw [red_t_inv M] at hi hv
      have hne : M.red w.1 M.t ≠ 0 := by
        intro h0'; have := red_tt M w.1; rw [h0', zero_mul] at this; exact zero_ne_one this
      have hv' := vunit (inv_mul_cancel₀ hne) hi hm
      unfold Val PadicSections.V.IsValueAtPlace at hv
      rw [map_zero, sub_zero] at hv
      exact (ne_of_lt hv) hv'
    refine ⟨w, fun a ha => ?_⟩
    rw [chart_eq_inv_of_red_not_mem M hnt] at ha
    exact ⟨rho M Q hti ⟨a, ha⟩, rho_spec M Q hti ⟨a, ha⟩, hw ⟨a, ha⟩⟩
end M
end ValuationChartEvaluation
end PadicSections.G.LocalCurveModels
