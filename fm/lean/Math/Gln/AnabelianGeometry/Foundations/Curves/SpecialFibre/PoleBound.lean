import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.SpecializationUnique
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ValuationChartEvaluation
open ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem place_at (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (ψ : IntegralClosureSubalgebra.I b u →+* κ)
    (hψ : ∀ c, ψ (cst u c) = b.r c) (i : Fin M.n) (hi : ∀ x, rh M hM1 hu i x = 0 → ψ x = 0) :
    ∃ W : HPlace κ (M.Fb i), M.red i u ∈ W.1 ∧ ∀ x : IntegralClosureSubalgebra.I b u, Val W (M.red i x.1) (ψ x) := by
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
  refine ⟨⟨W, hκ, hWt⟩, hW1 ⟨u, IntegralClosureSubalgebra.mem_u u⟩, fun x => ?_⟩
  obtain ⟨c, hc⟩ := b.ok.2.1 (ψ x)
  have hy : ψ (x - cst u c) = 0 := by rw [map_sub, hψ, hc, sub_self]
  have := (W.mem_nonunits_iff).1 (hW2 _ hy)
  rw [map_sub, rh_cst_eq_algebraMap, rh_eq_red] at this
  show W.valuation (M.red i x.1 - algebraMap κ (M.Fb i) (ψ x)) < 1
  rw [← hc]; exact this
theorem bad_eps (hM1 : M1) (w : M.SpecialFibrePlace) (i : Fin M.n) (hi : ∀ w', M.SameChartValues w w' → w'.1 ≠ i) :
    ∃ x : IntegralClosureSubalgebra.I b (M.ch w), rh M hM1 (chart_eq_parameter_or_inv M w) i x = 0 ∧ specialFibrePointHom M hM1 w x ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨W, -, hW⟩ := place_at M hM1 (chart_eq_parameter_or_inv M w) (specialFibrePointHom M hM1 w) (specialFibrePointHom_const M hM1 w) i hc
  exact hi ⟨i, W⟩ (fun a ha => ⟨specialFibrePointHom M hM1 w ⟨a, ha⟩, val_red_specialFibrePointHom M hM1 w ⟨a, ha⟩, hW ⟨a, ha⟩⟩) rfl
theorem arch (hM1 : M1) (i : Fin M.n) {ε a : F} (hε : (M.V i).valuation ε < 1) (hε0 : ε ≠ 0) (ha : a ≠ 0) :
    ∃ K : ℕ, (M.V i).valuation (ε ^ K * a) ≤ 1 := by
  have hM := hM1 l Ω κ F b M M.t (Or.inl rfl)
  obtain ⟨c, hc⟩ := hM.2.1 i ε hε0
  obtain ⟨c', hc'⟩ := hM.2.1 i a ha
  have hc0 : c ≠ 0 := fun h => by rw [h, map_zero, zero_mul, map_zero] at hc; exact zero_ne_one hc
  have hc'0 : c' ≠ 0 := fun h => by rw [h, map_zero, zero_mul, map_zero] at hc'; exact zero_ne_one hc'
  have hcO : c ∉ b.O := by
    intro hcm
    have h1 : (M.V i).valuation (algebraMap Ω F c) ≤ 1 :=
      ((M.V i).valuation_le_one_iff _).2 (((IntegralClosureSubalgebra.gs M i).1 c).2 hcm)
    rw [map_mul] at hc
    have : (M.V i).valuation (algebraMap Ω F c) * (M.V i).valuation ε < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' h1) hε
    rw [hc] at this; exact lt_irrefl _ this
  have hn1 : 1 < ‖b.j c‖ := by
    by_contra h; exact hcO ((b.ok.2.2.1 c).2 (not_lt.1 h))
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (‖b.j c'‖⁻¹) hn1
  refine ⟨K, ?_⟩
  set d := (c ^ K * c')⁻¹
  have hpos : 0 < ‖b.j c'‖ := norm_pos_iff.2 ((map_ne_zero (b.j)).2 hc'0)
  have hd : d ∈ b.O := by
    refine (b.ok.2.2.1 d).2 ?_
    rw [map_inv₀, norm_inv, map_mul, norm_mul, map_pow, norm_pow]
    apply inv_le_one_of_one_le₀
    have := (inv_lt_iff_one_lt_mul₀ hpos).1 hK
    exact le_of_lt this
  have hdc : d * c ^ K * c' = 1 := by
    rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ hc0) hc'0)]
  have he : ε ^ K * a = algebraMap Ω F d * (algebraMap Ω F c * ε) ^ K * (algebraMap Ω F c' * a) := by
    have : algebraMap Ω F d * (algebraMap Ω F c * ε) ^ K * (algebraMap Ω F c' * a) =
        algebraMap Ω F (d * c ^ K * c') * (ε ^ K * a) := by rw [map_mul, map_mul, map_pow]; ring
    rw [this, hdc, map_one, one_mul]
  rw [he, map_mul, map_mul, map_pow, hc, hc', one_pow, mul_one, mul_one]
  exact ((M.V i).valuation_le_one_iff _).2 (((IntegralClosureSubalgebra.gs M i).1 d).2 hd)
theorem pole_f (hM1 : M1) (w : M.SpecialFibrePlace) {a : F} (H1 : ∀ Q, M.PlaceReducesTo₂ Q w → a ∈ Q.1) (P : HPlace Ω F)
    (huP : M.ch w ∈ P.1) (haP : a ∉ P.1) : ∃ f : IntegralClosureSubalgebra.I b (M.ch w), Val P f.1 0 ∧ specialFibrePointHom M hM1 w f ≠ 0 := by
  have := b.ok.1.1
  by_cases hP : M.ch w ∈ cQ M P
  · have hx : ∃ x, b.r (rho M P hP x) ≠ specialFibrePointHom M hM1 w x := by
      by_contra hc
      push Not at hc
      exact haP (H1 P (fun a' ha' => ⟨rho M P hP ⟨a', ha'⟩, rho_spec M P hP ⟨a', ha'⟩, by
        rw [hc]; exact val_red_specialFibrePointHom M hM1 w ⟨a', ha'⟩⟩))
    obtain ⟨x, hx⟩ := hx
    refine ⟨x - cst (M.ch w) (rho M P hP x), ?_, ?_⟩
    · have := val_sub (rho_spec M P hP x) (val_alg (W := P) (rho M P hP x).1)
      rw [sub_self] at this; exact this
    · rw [map_sub, specialFibrePointHom_const, sub_ne_zero]; exact fun h => hx h.symm
  · obtain ⟨cP, hcP⟩ := val_ex M.ff.1 P huP
    have hcO : cP ∉ b.O := fun h => hP ⟨huP, cP, h, hcP⟩
    have hci : cP⁻¹ ∈ b.O := (b.O.mem_or_inv_mem cP).resolve_left hcO
    have hc0 : cP ≠ 0 := fun h => hcO (by rw [h]; exact zero_mem _)
    refine ⟨1 - ⟨M.ch w, IntegralClosureSubalgebra.mem_u _⟩ * cst (M.ch w) ⟨cP⁻¹, hci⟩, ?_, ?_⟩
    · have h1 : Val P (1 : F) 1 := by have := val_alg (W := P) (1 : Ω); rwa [map_one] at this
      have h2 := val_mul hcP (val_alg (W := P) cP⁻¹) (P.2.1 _)
      rw [mul_inv_cancel₀ hc0] at h2
      have := val_sub h1 h2
      rw [sub_self] at this; exact this
    · rw [map_sub, map_one, map_mul, specialFibrePointHom_const, r_zero hcO hci, mul_zero, sub_zero]; exact one_ne_zero
theorem pole_K (P : HPlace Ω F) [IsAlgClosed Ω] (hF : IsFunField Ω F) {f a : F} (hf : Val P f 0) (ha : a ≠ 0) :
    ∃ K : ℕ, P.1.valuation (f ^ K * a) ≤ 1 := by
  obtain ⟨m, hm⟩ := ord_bd hF P (inv_ne_zero ha)
  obtain ⟨s, hs⟩ := unif_ex hF P
  refine ⟨m, ?_⟩
  have hf1 : P.1.valuation f < 1 := by
    unfold Val PadicSections.V.IsValueAtPlace at hf; rwa [map_zero, sub_zero] at hf
  have hfs : P.1.valuation f ≤ P.1.valuation s := hs.2 f hf1
  calc P.1.valuation (f ^ m * a) = P.1.valuation f ^ m * P.1.valuation a := by rw [map_mul, map_pow]
    _ ≤ P.1.valuation s ^ m * P.1.valuation a := mul_le_mul_left (pow_le_pow_left₀ zero_le hfs m) _
    _ ≤ P.1.valuation a⁻¹ * P.1.valuation a := mul_le_mul_left (hm s hs) _
    _ = 1 := by rw [map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).2 ha)]
end M
end ValuationChartEvaluation
end PadicSections.G.LocalCurveModels
