import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part02

noncomputable section
open Classical
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.LtL_D1_PtA ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf OnK Fx)
theorem prod_comp_eq_of_injective_of_mapsTo {α β : Type} [CommMonoid β] (S : Finset α) (p : α → α) (hp : Function.Injective p) (hS : ∀ x ∈ S, p x ∈ S) (φ : α → β) : ∏ x ∈ S, φ (p x) = ∏ x ∈ S, φ x := by
  have e : S.image p = S := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hS) (by rw [Finset.card_image_of_injective _ hp])
  conv_rhs => rw [← e]
  rw [Finset.prod_image fun x _ y _ h => hp h]
theorem zpow_mul_mul_inv_pow_eq_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} (h : x ≠ 0) (n : ℕ) (e : ℤ) : x ^ ((n : ℤ) * e) * ((x ^ e)⁻¹) ^ n = 1 := by
  rw [mul_comm (n : ℤ), zpow_mul, zpow_natCast, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ h))]
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
theorem norm_lt_one_of_residue_eq_zero₃ {c : b.O} (h : b.r c = 0) : ‖b.j c.1‖ < 1 := by
  by_contra hn
  have h1 : 1 ≤ ‖b.j c.1‖ := not_lt.1 hn
  have h0 : c.1 ≠ 0 := fun e => by rw [e, map_zero, norm_zero] at h1; linarith
  have hi : c.1⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 (by rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ h1)
  have hm : c * ⟨c.1⁻¹, hi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have := congrArg b.r hm
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this
theorem place_val_push_of_fixed {s : ConstantPreservingAut₃ Ω F} {g : Ω ≃+* Ω} (o : OnK s g) {P : HPlace Ω F} {x : F} {c : Ω} (hx : s.σ x = x) (h : Val P x c) : Val (HPlace.push s P) x (g c) := by
  have hx' : s.σ.symm x = x := (RingEquiv.symm_apply_eq _).2 hx.symm
  have h' : P.1.valuation (x - algebraMap Ω F c) < 1 := h
  have k := (HPlace.push_lt_iff s P (x - algebraMap Ω F (g c)) 1).2 (by
    rw [map_sub, hx', ← o c, RingEquiv.symm_apply_apply]
    simpa only [map_one] using h')
  show (HPlace.push s P).1.valuation (x - algebraMap Ω F (g c)) < 1
  simpa only [map_one] using k
theorem push_mem_disc_of_fixed {w : M.SpecialFibrePlace} {T : Finset F} (hT : ∀ Q, M.PlaceReducesTo₂ Q w ↔ ∀ x ∈ T, ∃ c : b.O, Val Q x c.1 ∧ b.r c = 0) {s : ConstantPreservingAut₃ Ω F} {g : Ω ≃+* Ω} (o : OnK s g)
    (iso : ∀ c, ‖b.j (g c)‖ = ‖b.j c‖) (fx : ∀ z ∈ T, s.σ z = z) {P : HPlace Ω F} (h : M.PlaceReducesTo₂ P w) : M.PlaceReducesTo₂ (HPlace.push s P) w :=
  (hT _).2 fun x m => by
    obtain ⟨c, c1, c2⟩ := (hT P).1 h x m
    have hl : ‖b.j (g c.1)‖ < 1 := by rw [iso]; exact norm_lt_one_of_residue_eq_zero₃ c2
    exact ⟨⟨g c.1, mem_O hl⟩, place_val_push_of_fixed o (fx x m) c1, r_zero hl⟩
theorem exists_val_norm_lt_one_of_isUnif {w : M.SpecialFibrePlace} {a : F} (ha : a ∈ IntegralOverChart b (M.ch w)) (hU : IsUnif w.2 (M.red w.1 a)) {P : HPlace Ω F} (h : M.PlaceReducesTo₂ P w) : ∃ c, Val P a c ∧ ‖b.j c‖ < 1 := by
  obtain ⟨c, c1, c2⟩ := h a ha
  exact ⟨c.1, c1, norm_lt_one_of_residue_eq_zero₃ (PadicSections.V.valueAtPlace_unique c2 (ResidueValueDivisor.isVal_zero_iff_valuation_lt_one.2 hU.1))⟩
theorem exists_constant_norm_on_disc {w : M.SpecialFibrePlace} (hG : M.Gd w) {h : F} (hv : ∀ P : HPlace Ω F, M.PlaceReducesTo₂ P w → P.1.valuation h = 1) : ∃ ρ : ℝ, ∀ P, M.PlaceReducesTo₂ P w → ∃ c ≠ 0, Val P h c ∧ ρ = ‖b.j c‖ := by
  obtain ⟨P0, hP0⟩ := ((hM2 l Ω κ F b M).2.2 w).1
  have h0 : h ≠ 0 := fun e => by have := hv P0 hP0; rw [e, map_zero] at this; exact zero_ne_one this
  obtain ⟨e, he⟩ := (hM1 l Ω κ F b M _ (ch_eq_t_or_eq_t_inv w)).2.1 w.1 h h0
  have e0 : e ≠ 0 := fun z => by rw [z, map_zero, zero_mul, map_zero] at he; exact zero_ne_one he
  set k := algebraMap Ω F e * h with hk
  have ki : k⁻¹ = algebraMap Ω F e⁻¹ * h⁻¹ := by rw [hk, mul_inv, map_inv₀]
  have m1 : ∀ P : HPlace Ω F, M.PlaceReducesTo₂ P w → k ∈ P.1 := fun P p => P.1.mul_mem _ _ (P.2.1 e) ((P.1.valuation_le_one_iff _).1 (hv P p).le)
  have m2 : ∀ P : HPlace Ω F, M.PlaceReducesTo₂ P w → k⁻¹ ∈ P.1 := fun P p => by
    rw [ki]; exact P.1.mul_mem _ _ (P.2.1 e⁻¹) ((P.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hv P p, inv_one]))
  have m3 : ∀ w', M.SameChartValues w w' → k ∈ M.V w'.1 := fun w' q => hG.1 w' q ▸ ((M.V w.1).valuation_le_one_iff _).1 he.le
  have m4 : ∀ w', M.SameChartValues w w' → k⁻¹ ∈ M.V w'.1 := fun w' q => hG.1 w' q ▸ ((M.V w.1).valuation_le_one_iff _).1 (by rw [map_inv₀, he, inv_one])
  obtain ⟨_, -, q1⟩ := ((hM2 l Ω κ F b M).2.2 w).2.2 k m1 m3
  obtain ⟨_, -, q2⟩ := ((hM2 l Ω κ F b M).2.2 w).2.2 k⁻¹ m2 m4
  refine ⟨‖b.j e‖⁻¹, fun P p => ?_⟩
  obtain ⟨c, c1, -⟩ := q1 P p
  obtain ⟨d, d1, -⟩ := q2 P p
  have k0 : k ≠ 0 := mul_ne_zero ((map_ne_zero _).2 e0) h0
  have cd : c.1 * d.1 = 1 := PadicSections.V.valueAtPlace_unique (ResidueValueDivisor.isval_mul c1 d1) (by rw [mul_inv_cancel₀ k0]; simpa using ResidueValueDivisor.isVal_algebraMap P (1 : Ω))
  have n1 : ‖b.j c.1‖ ≤ 1 := (b.ok.2.2.1 _).1 c.2
  have n2 : ‖b.j d.1‖ ≤ 1 := (b.ok.2.2.1 _).1 d.2
  have n3 : ‖b.j c.1‖ * ‖b.j d.1‖ = 1 := by rw [← norm_mul, ← map_mul, cd, map_one, norm_one]
  have n4 : ‖b.j c.1‖ = 1 := le_antisymm n1 (n3.symm.le.trans (mul_le_of_le_one_right (norm_nonneg _) n2))
  have c0 : c.1 ≠ 0 := fun z => by rw [z, map_zero, norm_zero] at n4; exact zero_ne_one n4
  refine ⟨e⁻¹ * c.1, mul_ne_zero (inv_ne_zero e0) c0, ?_, by rw [map_mul, norm_mul, n4, mul_one, map_inv₀, norm_inv]⟩
  have hh : h = algebraMap Ω F e⁻¹ * k := by rw [hk, ← mul_assoc, ← map_mul, inv_mul_cancel₀ e0, map_one, one_mul]
  rw [hh]; exact ResidueValueDivisor.isval_mul (ResidueValueDivisor.isVal_algebraMap P e⁻¹) c1
end ProPGrothendieck.PlaceModelReduction.L
