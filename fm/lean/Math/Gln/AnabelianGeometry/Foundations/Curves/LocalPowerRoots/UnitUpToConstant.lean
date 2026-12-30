import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LocalPowerRoots.ResidueDegreeBound
import Gln.AnabelianGeometry.Foundations.Statements.Models.ValuationRings
import Gln.AnabelianGeometry.Foundations.Curves.LocalPowerRoots.RamificationIndexBound
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val)

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem mem_place_of_val_one {W : HPlace k L} {a : L} (h : Val W a 1) : a ∈ W.1 := by
  have h1 : a - 1 ∈ W.1 := (W.1.valuation_le_one_iff _).1 (by
    have := h.le; simpa [PadicSections.V.IsValueAtPlace] using this)
  simpa using W.1.add_mem _ _ h1 (W.1.one_mem)

theorem valuation_eq_one_of_val_one {W : HPlace k L} {a : L} (h : Val W a 1) : W.1.valuation a = 1 := by
  have h1 : W.1.valuation (a - 1) < 1 := by simpa [PadicSections.V.IsValueAtPlace] using h
  have : a = 1 + (a - 1) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left, map_one]; rw [map_one]; exact h1

theorem val_one_mul {W : HPlace k L} {a a' : L} (h : Val W a 1) (h' : Val W a' 1) :
    Val W (a * a') 1 := by
  have h1 : W.1.valuation (a - 1) < 1 := by simpa [PadicSections.V.IsValueAtPlace] using h
  have h2 : W.1.valuation (a' - 1) < 1 := by simpa [PadicSections.V.IsValueAtPlace] using h'
  show W.1.valuation (a * a' - algebraMap k L 1) < 1
  rw [map_one, show a * a' - 1 = a * (a' - 1) + (a - 1) by ring]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ h1)
  rw [map_mul, valuation_eq_one_of_val_one h, one_mul]; exact h2

theorem val_one_inv {W : HPlace k L} {a : L} (h : Val W a 1) : Val W a⁻¹ 1 := by
  have h1 : W.1.valuation (a - 1) < 1 := by simpa [PadicSections.V.IsValueAtPlace] using h
  have hv := valuation_eq_one_of_val_one h
  have ha : a ≠ 0 := by intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
  show W.1.valuation (a⁻¹ - algebraMap k L 1) < 1
  rw [map_one, show a⁻¹ - 1 = -(a - 1) * a⁻¹ by field_simp; ring, map_mul, Valuation.map_neg,
    map_inv₀, hv, inv_one, mul_one]
  exact h1

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

def IsUnitOfValueOneAt (w : M.SpecialFibrePlace) (x : F) : Prop :=
  (∀ Q, M.PlaceReducesTo₂ Q w → x ∈ Q.1 ∧ x⁻¹ ∈ Q.1) ∧
    ∀ w', M.SameChartValues w w' → x ∈ M.V w'.1 ∧ x⁻¹ ∈ M.V w'.1 ∧ Val w'.2 (M.red w'.1 x) 1

theorem gaussModel_red_zero₂ (i : Fin M.n) : M.red i 0 = 0 := by
  rw [red_eq_residue_of_mem₂ M (zero_mem _)]; exact map_zero _

variable {M}

theorem isUnitOfValueOneAt_mul {w : M.SpecialFibrePlace} {x y : F} (hx : IsUnitOfValueOneAt M w x) (hy : IsUnitOfValueOneAt M w y) :
    IsUnitOfValueOneAt M w (x * y) := by
  refine ⟨fun Q hQ => ?_, fun w' hw => ?_⟩
  · obtain ⟨a1, a2⟩ := hx.1 Q hQ; obtain ⟨b1, b2⟩ := hy.1 Q hQ
    exact ⟨Q.1.mul_mem _ _ a1 b1, by rw [mul_inv]; exact Q.1.mul_mem _ _ a2 b2⟩
  · obtain ⟨a1, a2, a3⟩ := hx.2 w' hw; obtain ⟨b1, b2, b3⟩ := hy.2 w' hw
    refine ⟨mul_mem a1 b1, by rw [mul_inv]; exact mul_mem a2 b2, ?_⟩
    rw [red_mul_of_mem₃ M a1 b1]; exact val_one_mul a3 b3

theorem isUnitOfValueOneAt_inv {w : M.SpecialFibrePlace} {x : F} (hx : IsUnitOfValueOneAt M w x) : IsUnitOfValueOneAt M w x⁻¹ := by
  refine ⟨fun Q hQ => ?_, fun w' hw => ?_⟩
  · obtain ⟨a1, a2⟩ := hx.1 Q hQ; exact ⟨a2, by rw [inv_inv]; exact a1⟩
  · obtain ⟨a1, a2, a3⟩ := hx.2 w' hw
    refine ⟨a2, by rw [inv_inv]; exact a1, ?_⟩
    have hx0 : x ≠ 0 := by
      intro h0
      have hv := valuation_eq_one_of_val_one a3
      rw [h0, gaussModel_red_zero₂, map_zero] at hv
      simp at hv
    have hred : M.red w'.1 x⁻¹ = (M.red w'.1 x)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← red_mul_of_mem₃ M a1 a2, mul_inv_cancel₀ hx0, gaussModel_red_one₂]
    rw [hred]; exact val_one_inv a3

theorem isUnitOfValueOneAt_one (w : M.SpecialFibrePlace) : IsUnitOfValueOneAt M w 1 := by
  refine ⟨fun Q _ => ⟨Q.1.one_mem, by rw [inv_one]; exact Q.1.one_mem⟩, fun w' _ => ?_⟩
  refine ⟨one_mem _, by rw [inv_one]; exact one_mem _, ?_⟩
  rw [gaussModel_red_one₂]; show w'.2.1.valuation (1 - algebraMap κ _ 1) < 1; simp

theorem isUnitOfValueOneAt_pow {w : M.SpecialFibrePlace} {x : F} (hx : IsUnitOfValueOneAt M w x) (n : ℕ) :
    IsUnitOfValueOneAt M w (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitOfValueOneAt_one w
  | succ n ih => rw [pow_succ]; exact isUnitOfValueOneAt_mul ih hx

theorem isUnitOfValueOneAt_zpow {w : M.SpecialFibrePlace} {x : F} (hx : IsUnitOfValueOneAt M w x) (n : ℤ) :
    IsUnitOfValueOneAt M w (x ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast]; exact isUnitOfValueOneAt_pow hx k
  · rw [zpow_neg, zpow_natCast]; exact isUnitOfValueOneAt_inv (isUnitOfValueOneAt_pow hx k)

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}

theorem zpow_mul_zpow_pow_div_eq_of_bezout {f h0 : F} (hf : f ≠ 0) {N p : ℕ} {a c : ℤ} (hac : a * N + c * p = 1) :
    (h0 ^ a * f ^ c) ^ p / f = (f ^ N / h0 ^ p) ^ (-a) := by
  calc (h0 ^ a * f ^ c) ^ p / f = h0 ^ (a * p) * f ^ (c * p - 1) := by
        rw [zpow_sub_one₀ hf, mul_pow, ← zpow_natCast (h0 ^ a), ← zpow_natCast (f ^ c), ← zpow_mul,
          ← zpow_mul, div_eq_mul_inv, mul_assoc]
    _ = h0 ^ (a * p) * f ^ (-(a * N)) := by rw [show c * (p : ℤ) - 1 = -(a * N) by linarith]
    _ = (f ^ N / h0 ^ p) ^ (-a) := by
        rw [div_zpow, ← zpow_natCast f N, ← zpow_natCast h0 p, ← zpow_mul, ← zpow_mul,
          div_eq_mul_inv, ← zpow_neg, mul_comm]
        congr 2 <;> ring

theorem exists_local_root_of_bezout {w : M.SpecialFibrePlace} {f h0 : F} (hf : f ≠ 0) {N p : ℕ} {a c : ℤ}
    (hac : a * N + c * p = 1) (hU : IsUnitOfValueOneAt M w (f ^ N / h0 ^ p)) :
    ∃ h, (∀ w', M.SameChartValues w w' → h ^ p / f ∈ M.V w'.1 ∧ Val w'.2 (M.red w'.1 (h ^ p / f)) 1) ∧
      ∀ Q, M.PlaceReducesTo₂ Q w → h ^ p / f ∈ Q.1 := by
  refine ⟨h0 ^ a * f ^ c, ?_⟩
  rw [zpow_mul_zpow_pow_div_eq_of_bezout hf hac]
  have hU' := isUnitOfValueOneAt_zpow hU (-a)
  exact ⟨fun w' hw => ⟨(hU'.2 w' hw).1, (hU'.2 w' hw).2.2⟩, fun Q hQ => (hU'.1 Q hQ).1⟩

theorem mul_pow_div_mul_pow_cancel {f0 x h : F} (hx : x ≠ 0) (p : ℕ) :
    (h * x) ^ p / (f0 * x ^ p) = h ^ p / f0 := by
  have : x ^ p ≠ 0 := pow_ne_zero _ hx
  rw [mul_pow]; field_simp

theorem local_power_of_mul_pow {p : ℕ} {f0 x : F} (hx : x ≠ 0) (h : M.IsResiduallyPthPower p (f0 * x ^ p)) : M.IsResiduallyPthPower p f0 := by
  intro i
  obtain ⟨g, hg, hv⟩ := h i
  refine ⟨g / x, div_ne_zero hg hx, ?_⟩
  have : (g / x) ^ p / f0 = g ^ p / (f0 * x ^ p) := by
    have : x ^ p ≠ 0 := pow_ne_zero _ hx
    rw [div_pow]; field_simp
  rw [this]; exact hv

end

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem mem_place_of_val₅ {W : HPlace k L} {a : L} {e : k} (h : Val W a e) : a ∈ W.1 := by
  have h1 : a - algebraMap k L e ∈ W.1 := (W.1.valuation_le_one_iff _).1 h.le
  simpa using W.1.add_mem _ _ h1 (W.2.1 e)

theorem val_place_mul {W : HPlace k L} {a a' : L} {e e' : k} (h : Val W a e) (h' : Val W a' e') :
    Val W (a * a') (e * e') := by
  show W.1.valuation (a * a' - algebraMap k L (e * e')) < 1
  have h1 : W.1.valuation (a - algebraMap k L e) < 1 := h
  have h2 : W.1.valuation (a' - algebraMap k L e') < 1 := h'
  rw [map_mul, show a * a' - algebraMap k L e * algebraMap k L e' =
    a * (a' - algebraMap k L e') + algebraMap k L e' * (a - algebraMap k L e) by ring]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc W.1.valuation a * W.1.valuation (a' - algebraMap k L e')
        ≤ 1 * W.1.valuation (a' - algebraMap k L e') := by
          gcongr; exact (W.1.valuation_le_one_iff _).2 (mem_place_of_val₅ h)
      _ < 1 := by rw [one_mul]; exact h2
  · rw [map_mul]
    calc W.1.valuation (algebraMap k L e') * W.1.valuation (a - algebraMap k L e)
        ≤ 1 * W.1.valuation (a - algebraMap k L e) := by
          gcongr; exact (W.1.valuation_le_one_iff _).2 (W.2.1 e')
      _ < 1 := by rw [one_mul]; exact h1

theorem eq_of_val_algebraMap {W : HPlace k L} {c e : k} (h : Val W (algebraMap k L c) e) : c = e := by
  by_contra hne
  have h1 : W.1.valuation (algebraMap k L c - algebraMap k L e) < 1 := h
  rw [← map_sub, PadicSections.G.LocalCurveModels.valuation_algebraMap_eq_one_of_const_mem W.1 W.2.1 (sub_ne_zero.2 hne)] at h1
  exact lt_irrefl _ h1

theorem val_place_unique₂ {W : HPlace k L} {a : L} {e e' : k} (h : Val W a e) (h' : Val W a e') :
    e = e' := by
  by_contra hne
  have h1 : W.1.valuation (a - algebraMap k L e) < 1 := h
  have h2 : W.1.valuation (a - algebraMap k L e') < 1 := h'
  have : algebraMap k L (e' - e) = (a - algebraMap k L e) - (a - algebraMap k L e') := by
    rw [map_sub]; ring
  have h3 := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  rw [← this, PadicSections.G.LocalCurveModels.valuation_algebraMap_eq_one_of_const_mem W.1 W.2.1 (sub_ne_zero.2 (Ne.symm hne))] at h3
  exact lt_irrefl _ h3

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}

theorem val_place_algebraMap {k L : Type} [Field k] [Field L] [Algebra k L] (W : HPlace k L) (d : k) :
    Val W (algebraMap k L d) d := by
  show W.1.valuation (algebraMap k L d - algebraMap k L d) < 1
  rw [sub_self, map_zero]; exact zero_lt_one

theorem exists_const_isUnitOfValueOneAt_of_integral (hM2 : M2) {w : M.SpecialFibrePlace} {x : F} (hx : x ≠ 0)
    (hQ : ∀ Q, M.PlaceReducesTo₂ Q w → x ∈ Q.1 ∧ x⁻¹ ∈ Q.1)
    (hV : ∀ w', M.SameChartValues w w' → x ∈ M.V w'.1 ∧ x⁻¹ ∈ M.V w'.1) :
    ∃ c0 : Ω, c0 ≠ 0 ∧ IsUnitOfValueOneAt M w (x * algebraMap Ω F c0) := by
  obtain ⟨⟨Q0, hQ0⟩, -, hmax⟩ := (hM2 l Ω κ F b M).2.2 w
  obtain ⟨e, he, hQe⟩ := hmax x (fun Q h => (hQ Q h).1) (fun w' h => (hV w' h).1)
  obtain ⟨e', -, hQe'⟩ := hmax x⁻¹ (fun Q h => (hQ Q h).2) (fun w' h => (hV w' h).2)
  obtain ⟨c, hc, hrc⟩ := hQe Q0 hQ0
  obtain ⟨c', hc', -⟩ := hQe' Q0 hQ0
  have hcc : c.1 * c'.1 = 1 := by
    have h1 := val_place_mul hc hc'
    rw [mul_inv_cancel₀ hx, ← map_one (algebraMap Ω F)] at h1
    exact (eq_of_val_algebraMap h1).symm
  have hcc' : c * c' = 1 := Subtype.ext hcc
  refine ⟨c'.1, fun h0 => by rw [h0, mul_zero] at hcc; exact zero_ne_one hcc, ?_⟩
  have hinv : (x * algebraMap Ω F c'.1)⁻¹ = x⁻¹ * algebraMap Ω F c.1 := by
    have : algebraMap Ω F c.1 * algebraMap Ω F c'.1 = 1 := by rw [← map_mul, hcc, map_one]
    rw [mul_inv, inv_eq_of_mul_eq_one_left this]
  refine ⟨fun Q hQ' => ?_, fun w' hw => ?_⟩
  · refine ⟨Q.1.mul_mem _ _ (hQ Q hQ').1 (Q.2.1 _), ?_⟩
    rw [hinv]; exact Q.1.mul_mem _ _ (hQ Q hQ').2 (Q.2.1 _)
  · have hc'm := (algebraMap_mem_V_iff₂ M w'.1 c'.1).2 c'.2
    have hcm := (algebraMap_mem_V_iff₂ M w'.1 c.1).2 c.2
    refine ⟨mul_mem (hV w' hw).1 hc'm, by rw [hinv]; exact mul_mem (hV w' hw).2 hcm, ?_⟩
    rw [red_mul_of_mem₃ M (hV w' hw).1 hc'm, red_algebraMap_const M w'.1 c']
    have := val_place_mul (he w' hw) (val_place_algebraMap w'.2 (b.r c'))
    rwa [← hrc, ← map_mul, hcc', map_one] at this

end
end PadicSections.G.LocalCurveModels
