import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.PrimitiveSeriesAlgebra.LinearForms
namespace AbsoluteGrothendieck.SenOperatorTraceBound.PrimitiveSeriesAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : ℕ}

def primitiveSeriesSubmodule (p : ℕ) [Fact p.Prime] (R : ℕ) : Submodule ℂ_[p] (W0 R 4 → ℂ_[p]) where
  carrier := {y | Prim p y}
  zero_mem' := ⟨rfl, fun a b => by simp, fun a b c => by simp⟩
  add_mem' := by
    rintro x y ⟨x0, x1, x2⟩ ⟨y0, y1, y2⟩
    refine ⟨by simp [x0, y0], fun a b => ?_, fun a b c => ?_⟩
    · have := x1 a b; have := y1 a b
      simp only [Pi.add_apply]; split_ifs at * <;> grind
    · have := x2 a b c; have := y2 a b c
      simp only [Pi.add_apply]; split_ifs at * <;> grind
  smul_mem' := by
    rintro t x ⟨x0, x1, x2⟩
    refine ⟨by simp [x0], fun a b => ?_, fun a b c => ?_⟩
    · have h := congrArg (t * ·) (x1 a b)
      simp only [Pi.smul_apply, smul_eq_mul]; split_ifs at * <;> linear_combination h
    · have h := congrArg (t * ·) (x2 a b c)
      simp only [Pi.smul_apply, smul_eq_mul]; split_ifs at * <;> linear_combination h

def truncatedLogOneAddGenerator (p : ℕ) [Fact p.Prime] (i : Fin R) : W0 R 4 → ℂ_[p] := fun w =>
  if w.1 = [i] then 1 else if w.1 = [i, i] then -1 / 2 else if w.1 = [i, i, i] then 1 / 3 else 0

theorem e_prim (i : Fin R) : Prim p (truncatedLogOneAddGenerator p i) := by
  refine ⟨by simp [truncatedLogOneAddGenerator], fun a b => ?_, fun a b c => ?_⟩
  · by_cases ha : a = i <;> by_cases hb : b = i <;> simp [truncatedLogOneAddGenerator, ha, hb, @eq_comm _ i] <;> norm_num
  · by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases hc : c = i <;>
      simp [truncatedLogOneAddGenerator, ha, hb, hc, @eq_comm _ i] <;> norm_num

theorem trilinearTheta_shuffle_eq_zero {Θ : W0 R 4 → W0 R 4 → ℂ_[p]} (hP : ∀ y, Prim p y → Prim p (tt p Θ y))
    (h13 : ∀ y, Low p 1 y → Low p 3 (SenFallingFactorialFour p Θ y))
    (hth : ∀ y φ ψ χ, Low p 1 y → ev3 p (SenFallingFactorialFour p Θ y) φ ψ χ = ev1 p y (th3 p Θ φ ψ χ))
    (φ ψ χ : Fin R → ℂ_[p]) : th3 p Θ φ ψ χ + th3 p Θ ψ φ χ + th3 p Θ ψ χ φ = 0 := by
  funext i
  have hl : Low p 1 (truncatedLogOneAddGenerator p i) := fun w hw => by
    have : w.1 = [] := List.length_eq_zero_iff.1 (by omega)
    simp [truncatedLogOneAddGenerator, this]
  have hev : ∀ θ, ev1 p (truncatedLogOneAddGenerator p i) θ = θ i := fun θ => by simp [ev1, truncatedLogOneAddGenerator]
  have hQ : SenFallingFactorialFour p Θ (truncatedLogOneAddGenerator p i) ∈ primitiveSeriesSubmodule p R := by
    have h1 := hP _ (e_prim (p := p) i)
    have h2 := hP _ h1
    have h3 := hP _ h2
    have h4 := hP _ h3
    rw [QQ_eq_quartic_in_tt]
    exact sub_mem (add_mem (sub_mem h4 ((primitiveSeriesSubmodule p R).smul_mem _ h3)) ((primitiveSeriesSubmodule p R).smul_mem _ h2))
      ((primitiveSeriesSubmodule p R).smul_mem _ h1)
  have h3 := h13 _ hl
  set t := SenFallingFactorialFour p Θ (truncatedLogOneAddGenerator p i) with ht
  have hr : ∀ a b c, t (s3 a b c) + t (s3 b a c) + t (s3 b c a) = 0 := fun a b c => by
    have := hQ.2.2 a b c
    simpa [h3 (s2 b c) (by simp)] using this
  simp only [Pi.add_apply, Pi.zero_apply]
  rw [← hev (th3 p Θ φ ψ χ), ← hev (th3 p Θ ψ φ χ), ← hev (th3 p Θ ψ χ φ), ← hth _ _ _ _ hl,
    ← hth _ _ _ _ hl, ← hth _ _ _ _ hl, ← ht]
  have e2 : ev3 p t ψ φ χ = ∑ a, ∑ b, ∑ c, t (s3 b a c) * (φ a * ψ b * χ c) := by
    rw [ev3, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have e3 : ev3 p t ψ χ φ = ∑ a, ∑ b, ∑ c, t (s3 b c a) * (φ a * ψ b * χ c) := by
    rw [ev3, Finset.sum_comm (s := (Finset.univ : Finset (Fin R)))
      (f := fun a b => ∑ c, t (s3 b c a) * (φ a * ψ b * χ c))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  rw [e2, e3, ev3]
  simp only [← Finset.sum_add_distrib, ← add_mul, hr, zero_mul, Finset.sum_const_zero]

theorem wordOrder_one_sub_constant (y : W0 R 4 → ℂ_[p]) : Low p 1 (y - y emptyWord • truncOne) := fun w hw => by
  have : w = emptyWord := Subtype.ext (List.length_eq_zero_iff.1 (show w.1.length = 0 by omega))
  simp [this, truncOne]

theorem QQ_eq_QQ_sub_smul_one0 {Θ : W0 R 4 → W0 R 4 → ℂ_[p]} (h1 : tt p Θ truncOne = 0) (y : W0 R 4 → ℂ_[p]) :
    SenFallingFactorialFour p Θ y = SenFallingFactorialFour p Θ (y - y emptyWord • truncOne) := by
  rw [map_sub, map_smul, QQ_eq_quartic_in_tt Θ truncOne, h1]; simp

theorem trilinearTheta_antisymm_of_eq_zero {Θ : W0 R 4 → W0 R 4 → ℂ_[p]} (hS : Sym p Θ) (h1 : tt p Θ truncOne = 0)
    (h13 : ∀ y, Low p 1 y → Low p 3 (SenFallingFactorialFour p Θ y)) (h24 : ∀ y, Low p 2 y → Low p 4 (SenFallingFactorialFour p Θ y))
    (φ φ' ψ : Fin R → ℂ_[p]) (hφ : rt p Θ φ = 0) (hφ' : rt p Θ φ' = 0) :
    th3 p Θ φ φ' ψ + th3 p Θ φ' φ ψ = 0 := by
  obtain ⟨t, ht, hsp⟩ := hS φ φ' ψ hφ hφ'
  have hQ3 : ∀ y, Low p 3 (SenFallingFactorialFour p Θ y) := fun y => by rw [QQ_eq_QQ_sub_smul_one0 h1]; exact h13 _ (wordOrder_one_sub_constant y)
  have key : (∀ w : W0 R 4, w.1.length = 4 → t w = 0) ∧ ∀ y, ∑ w, t w * SenFallingFactorialFour p Θ y w = 0 := by
    clear ht
    induction hsp using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨h4, k, hk⟩ := hs
      refine ⟨h4, fun y => ?_⟩
      have hq : ∀ y, ∑ w, s w * SenFallingFactorialFour p Θ y w =
          ((k : ℂ_[p]) ^ 4 - 6 * k ^ 3 + 11 * k ^ 2 - 6 * k) * ∑ w, s w * y w := fun y => by
        have a1 := hk y
        have a2 := hk (tt p Θ y)
        have a3 := hk (tt p Θ (tt p Θ y))
        have a4 := hk (tt p Θ (tt p Θ (tt p Θ y)))
        rw [QQ_eq_quartic_in_tt]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sub, mul_add,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_left_comm (s _), ← Finset.mul_sum]
        rw [a4, a3, a2, a1]; ring
      have h0 : ∑ w, s w * SenFallingFactorialFour p Θ (SenFallingFactorialFour p Θ y) w = 0 := Finset.sum_eq_zero fun w _ => by
        by_cases hw : w.1.length = 4
        · rw [h4 w hw, zero_mul]
        · rw [h24 _ (wordOrder_mono (by norm_num) (hQ3 y)) w (by have := w.2; omega), mul_zero]
      rw [hq, mul_eq_zero] at h0
      rcases h0 with h0 | h0
      · rw [hq, h0, zero_mul]
      · exact h0
    | zero => simp
    | add a b _ _ ha hb =>
      exact ⟨fun w hw => by simp [ha.1 w hw, hb.1 w hw], fun y => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha.2, hb.2, add_zero]⟩
    | smul c a _ ha =>
      exact ⟨fun w hw => by simp [ha.1 w hw], fun y => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha.2, mul_zero]⟩
  funext i
  have := key.2 fun w => if w.1 = [i] then 1 else 0
  rw [sum_mul_eq_sum_length_three _ _ key.1 (hQ3 _)] at this
  simp only [Pi.add_apply, Pi.zero_apply, th3, ev3, ← Finset.sum_add_distrib]
  refine Eq.trans ?_ this
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by rw [ht]; ring

end
end AbsoluteGrothendieck.SenOperatorTraceBound.PrimitiveSeriesAlgebra
