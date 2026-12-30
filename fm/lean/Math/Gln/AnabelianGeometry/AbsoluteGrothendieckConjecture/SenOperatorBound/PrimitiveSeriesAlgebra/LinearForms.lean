import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation
namespace AbsoluteGrothendieck.SenOperatorTraceBound.PrimitiveSeriesAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem wordOrder_mul {a b : ℕ} {x y : W0 R 4 → ℂ_[p]} (hx : Low p a x) (hy : Low p b y) :
    Low p (a + b) (truncMul x y) := by
  intro w hw
  rw [truncMul_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases h : i < a
  · rw [hx _ (by simp; omega), zero_mul]
  · rw [hy _ (by simp; omega), mul_zero]

theorem wordOrder_sub {a : ℕ} {x y : W0 R 4 → ℂ_[p]} (hx : Low p a x) (hy : Low p a y) :
    Low p a (x - y) := fun w hw => by simp [hx w hw, hy w hw]
theorem wordOrder_smul {a : ℕ} (c : ℂ_[p]) {x : W0 R 4 → ℂ_[p]} (hx : Low p a x) :
    Low p a (c • x) := fun w hw => by simp [hx w hw]
theorem wordOrder_mono {a b : ℕ} (h : a ≤ b) {x : W0 R 4 → ℂ_[p]} (hx : Low p b x) : Low p a x :=
  fun w hw => hx w (by omega)
theorem wordOrder_sum {a n : ℕ} {x : Fin n → W0 R 4 → ℂ_[p]} (hx : ∀ c, Low p a (x c)) :
    Low p a (∑ c, x c) := fun w hw => by simp [Finset.sum_apply, fun c => hx c w hw]

theorem ev4_sub (x y : W0 R 4 → ℂ_[p]) (φ ψ χ ω : Fin R → ℂ_[p]) :
    ev4 p (x - y) φ ψ χ ω = ev4 p x φ ψ χ ω - ev4 p y φ ψ χ ω := by
  simp only [ev4, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem ev4_smul (c : ℂ_[p]) (x : W0 R 4 → ℂ_[p]) (φ ψ χ ω : Fin R → ℂ_[p]) :
    ev4 p (c • x) φ ψ χ ω = c * ev4 p x φ ψ χ ω := by
  simp only [ev4, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
theorem primitiveSeries_ev4_sum {ι : Type} (s : Finset ι) (x : ι → W0 R 4 → ℂ_[p]) (φ ψ χ ω : Fin R → ℂ_[p]) :
    ev4 p (∑ c ∈ s, x c) φ ψ χ ω = ∑ c ∈ s, ev4 p (x c) φ ψ χ ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev4]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [ev4, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem ev4_z1 (x : W0 R 4 → ℂ_[p]) (ψ χ ω : Fin R → ℂ_[p]) : ev4 p x 0 ψ χ ω = 0 := by simp [ev4]
theorem ev4_z2 (x : W0 R 4 → ℂ_[p]) (ψ χ ω : Fin R → ℂ_[p]) : ev4 p x ψ 0 χ ω = 0 := by simp [ev4]
theorem ev4_z4 (x : W0 R 4 → ℂ_[p]) (ψ χ ω : Fin R → ℂ_[p]) : ev4 p x ψ χ ω 0 = 0 := by simp [ev4]

theorem wordMul_apply_length_four (x y : W0 R 4 → ℂ_[p]) (i j k l : Fin R) : truncMul x y (s4 i j k l) =
    x emptyWord * y (s4 i j k l) + x (s1 i) * y (s3 j k l) + x (s2 i j) * y (s2 k l) +
      x (s3 i j k) * y (s1 l) + x (s4 i j k l) * y emptyWord := by
  simp [truncMul_apply, Finset.sum_range_succ]

theorem ev4_13 {x y : W0 R 4 → ℂ_[p]} (hx : Low p 1 x) (hy : Low p 3 y) (φ ψ χ ω : Fin R → ℂ_[p]) :
    ev4 p (truncMul x y) φ ψ χ ω = ev1 p x φ * ev3 p y ψ χ ω := by
  simp only [ev4, ev1, ev3, wordMul_apply_length_four, hx emptyWord (by simp), hy emptyWord (by simp), fun i => hy (s1 i) (by simp),
    fun i j => hy (s2 i j) (by simp), mul_zero, zero_mul, add_zero, zero_add, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
theorem ev4_31 {x y : W0 R 4 → ℂ_[p]} (hx : Low p 3 x) (hy : Low p 1 y) (φ ψ χ ω : Fin R → ℂ_[p]) :
    ev4 p (truncMul x y) φ ψ χ ω = ev3 p x φ ψ χ * ev1 p y ω := by
  simp only [ev4, ev1, ev3, wordMul_apply_length_four, hx emptyWord (by simp), hy emptyWord (by simp), fun i => hx (s1 i) (by simp),
    fun i j => hx (s2 i j) (by simp), mul_zero, zero_mul, add_zero, zero_add, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem th_a1 (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (φ φ' ψ χ : Fin R → ℂ_[p]) :
    th3 p Θ (φ + φ') ψ χ = th3 p Θ φ ψ χ + th3 p Θ φ' ψ χ := by
  funext i
  simp only [th3, ev3, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
theorem trilinearTheta_add_middle (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (φ ψ ψ' χ : Fin R → ℂ_[p]) :
    th3 p Θ φ (ψ + ψ') χ = th3 p Θ φ ψ χ + th3 p Θ φ ψ' χ := by
  funext i
  simp only [th3, ev3, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
theorem th_a3 (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (φ ψ χ χ' : Fin R → ℂ_[p]) :
    th3 p Θ φ ψ (χ + χ') = th3 p Θ φ ψ χ + th3 p Θ φ ψ χ' := by
  funext i
  simp only [th3, ev3, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
theorem trilinearTheta_zero_left (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (ψ χ : Fin R → ℂ_[p]) : th3 p Θ 0 ψ χ = 0 := by
  funext i; simp [th3, ev3]
theorem th_z2 (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (ψ χ : Fin R → ℂ_[p]) : th3 p Θ ψ 0 χ = 0 := by
  funext i; simp [th3, ev3]
theorem th_z3 (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (ψ χ : Fin R → ℂ_[p]) : th3 p Θ ψ χ 0 = 0 := by
  funext i; simp [th3, ev3]
theorem rt_sub₂ (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (φ ψ : Fin R → ℂ_[p]) :
    rt p Θ (φ - ψ) = rt p Θ φ - rt p Θ ψ := by
  funext i; simp only [rt, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem rt_smul₂ (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (c : ℂ_[p]) (φ : Fin R → ℂ_[p]) :
    rt p Θ (c • φ) = c • rt p Θ φ := by
  funext i; simp only [rt, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem QQ_eq_quartic_in_tt (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (y : W0 R 4 → ℂ_[p]) : SenFallingFactorialFour p Θ y =
    tt p Θ (tt p Θ (tt p Θ (tt p Θ y))) - (6 : ℂ_[p]) • tt p Θ (tt p Θ (tt p Θ y)) +
      (11 : ℂ_[p]) • tt p Θ (tt p Θ y) - (6 : ℂ_[p]) • tt p Θ y := by
  simp only [SenFallingFactorialFour, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
    Module.End.ofNat_apply, map_sub, map_nsmul]
  module

theorem sum_mul_eq_sum_length_three (t y : W0 R 4 → ℂ_[p]) (ht : ∀ w : W0 R 4, w.1.length = 4 → t w = 0) (hy : Low p 3 y) :
    ∑ w, t w * y w = ∑ a, ∑ b, ∑ c, t (s3 a b c) * y (s3 a b c) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun q : (Fin R × Fin R) × Fin R => s3 q.1.1 q.1.2 q.2) ?_ _ _ ?_
    (fun _ => rfl)
  · rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ h
    simp only [Subtype.mk.injEq, List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  · intro w hw
    rcases Nat.lt_trichotomy w.1.length 3 with h | h | h
    · rw [hy w h, mul_zero]
    · obtain ⟨a, b, c, e⟩ := List.length_eq_three.1 h
      exact absurd ⟨((a, b), c), Subtype.ext e.symm⟩ hw
    · rw [ht w (by have := w.2; omega), zero_mul]

end
end AbsoluteGrothendieck.SenOperatorTraceBound.PrimitiveSeriesAlgebra
