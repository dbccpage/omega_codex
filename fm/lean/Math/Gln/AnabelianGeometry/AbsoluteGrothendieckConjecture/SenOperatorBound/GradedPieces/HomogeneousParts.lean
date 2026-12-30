import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.GradedPieces.Basic
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {R : ℕ}

theorem gr_tt_apply (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (y : W0 R 4 → ℂ_[p]) (w : W0 R 4) :
    tt p Θ y w = ∑ w', Θ w w' * y w' := by
  simp [tt, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]

theorem gr_tt_one (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (hD : IsDer p Θ) : tt p Θ truncOne = 0 := by
  have h := hD.1 truncOne truncOne
  rw [truncOne_truncMul, truncMul_truncOne, truncOne_truncMul] at h
  simpa using h

theorem low_one_tt (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (hD : IsDer p Θ) (y : W0 R 4 → ℂ_[p]) :
    Low p 1 (tt p Θ y) := by
  intro w hw
  have : w = emptyWord := Subtype.ext (List.length_eq_zero_iff.mp (by omega))
  rw [this]; exact hD.2 y

theorem gr_tt_dec (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (hD : IsDer p Θ) (y : W0 R 4 → ℂ_[p]) (hy : y emptyWord = 0) :
    tt p Θ y = ∑ i, (truncMul (tt p Θ (gr_X p i)) (gr_sh p i y) + truncMul (gr_X p i) (tt p Θ (gr_sh p i y))) := by
  conv_lhs => rw [gr_dec p y]
  rw [hy, zero_smul, zero_add, map_sum]
  exact Finset.sum_congr rfl fun i _ => hD.1 _ _

theorem tt_letter_apply_s1 (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (i j : Fin R) :
    tt p Θ (gr_X p i) (s1 j) = Θ (s1 j) (s1 i) := by
  rw [gr_tt_apply, Finset.sum_eq_single (s1 i)]
  · simp [gr_X]
  · intro b _ hb
    have : b.1 ≠ [i] := fun h => hb (Subtype.ext h)
    simp [gr_X, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ev1_letter (i : Fin R) (φ : Fin R → ℂ_[p]) : ev1 p (gr_X p i) φ = φ i := by
  simp [ev1, gr_X]

theorem ev1_tt_letter (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (i : Fin R) (φ : Fin R → ℂ_[p]) :
    ev1 p (tt p Θ (gr_X p i)) φ = rt p Θ φ i := by
  simp only [ev1, tt_letter_apply_s1, rt]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

def gr_E1 (φ : Fin R → ℂ_[p]) : (W0 R 4 → ℂ_[p]) →+ ℂ_[p] :=
  AddMonoidHom.mk' (fun y => ev1 p y φ) fun x z => by
    simp only [ev1, Pi.add_apply, add_mul, Finset.sum_add_distrib]
def gr_E2 (φ ψ : Fin R → ℂ_[p]) : (W0 R 4 → ℂ_[p]) →+ ℂ_[p] :=
  AddMonoidHom.mk' (fun y => ev2 p y φ ψ) fun x z => by
    simp only [ev2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
def cubicPartAddHom (φ ψ χ : Fin R → ℂ_[p]) : (W0 R 4 → ℂ_[p]) →+ ℂ_[p] :=
  AddMonoidHom.mk' (fun y => ev3 p y φ ψ χ) fun x z => by
    simp only [ev3, Pi.add_apply, add_mul, Finset.sum_add_distrib]
def quarticPartAddHom (φ ψ χ ω : Fin R → ℂ_[p]) : (W0 R 4 → ℂ_[p]) →+ ℂ_[p] :=
  AddMonoidHom.mk' (fun y => ev4 p y φ ψ χ ω) fun x z => by
    simp only [ev4, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem ev1_sum (f : Fin R → W0 R 4 → ℂ_[p]) (φ : Fin R → ℂ_[p]) :
    ev1 p (∑ i, f i) φ = ∑ i, ev1 p (f i) φ := map_sum (gr_E1 p φ) f Finset.univ
theorem ev2_sum (f : Fin R → W0 R 4 → ℂ_[p]) (φ ψ : Fin R → ℂ_[p]) :
    ev2 p (∑ i, f i) φ ψ = ∑ i, ev2 p (f i) φ ψ := map_sum (gr_E2 p φ ψ) f Finset.univ
theorem ev3_sum (f : Fin R → W0 R 4 → ℂ_[p]) (φ ψ χ : Fin R → ℂ_[p]) :
    ev3 p (∑ i, f i) φ ψ χ = ∑ i, ev3 p (f i) φ ψ χ := map_sum (cubicPartAddHom p φ ψ χ) f Finset.univ
theorem ev4_sum (f : Fin R → W0 R 4 → ℂ_[p]) (φ ψ χ ω : Fin R → ℂ_[p]) :
    ev4 p (∑ i, f i) φ ψ χ ω = ∑ i, ev4 p (f i) φ ψ χ ω := map_sum (quarticPartAddHom p φ ψ χ ω) f Finset.univ
theorem ev1_add (x z : W0 R 4 → ℂ_[p]) (φ : Fin R → ℂ_[p]) :
    ev1 p (x + z) φ = ev1 p x φ + ev1 p z φ := map_add (gr_E1 p φ) x z
theorem ev2_add₂ (x z : W0 R 4 → ℂ_[p]) (φ ψ : Fin R → ℂ_[p]) :
    ev2 p (x + z) φ ψ = ev2 p x φ ψ + ev2 p z φ ψ := map_add (gr_E2 p φ ψ) x z
theorem ev3_add (x z : W0 R 4 → ℂ_[p]) (φ ψ χ : Fin R → ℂ_[p]) :
    ev3 p (x + z) φ ψ χ = ev3 p x φ ψ χ + ev3 p z φ ψ χ := map_add (cubicPartAddHom p φ ψ χ) x z
theorem ev4_add (x z : W0 R 4 → ℂ_[p]) (φ ψ χ ω : Fin R → ℂ_[p]) :
    ev4 p (x + z) φ ψ χ ω = ev4 p x φ ψ χ ω + ev4 p z φ ψ χ ω := map_add (quarticPartAddHom p φ ψ χ ω) x z

theorem ev1_eq_sum_shift (y : W0 R 4 → ℂ_[p]) (φ : Fin R → ℂ_[p]) :
    ev1 p y φ = ∑ i, φ i * gr_sh p i y emptyWord := by
  simp only [ev1, gr_sh, wordExtendByZero₂]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
theorem ev2_eq_sum_ev1_shift (y : W0 R 4 → ℂ_[p]) (φ ψ : Fin R → ℂ_[p]) :
    ev2 p y φ ψ = ∑ i, φ i * ev1 p (gr_sh p i y) ψ := by
  simp only [ev1, ev2, gr_sh, wordExtendByZero₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp; ring
theorem ev3_eq_sum_ev2_shift (y : W0 R 4 → ℂ_[p]) (φ ψ χ : Fin R → ℂ_[p]) :
    ev3 p y φ ψ χ = ∑ i, φ i * ev2 p (gr_sh p i y) ψ χ := by
  simp only [ev2, ev3, gr_sh, wordExtendByZero₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by simp; ring
theorem ev4_eq_sum_ev3_shift (y : W0 R 4 → ℂ_[p]) (φ ψ χ ω : Fin R → ℂ_[p]) :
    ev4 p y φ ψ χ ω = ∑ i, φ i * ev3 p (gr_sh p i y) ψ χ ω := by
  simp only [ev3, ev4, gr_sh, wordExtendByZero₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by simp; ring

end
end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces
