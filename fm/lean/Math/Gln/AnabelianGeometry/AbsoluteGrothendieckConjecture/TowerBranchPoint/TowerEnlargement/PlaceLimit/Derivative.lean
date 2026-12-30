import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.PlaceLimit.ResidueLimit

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
  AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.W82.Ff Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Field F] [Algebra (RatFunc (Qb p)) F] [FiniteDimensional (RatFunc (Qb p)) F]
  [Algebra (Qb p) F] [IsScalarTower (Qb p) (RatFunc (Qb p)) F]

theorem sum_theta_mul_ne_zero {n : ℕ} (G : GaussField₂ p n) (S : Finset (Fin n)) (L : Fin n → G.CC) (hL : ∀ l, L l ∈ G.C')
    {l0 : Fin n} (h0 : l0 ∈ S) (h1 : L l0 ≠ 0) : ∑ l ∈ S, G.θ l * L l ≠ 0 := by
  classical
  intro hs
  have h := eq_zero_of_sum_theta_mul_eq_zero G (fun l => if l ∈ S then L l else 0) (fun l => by split_ifs; exacts [hL l, zero_mem _])
    (by simp_rw [mul_ite, mul_zero]; rw [Finset.sum_ite_mem, Finset.univ_inter]; exact hs)
  have := h l0
  rw [if_pos h0] at this
  exact h1 this

variable (p) in
def derivativeWrtParameter (t z : F) : F := dx (Qb p) F z / dx (Qb p) F t

theorem placeDerivative_self {t : F} (ht : dx (Qb p) F t ≠ 0) : derivativeWrtParameter p t t = 1 := div_self ht

variable (p) in
theorem placeDerivative_add (t a c : F) : derivativeWrtParameter p t (a + c) = derivativeWrtParameter p t a + derivativeWrtParameter p t c := by
  simp only [derivativeWrtParameter, map_add, add_div]

theorem placeDerivative_pow_mul {t : F} (ht : dx (Qb p) F t ≠ 0) (n : ℕ) (K : F) :
    derivativeWrtParameter p t (t ^ n * K) = (n : F) * t ^ (n - 1) * K + t ^ n * derivativeWrtParameter p t K := by
  simp only [derivativeWrtParameter]
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem mul_placeDerivative_pow_mul_sub {t : F} (ht : dx (Qb p) F t ≠ 0) {e : ℕ} (he : 1 ≤ e) (K : F) :
    t * derivativeWrtParameter p t (t ^ e * K) - (e : F) * (t ^ e * K) = t ^ e * (t * derivativeWrtParameter p t K) := by
  rw [placeDerivative_pow_mul ht]
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  push_cast
  ring

end
end
end AbsoluteGrothendieck.W82.En
