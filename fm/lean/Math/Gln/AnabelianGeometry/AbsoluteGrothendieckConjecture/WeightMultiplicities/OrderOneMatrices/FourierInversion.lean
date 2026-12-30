import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.AnnihilatorAverages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.ExteriorAlgebra.CharacterSeparation

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.OrderOneMatrices
open AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.DualityKoszulLatticeNorm AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev rootsOfUnityTuples (d n : ℕ) : Finset (Fin d → ℂ_[p]) :=
  Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p]))

theorem mem_rootsOfUnityTuples {d n : ℕ} {ζ : Fin d → ℂ_[p]} : ζ ∈ rootsOfUnityTuples p d n ↔ ∀ k, ζ k ^ (p ^ n) = 1 := by
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun k => mem_nthRootsFinset (pow_pos (Fact.out : p.Prime).pos n) 1

def rootsOfUnityFourierCoeff (d n : ℕ) (F : (Fin d → ℂ_[p]) → ℂ_[p]) (a : Fin d → ZMod (p ^ n)) : ℂ_[p] :=
  ((p : ℂ_[p]) ^ (n * d))⁻¹ * ∑ ζ ∈ rootsOfUnityTuples p d n, F ζ * ∏ k, (ζ k ^ (a k).val)⁻¹

theorem prod_pow_single_val_eq {d n : ℕ} {θ : Fin d → ℂ_[p]} (i : Fin d) (hθ : θ i ^ (p ^ n) = 1) :
    ∏ j, θ j ^ ((Pi.single i (1 : ZMod (p ^ n)) : Fin d → ZMod (p ^ n)) j).val = θ i := by
  classical
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, ZMod.val_zero,
    pow_zero]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same,
    ZMod.val_one_eq_one_mod, pow_mod_prime_pow_eq_of_pow_eq_one p hθ, pow_one]

theorem ne_zero_of_pow_prime_pow_eq_one {n : ℕ} {z : ℂ_[p]} (hz : z ^ (p ^ n) = 1) : z ≠ 0 := by
  rintro rfl
  rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at hz
  exact zero_ne_one hz

open Classical in
theorem rootsOfUnityTuples_orthogonality {d n : ℕ} {ζ η : Fin d → ℂ_[p]} (hζ : ζ ∈ rootsOfUnityTuples p d n) (hη : η ∈ rootsOfUnityTuples p d n) :
    ∑ a : Fin d → ZMod (p ^ n), ∏ k, (η k * (ζ k)⁻¹) ^ (a k).val =
      if ζ = η then (p : ℂ_[p]) ^ (n * d) else 0 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h1 := (mem_rootsOfUnityTuples p).1 hζ
  have h2 := (mem_rootsOfUnityTuples p).1 hη
  have hθ : (fun k => η k * (ζ k)⁻¹) ∈ rootsOfUnityTuples p d n :=
    (mem_rootsOfUnityTuples p).2 fun k => by rw [mul_pow, inv_pow, h1, h2, inv_one, mul_one]
  rw [sum_subgroup_prod_pow_val_eq_ite p Finset.univ (Finset.mem_univ _) (fun _ _ _ _ => Finset.mem_univ _) hθ]
  by_cases h : ζ = η
  · subst h
    rw [if_pos rfl, if_pos fun b _ => Finset.prod_eq_one fun k _ => by
      rw [mul_inv_cancel₀ (ne_zero_of_pow_prime_pow_eq_one p (h1 k)), one_pow]]
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
    push_cast
    rfl
  · rw [if_neg h, if_neg]
    intro hall
    apply h
    funext k
    have := hall (Pi.single k 1) (Finset.mem_univ _)
    rw [prod_pow_single_val_eq p (θ := fun k => η k * (ζ k)⁻¹) k ((mem_rootsOfUnityTuples p).1 hθ k)] at this
    have h0 := ne_zero_of_pow_prime_pow_eq_one p (h1 k)
    field_simp at this
    exact this.symm

theorem rootsOfUnityFourierCoeff_inversion {d n : ℕ} (F : (Fin d → ℂ_[p]) → ℂ_[p]) {η : Fin d → ℂ_[p]}
    (hη : η ∈ rootsOfUnityTuples p d n) :
    ∑ a : Fin d → ZMod (p ^ n), rootsOfUnityFourierCoeff p d n F a * ∏ k, η k ^ (a k).val = F η := by
  classical
  have hpc : ((p : ℂ_[p]) ^ (n * d)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold rootsOfUnityFourierCoeff
  simp_rw [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have : ∀ ζ ∈ rootsOfUnityTuples p d n, ∑ a : Fin d → ZMod (p ^ n),
      F ζ * (∏ k, (ζ k ^ (a k).val)⁻¹) * ∏ k, η k ^ (a k).val =
      if ζ = η then F ζ * (p : ℂ_[p]) ^ (n * d) else 0 := fun ζ hζ => by
    rw [← mul_ite_zero, ← rootsOfUnityTuples_orthogonality p hζ hη, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [mul_pow, inv_pow, mul_comm]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' _ η, if_pos hη, mul_comm (F η),
    inv_mul_cancel_left₀ hpc]

end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.OrderOneMatrices
