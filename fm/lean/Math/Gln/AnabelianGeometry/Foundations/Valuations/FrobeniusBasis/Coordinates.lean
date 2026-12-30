import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusBasis.Dimension
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusBasis.NoCancellation

noncomputable section

namespace PadicSections
namespace G
namespace PowerBasisCoordinates

open FrobeniusVectorSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

def FrobeniusPowerBasisMap (p : ℕ) [Fact p.Prime] [CharP K p] (t : K) : (Fin p → K) →ₗ[K] FrV K p :=
  lin (p := p) (fun i : Fin p => t ^ (i : ℕ))

variable {t : K}

def co (hb : Function.Bijective (FrobeniusPowerBasisMap p t)) (x : K) : Fin p → K :=
  (LinearEquiv.ofBijective (FrobeniusPowerBasisMap p t) hb).symm (mk p x)

variable (hb : Function.Bijective (FrobeniusPowerBasisMap p t))

theorem co_spec (x : K) : ∑ i, co hb x i ^ p * t ^ (i : ℕ) = x := by
  have h := (LinearEquiv.ofBijective (FrobeniusPowerBasisMap p t) hb).apply_symm_apply (mk p x)
  have h2 := congrArg un h
  rw [LinearEquiv.ofBijective_apply] at h2
  exact h2

theorem co_eq (x : K) (b : Fin p → K) (h : ∑ i, b i ^ p * t ^ (i : ℕ) = x) : co hb x = b := by
  unfold co
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
  apply unwrap_injective
  rw [unwrap_mk]; exact h.symm

theorem co_add (x y : K) : co hb (x + y) = co hb x + co hb y := by
  unfold co
  rw [← map_add]; rfl

theorem co_smul (a x : K) : co hb (a ^ p * x) = a • co hb x := by
  unfold co
  rw [← map_smul]
  congr 1

theorem co_zero : co hb 0 = 0 := by
  unfold co
  exact map_zero _

variable [NeZero p]

theorem co_pow (z : K) : co hb (z ^ p) = Pi.single 0 z := by
  apply co_eq
  rw [Finset.sum_eq_single (0 : Fin p)]
  · simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, zero_pow (NeZero.ne p), zero_mul]
  · simp

theorem co_one : co hb 1 0 = 1 := by
  have := co_pow hb 1
  rw [one_pow] at this
  rw [this]; simp

theorem expand (f : K → K) (hadd : ∀ a b, f (a + b) = f a + f b) (hs : ∀ a b, f (a ^ p * b) = a * f b)
    (x : K) : f x = ∑ i, co hb x i * f (t ^ (i : ℕ)) := by
  have h0 : f 0 = 0 := by
    have := hadd 0 0; rw [add_zero] at this
    exact left_eq_add.mp this
  let F : K →+ K := AddMonoidHom.mk' f hadd
  conv_lhs => rw [← co_spec hb x]
  show F (∑ i, co hb x i ^ p * t ^ (i : ℕ)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => hs _ _
  
end PowerBasisCoordinates
end G
end PadicSections
