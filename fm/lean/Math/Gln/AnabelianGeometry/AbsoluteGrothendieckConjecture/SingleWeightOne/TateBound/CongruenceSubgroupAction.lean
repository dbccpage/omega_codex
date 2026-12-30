import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.GroupRingStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem matrixActZMod_one {h ν : ℕ} (b : LatticeModPrimePow p h ν) :
    matrixActZMod p ν (1 : Matrix (Fin h) (Fin h) ℤ_[p]) b = b := by
  classical
  funext j
  unfold matrixActZMod
  simp only [Matrix.one_apply, apply_ite (PadicInt.toZModPow ν), map_one, map_zero, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem matrixActZMod_mul {h ν : ℕ} (A A' : Matrix (Fin h) (Fin h) ℤ_[p]) (b : LatticeModPrimePow p h ν) :
    matrixActZMod p ν (A * A') b = matrixActZMod p ν A' (matrixActZMod p ν A b) := by
  funext j
  unfold matrixActZMod
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

theorem toZMod_dvd {ν : ℕ} {x y : ℤ_[p]} (h : (p : ℤ_[p]) ^ ν ∣ x - y) :
    PadicInt.toZModPow ν x = PadicInt.toZModPow ν y := by
  obtain ⟨z, hz⟩ := h
  have hx : x = y + (p : ℤ_[p]) ^ ν * z := by rw [← hz]; ring
  rw [hx, map_add, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul,
    add_zero]

theorem matrixActZMod_of_cong {h ν : ℕ} {A : Matrix (Fin h) (Fin h) ℤ_[p]}
    (hA : ∀ i j, (p : ℤ_[p]) ^ ν ∣ A i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j)
    (b : LatticeModPrimePow p h ν) : matrixActZMod p ν A b = b := by
  have e : matrixActZMod p ν A b = matrixActZMod p ν 1 b := by
    funext j
    unfold matrixActZMod
    exact Finset.sum_congr rfl (fun k _ => by rw [toZMod_dvd (hA k j)])
  rw [e, matrixActZMod_one]

theorem matrixActZMod_inj {h ν : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    (ha : ∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ) (ha1 : a 1 = 1) {σ : padicInertiaSubgroup p} (hσ : σ ∈ H) :
    Function.Injective (matrixActZMod p ν (a σ)) := by
  intro b b' hbb
  have h1 : a σ * a σ⁻¹ = 1 := by rw [← ha σ⁻¹ (H.inv_mem hσ) σ hσ, inv_mul_cancel, ha1]
  have e : ∀ c : LatticeModPrimePow p h ν, matrixActZMod p ν (a σ⁻¹) (matrixActZMod p ν (a σ) c) = c := by
    intro c
    rw [← matrixActZMod_mul, h1, matrixActZMod_one]
  rw [← e b, ← e b', hbb]

def matrixCongruenceSubgroup {h : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (ha : ∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ) (ha1 : a 1 = 1) (ν : ℕ) :
    Subgroup (padicInertiaSubgroup p) where
  carrier := {σ | σ ∈ H ∧ ∀ i j, (p : ℤ_[p]) ^ ν ∣ a σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j}
  one_mem' := ⟨H.one_mem, fun i j => by rw [ha1, sub_self]; exact dvd_zero _⟩
  mul_mem' := by
    rintro σ τ ⟨hσ, hσd⟩ ⟨hτ, hτd⟩
    refine ⟨H.mul_mem hσ hτ, fun i j => ?_⟩
    have e : a (σ * τ) - 1 = (a τ - 1) * a σ + (a σ - 1) := by
      rw [ha σ hσ τ hτ]; noncomm_ring
    have e' : a (σ * τ) i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j =
        ((a τ - 1) * a σ + (a σ - 1)) i j := by rw [← e]; rfl
    rw [e', Matrix.add_apply, Matrix.mul_apply]
    refine dvd_add (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _) ?_
    · exact hτd i k
    · exact hσd i j
  inv_mem' := by
    rintro σ ⟨hσ, hσd⟩
    refine ⟨H.inv_mem hσ, fun i j => ?_⟩
    have h1 : a σ⁻¹ * a σ = 1 := by rw [← ha σ hσ σ⁻¹ (H.inv_mem hσ), mul_inv_cancel, ha1]
    have e : a σ⁻¹ - 1 = a σ⁻¹ * (1 - a σ) := by rw [mul_sub, mul_one, h1]
    have e' : a σ⁻¹ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j = (a σ⁻¹ * (1 - a σ)) i j := by
      rw [← e]; rfl
    rw [e', Matrix.mul_apply]
    refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ?_ _
    have := (hσd k j).neg_right
    rw [neg_sub] at this
    exact this

theorem matrixCongruenceSubgroup_open {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    (ha : ∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ) (ha1 : a 1 = 1)
    (haC : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, (p : ℤ_[p]) ^ k ∣ a σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j) (ν : ℕ) :
    IsOpen (matrixCongruenceSubgroup H a ha ha1 ν : Set (padicInertiaSubgroup p)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [haC ν, hH.mem_nhds H.one_mem] with σ hσ hσH
  exact ⟨hσH, hσ hσH⟩

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
