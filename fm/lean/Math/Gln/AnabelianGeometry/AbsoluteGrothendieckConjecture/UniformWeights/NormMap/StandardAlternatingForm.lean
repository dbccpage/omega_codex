import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.RootOfUnity

namespace AbsoluteGrothendieck.UniformWeights.NormMap₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def stdAlternatingFun (g : ℕ) (u v : Fin (g + g) → ℤ_[p]) : ℤ_[p] :=
  ∑ i : Fin g, (u (Fin.castAdd g i) * v (Fin.natAdd g i) - u (Fin.natAdd g i) * v (Fin.castAdd g i))

def stdAlternatingForm (g : ℕ) : LinearMap.BilinForm ℤ_[p] (Fin (g + g) → ℤ_[p]) :=
  LinearMap.mk₂ ℤ_[p] (stdAlternatingFun p g)
    (fun u u' v => by simp only [stdAlternatingFun, Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; funext i; ring)
    (fun c u v => by simp only [stdAlternatingFun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; funext i; ring)
    (fun u v v' => by simp only [stdAlternatingFun, Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; funext i; ring)
    (fun c u v => by simp only [stdAlternatingFun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; funext i; ring)

theorem stdAlternatingForm_apply (g : ℕ) (u v : Fin (g + g) → ℤ_[p]) : stdAlternatingForm p g u v = stdAlternatingFun p g u v := rfl

theorem stdAlternatingForm_self (g : ℕ) (u : Fin (g + g) → ℤ_[p]) : stdAlternatingForm p g u u = 0 := by
  rw [stdAlternatingForm_apply, stdAlternatingFun]
  exact Finset.sum_eq_zero fun i _ => by ring

theorem single_natAdd_apply_castAdd (g : ℕ) (i k : Fin g) :
    (Pi.single (Fin.natAdd g k) (1 : ℤ_[p]) : Fin (g + g) → ℤ_[p]) (Fin.castAdd g i) = 0 := by
  rw [Pi.single_apply, if_neg]
  intro h; rw [Fin.ext_iff] at h; simp at h; omega

theorem single_castAdd_apply_natAdd (g : ℕ) (i k : Fin g) :
    (Pi.single (Fin.castAdd g k) (1 : ℤ_[p]) : Fin (g + g) → ℤ_[p]) (Fin.natAdd g i) = 0 := by
  rw [Pi.single_apply, if_neg]
  intro h; rw [Fin.ext_iff] at h; simp at h; omega

theorem nr_single_cc (g : ℕ) (i k : Fin g) :
    (Pi.single (Fin.castAdd g k) (1 : ℤ_[p]) : Fin (g + g) → ℤ_[p]) (Fin.castAdd g i) =
      if i = k then 1 else 0 := by
  rw [Pi.single_apply]
  congr 1
  exact propext ⟨fun h => Fin.castAdd_injective _ _ h, fun h => by rw [h]⟩

theorem nr_single_nn (g : ℕ) (i k : Fin g) :
    (Pi.single (Fin.natAdd g k) (1 : ℤ_[p]) : Fin (g + g) → ℤ_[p]) (Fin.natAdd g i) =
      if i = k then 1 else 0 := by
  rw [Pi.single_apply]
  congr 1
  exact propext ⟨fun h => Fin.natAdd_injective _ _ h, fun h => by rw [h]⟩

theorem stdAlternatingForm_single_natAdd (g : ℕ) (u : Fin (g + g) → ℤ_[p]) (k : Fin g) :
    stdAlternatingForm p g u (Pi.single (Fin.natAdd g k) 1) = u (Fin.castAdd g k) := by
  rw [stdAlternatingForm_apply, stdAlternatingFun]
  simp only [single_natAdd_apply_castAdd, nr_single_nn, mul_zero, sub_zero, mul_ite, mul_one]
  simp

theorem stdAlternatingForm_single_castAdd (g : ℕ) (u : Fin (g + g) → ℤ_[p]) (k : Fin g) :
    stdAlternatingForm p g u (Pi.single (Fin.castAdd g k) 1) = -u (Fin.natAdd g k) := by
  rw [stdAlternatingForm_apply, stdAlternatingFun]
  simp only [single_castAdd_apply_natAdd, nr_single_cc, mul_zero, zero_sub, mul_ite, mul_one]
  simp

theorem eq_zero_of_stdAlternatingForm_eq_zero (g : ℕ) {u : Fin (g + g) → ℤ_[p]} (h : ∀ v, stdAlternatingForm p g u v = 0) : u = 0 := by
  funext j
  induction j using Fin.addCases with
  | left i => have := h (Pi.single (Fin.natAdd g i) 1); rw [stdAlternatingForm_single_natAdd] at this; exact this
  | right i => have := h (Pi.single (Fin.castAdd g i) 1); rw [stdAlternatingForm_single_castAdd] at this; simpa using this

theorem exists_stdAlternatingForm_eq_dual (g : ℕ) (φ : Module.Dual ℤ_[p] (Fin (g + g) → ℤ_[p])) :
    ∃ u, ∀ v, stdAlternatingForm p g u v = φ v := by
  refine ⟨Fin.append (fun i => φ (Pi.single (Fin.natAdd g i) 1))
    (fun i => -φ (Pi.single (Fin.castAdd g i) 1)), fun v => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ φ v, Fin.sum_univ_add, stdAlternatingForm_apply, stdAlternatingFun,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.append_left, Fin.append_right, smul_eq_mul]
  have e1 : (fun j => if Fin.castAdd g i = j then (1 : ℤ_[p]) else 0) = Pi.single (Fin.castAdd g i) 1 := by
    funext j; rw [Pi.single_apply]; simp [eq_comm]
  have e2 : (fun j => if Fin.natAdd g i = j then (1 : ℤ_[p]) else 0) = Pi.single (Fin.natAdd g i) 1 := by
    funext j; rw [Pi.single_apply]; simp [eq_comm]
  rw [e1, e2]
  ring

theorem stdAlternatingForm_bijective (g : ℕ) : Function.Bijective (stdAlternatingForm p g) := by
  constructor
  · intro u u' h
    have : u - u' = 0 := eq_zero_of_stdAlternatingForm_eq_zero p g fun v => by
      rw [map_sub, LinearMap.sub_apply, h, sub_self]
    exact sub_eq_zero.mp this
  · intro φ
    obtain ⟨u, hu⟩ := exists_stdAlternatingForm_eq_dual p g φ
    exact ⟨u, LinearMap.ext hu⟩

theorem stdAlternatingForm_single_single (g : ℕ) (k : Fin g) :
    stdAlternatingForm p g (Pi.single (Fin.castAdd g k) 1) (Pi.single (Fin.natAdd g k) 1) = 1 := by
  rw [stdAlternatingForm_single_natAdd]; simp

end
end AbsoluteGrothendieck.UniformWeights.NormMap₂
