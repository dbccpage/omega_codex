import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

variable {n' : Type} [Fintype n'] [DecidableEq n'] (f : n ≃ n')

omit [DecidableEq n] [DecidableEq n']

section ring
variable {R : Type*} [CommRing R]

theorem pairing_comp_equiv (y z : n' ⊕ n' → R) :
    pairing (y ∘ f.sumCongr f) (z ∘ f.sumCongr f) = pairing y z := Fintype.sum_equiv f _ _ fun _ => rfl

theorem splitForm_comp_equiv (y : n' ⊕ n' → R) : splitForm (y ∘ f.sumCongr f) = splitForm y :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem reindex_mulVec_comp (u : Matrix n n R) (y : n' → R) : (reindex f f u *ᵥ y) ∘ f = u *ᵥ y ∘ f := by
  ext
  simp [submatrix_mulVec_equiv]

theorem IsSimilitude.reindex {ν : Rˣ} {u : Matrix (n ⊕ n) (n ⊕ n) R} (h : IsSimilitude ν u) :
    IsSimilitude ν (reindex (f.sumCongr f) (f.sumCongr f) u) where
  pairing_eq y z := by simp only [← pairing_comp_equiv f, reindex_mulVec_comp, h.pairing_eq]
  two_dvd y := by simp only [← splitForm_comp_equiv f, reindex_mulVec_comp, h.two_dvd]

end ring

theorem act_reindex (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (y : n' ⊕ n' → ℚ_[p]) :
    act (reindex (f.sumCongr f) (f.sumCongr f) u) y ∘ f.sumCongr f = act u (y ∘ f.sumCongr f) :=
  reindex_mulVec_comp (f.sumCongr f) (u.map ((↑) : ℤ_[p] → ℚ_[p])) y

omit [Fintype n] [Fintype n'] in
theorem reindex_mem_upperHalfSpace {τ : Matrix n n ℂ} (h : τ ∈ upperHalfSpace n) :
    reindex f f τ ∈ upperHalfSpace n' := ⟨h.1.submatrix _, h.2.submatrix f.symm.injective⟩

theorem theta_reindex (τ : Matrix n n ℂ) (y : n' ⊕ n' → ℚ_[p]) :
    theta (reindex f f τ) y = theta τ (y ∘ f.sumCongr f) := by
  rw [theta, ← (f.arrowCongr (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  simp [dotProduct, mulVec, ← f.sum_comp]

variable {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ}

theorem HasPeriod.reindex {τ u} (h : HasPeriod ψ ϑ τ u) : HasPeriod ψ (fun y => ϑ (y ∘ f.sumCongr f))
    (reindex f f τ) (reindex (f.sumCongr f) (f.sumCongr f) u) :=
  ⟨reindex_mem_upperHalfSpace f h.mem, h.marking.imp fun _ k => ⟨k.1.reindex f, k.2⟩,
    h.eq.imp fun κ k y => by rw [theta_reindex, act_reindex, k]⟩

theorem IsThetaNull.reindex (h : IsThetaNull ψ ϑ) : IsThetaNull ψ fun y => ϑ (y ∘ f.sumCongr f) :=
  let ⟨_, _, k⟩ := h
  ⟨_, _, k.reindex f⟩

end MainClauses.AnabelianReciprocity.Forms.Siegel
