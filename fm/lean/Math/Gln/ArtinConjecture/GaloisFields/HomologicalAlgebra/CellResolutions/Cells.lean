import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CellResolutions.LeftTranslation
import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.FiniteCellComplex
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.IntegralCellResolution

section cells
variable {Γ : Type} [Group Γ] (m : ℕ → ℕ)

def Cell (Γ : Type) (m : ℕ → ℕ) : Type := Σ k : ℕ, Fin (m k) × Γ

def cm (k : ℕ) (p : Fin (m k) × Γ) : Cell Γ m := ⟨k, p⟩

theorem cm_inj (k : ℕ) : Function.Injective (cm (Γ := Γ) m k) := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

instance cact : MulAction Γ (Cell Γ m) where
  smul γ c := ⟨c.1, sm γ c.2⟩
  one_smul c := by
    obtain ⟨k, i, g⟩ := c
    show (⟨k, (i, 1 * g)⟩ : Cell Γ m) = ⟨k, (i, g)⟩
    rw [one_mul]
  mul_smul a b c := by
    obtain ⟨k, i, g⟩ := c
    show (⟨k, (i, a * b * g)⟩ : Cell Γ m) = ⟨k, (i, a * (b * g))⟩
    rw [mul_assoc]

theorem smul_cm (γ : Γ) (k : ℕ) (p : Fin (m k) × Γ) : γ • cm m k p = cm m k (sm γ p) := rfl

variable (dP : ∀ k, Fin (m (k + 1)) × Γ → (Fin (m k) × Γ →₀ ℤ)) (n : Fin (m 0) → ℤ) (j0 : Fin (m 0))

def dC : ∀ k, Fin (m (k + 1)) × Γ → (Fin (m k) × Γ →₀ ℂ)
  | 0 => fun p => Finsupp.linearCombination ℂ (th n j0) (cst (dP 0) p)
  | k + 1 => cst (dP (k + 1))

def dd : Cell Γ m → (Cell Γ m →₀ ℂ)
  | ⟨0, _⟩ => 0
  | ⟨k + 1, p⟩ => (dC m dP n j0 k p).mapDomain (cm m k)

theorem dd_cm_succ (k : ℕ) (p : Fin (m (k + 1)) × Γ) :
    dd m dP n j0 (cm m (k + 1) p) = (dC m dP n j0 k p).mapDomain (cm m k) := rfl

theorem dd_cm_zero (p : Fin (m 0) × Γ) : dd m dP n j0 (cm m 0 p) = 0 := rfl

theorem linearCombination_dd_mapDomain_succ (k : ℕ) (w : Fin (m (k + 1)) × Γ →₀ ℂ) :
    Finsupp.linearCombination ℂ (dd m dP n j0) (w.mapDomain (cm m (k + 1))) =
      (Finsupp.linearCombination ℂ (dC m dP n j0 k) w).mapDomain (cm m k) := by
  rw [Finsupp.linearCombination_mapDomain, ← lc_mapDomain]
  rfl

theorem linearCombination_dd_mapDomain_zero (w : Fin (m 0) × Γ →₀ ℂ) :
    Finsupp.linearCombination ℂ (dd m dP n j0) (w.mapDomain (cm m 0)) = 0 := by
  rw [Finsupp.linearCombination_mapDomain]
  have e : dd m dP n j0 ∘ cm m 0 = fun _ => 0 := funext fun p => rfl
  rw [e, Finsupp.linearCombination_apply]
  simp

theorem supp_cm (k : ℕ) (w : Fin (m k) × Γ →₀ ℂ) : ∀ c ∈ (w.mapDomain (cm m k)).support, c.1 = k := by
  intro c hc
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
  rfl

theorem deg_rep (k : ℕ) (z : Cell Γ m →₀ ℂ) (hz : ∀ c ∈ z.support, c.1 = k) :
    ∃ z' : Fin (m k) × Γ →₀ ℂ, z = z'.mapDomain (cm m k) := by
  refine ⟨z.comapDomain (cm m k) (cm_inj m k).injOn, ?_⟩
  refine (Finsupp.mapDomain_comapDomain (cm m k) (cm_inj m k) z ?_).symm
  intro c hc
  obtain ⟨k', p⟩ := c
  have h := hz _ hc
  simp only at h
  subst h
  exact ⟨p, rfl⟩

end cells
end ArtinGaloisProofs.IntegralCellResolution
