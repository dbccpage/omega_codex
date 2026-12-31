import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDevissage.CocycleStep
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.CircleQuotientDevissage
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (Polynomial ℤ_[p]) R]

section Iter
variable (hS : ∀ (r : R) (k : ℕ), ιQ p R r ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k → r ∈ Ideal.span {PolynomialVariableImage p R} ^ k)
  (hfix : ∀ (g : Γ p) (r : R), annulusBaseChangeAction p R g (ιQ p R r) = ιQ p R r)
  {d : ℕ} {ρ : Γ p → Matrix (Fin d) (Fin d) R} {th : Γ p → R} {G'' : Subgroup (Γ p)} {a : ℕ}

include hS hfix in
theorem iter [IsAdicComplete (Ideal.span {PolynomialVariableImage p R}) R] (hQH : IsHausdorff (Ideal.span {AnnulusBaseChangeX p R}) (AnnulusBaseChange p R))
    (hQP : IsPrecomplete (Ideal.span {AnnulusBaseChangeX p R}) (AnnulusBaseChange p R))
    (Y : ℕ → Γ p → Fin d → AnnulusBaseChange p R) (ws : ℕ → Fin d → AnnulusBaseChange p R)
    (hrel : ∀ t, ∀ g ∈ G'', ∀ j, ∃ r, AnnulusBaseChangeX p R ^ a * Y t g j - (tensorAnnulusAction p R ρ th g (ws t) j - ws t j) =
      ιQ p R r + AnnulusBaseChangeX p R ^ (a + 1) * Y (t + 1) g j) :
    ∃ W : Fin d → AnnulusBaseChange p R, ∀ g ∈ G'', ∀ j, ∃ r,
      AnnulusBaseChangeX p R ^ a * Y 0 g j - (tensorAnnulusAction p R ρ th g W j - W j) = ιQ p R r := by
  set WT : ℕ → Fin d → AnnulusBaseChange p R := fun T => ∑ t ∈ Finset.range T, AnnulusBaseChangeX p R ^ t • ws t with hWT
  have WT_succ' : ∀ T, WT (T + 1) = WT T + AnnulusBaseChangeX p R ^ T • ws T := fun T => by
    simp only [hWT, Finset.sum_range_succ]
  have WT_succ : ∀ T j, WT (T + 1) j = WT T j + AnnulusBaseChangeX p R ^ T * ws T j := fun T j => by
    rw [WT_succ']; rfl
  have WT_zero : WT 0 = 0 := by simp [hWT]
  have hannulusActionSucc : ∀ g T j, tensorAnnulusAction p R ρ th g (WT (T + 1)) j =
      tensorAnnulusAction p R ρ th g (WT T) j + AnnulusBaseChangeX p R ^ T * tensorAnnulusAction p R ρ th g (ws T) j := fun g T j => by
    rw [WT_succ', ArtinGaloisProofs.thm4.tensorAnnulusAction_add, ArtinGaloisProofs.thm4.tensorAnnulusAction_smulX hfix]; rfl
  have inv : ∀ T, ∀ g ∈ G'', ∀ j, ∃ r, AnnulusBaseChangeX p R ^ a * Y 0 g j - (tensorAnnulusAction p R ρ th g (WT T) j - WT T j) -
      AnnulusBaseChangeX p R ^ T * (AnnulusBaseChangeX p R ^ a * Y T g j) = ιQ p R r := by
    intro T
    induction T with
    | zero => intro g hg j; refine ⟨0, ?_⟩; rw [WT_zero, tensorAnnulusAction_zero]; simp
    | succ T ih =>
      intro g hg j
      obtain ⟨r, hr⟩ := ih g hg j
      obtain ⟨r', hr'⟩ := hrel T g hg j
      refine ⟨r + PolynomialVariableImage p R ^ T * r', ?_⟩
      rw [WT_succ, hannulusActionSucc, map_add, map_mul, map_pow, ιQ_X]
      linear_combination hr + AnnulusBaseChangeX p R ^ T * hr'
  have cauchy : ∀ j, ∀ {m n : ℕ}, m ≤ n →
      WT m j ≡ WT n j [SMOD (Ideal.span {AnnulusBaseChangeX p R} ^ m • ⊤ : Submodule (AnnulusBaseChange p R) (AnnulusBaseChange p R))] := by
    intro j m n hmn
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [WT_succ]
      have e : WT m j - (WT n j + AnnulusBaseChangeX p R ^ n * ws n j) = (WT m j - WT n j) - AnnulusBaseChangeX p R ^ n * ws n j := by ring
      rw [e]
      exact sub_mem ih (Ideal.pow_le_pow_right hmn ((mem_pow_iff _ _ _).2 ⟨_, rfl⟩))
  choose W hW using fun j => IsPrecomplete.prec hQP (cauchy j)
  refine ⟨W, fun g hg j => closed hS hQH _ fun T => ?_⟩
  obtain ⟨r, hr⟩ := inv T g hg j
  have hT : ∀ i, W i - WT T i ∈ Ideal.span {AnnulusBaseChangeX p R} ^ T := fun i => by
    have := hW i T
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at this
    rw [← neg_sub]; exact neg_mem this
  choose V hV using fun i => (mem_pow_iff _ _ _).1 (hT i)
  have hWv : W = WT T + AnnulusBaseChangeX p R ^ T • V := funext fun i => by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hV i
  have hA : tensorAnnulusAction p R ρ th g W j = tensorAnnulusAction p R ρ th g (WT T) j + AnnulusBaseChangeX p R ^ T * tensorAnnulusAction p R ρ th g V j := by
    rw [hWv, ArtinGaloisProofs.thm4.tensorAnnulusAction_add, ArtinGaloisProofs.thm4.tensorAnnulusAction_smulX hfix]; rfl
  refine ⟨r, (mem_pow_iff _ _ _).2 ⟨AnnulusBaseChangeX p R ^ a * Y T g j - tensorAnnulusAction p R ρ th g V j + V j, ?_⟩⟩
  rw [hA]
  linear_combination hr + hV j
end Iter

end
end ArtinGaloisProofs.CircleQuotientDevissage
