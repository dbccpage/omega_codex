import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDevissage.FiniteLevel
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.CircleQuotientDevissage
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (Polynomial ℤ_[p]) R]

theorem tensorAnnulusAction_sub {d : ℕ} (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R) (g : Γ p) (v w : Fin d → AnnulusBaseChange p R) :
    tensorAnnulusAction p R ρ th g (v - w) = tensorAnnulusAction p R ρ th g v - tensorAnnulusAction p R ρ th g w :=
  map_sub (ArtinGaloisProofs.thm4.ρV ρ th g) v w

theorem tensorAnnulusAction_zero {d : ℕ} (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R) (g : Γ p) :
    tensorAnnulusAction p R ρ th g 0 = 0 :=
  map_zero (ArtinGaloisProofs.thm4.ρV ρ th g)

section Dev
variable (hQt : ∀ y : AnnulusBaseChange p R, AnnulusBaseChangeX p R * y = 0 → y = 0)
  (hS : ∀ (r : R) (k : ℕ), ιQ p R r ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k → r ∈ Ideal.span {PolynomialVariableImage p R} ^ k)
  (hfix : ∀ (g : Γ p) (r : R), annulusBaseChangeAction p R g (ιQ p R r) = ιQ p R r)

include hfix in
theorem tensorAnnulusAction_toTensorAnnulus_mem {d : ℕ} (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R) (g : Γ p) (u : Fin d → R)
    (j : Fin d) : ∃ r, tensorAnnulusAction p R ρ th g (toTensorAnnulus p R u) j = ιQ p R r :=
  ⟨twistedMatrixAction p R ρ th g u j, by rw [ArtinGaloisProofs.thm4.tensorAnnulusAction_toTensorAnnulus hfix]; rfl⟩

variable {d : ℕ} {ρ : Γ p → Matrix (Fin d) (Fin d) R} {th : Γ p → R} {G'' : Subgroup (Γ p)} {a : ℕ}

include hQt hS hfix in
theorem invariants_mem_range_devissage [IsAdicComplete (Ideal.span {PolynomialVariableImage p R}) R] (hQH : IsHausdorff (Ideal.span {AnnulusBaseChangeX p R}) (AnnulusBaseChange p R))
    (fin : ∀ w : Fin d → AnnulusBaseChange p R, (∀ g ∈ G'', ∀ j, MemBaseAddPowIdeal (a + 1) (tensorAnnulusAction p R ρ th g w j - w j)) →
      ∀ j, MemBaseAddPowIdeal (a + 1) (AnnulusBaseChangeX p R ^ a * w j))
    (w : Fin d → AnnulusBaseChange p R) (hw : ∀ g ∈ G'', ∀ j, ∃ r, tensorAnnulusAction p R ρ th g w j - w j = ιQ p R r) (j : Fin d) :
    ∃ r, w j = ιQ p R r := by
  have key : ∀ (k : ℕ) (w : Fin d → AnnulusBaseChange p R), (∀ g ∈ G'', ∀ j, ∃ r, tensorAnnulusAction p R ρ th g w j - w j = ιQ p R r) →
      ∀ j, MemBaseAddPowIdeal k (w j) := by
    intro k
    induction k with
    | zero => intro w _ j; exact memBaseAddPowIdeal_zero _
    | succ k ih =>
      intro w hw
      have h1 : ∀ j, MemBaseAddPowIdeal 1 (w j) := fun j => memBaseAddPowIdeal_of_X_pow_mul hQt hS a 1 _ (fin w (fun g hg j => by
        obtain ⟨r, hr⟩ := hw g hg j; rw [hr]; exact memBaseAddPowIdeal_base _ _) j)
      choose s hs using h1
      choose q hq using fun j => (mem_pow_iff _ _ _).1 (hs j)
      have hwj : ∀ j, w j = ιQ p R (s j) + AnnulusBaseChangeX p R ^ 1 * q j := fun j => by linear_combination hq j
      have hwq : w = toTensorAnnulus p R s + AnnulusBaseChangeX p R ^ 1 • q := funext fun j => by
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwj j]; rfl
      have hq' : ∀ g ∈ G'', ∀ j, ∃ r, tensorAnnulusAction p R ρ th g q j - q j = ιQ p R r := by
        intro g hg j
        obtain ⟨r, hr⟩ := hw g hg j
        obtain ⟨r2, hr2⟩ := tensorAnnulusAction_toTensorAnnulus_mem hfix ρ th g s j
        have h4 : tensorAnnulusAction p R ρ th g w j = ιQ p R r2 + AnnulusBaseChangeX p R ^ 1 * tensorAnnulusAction p R ρ th g q j := by
          rw [hwq, ArtinGaloisProofs.thm4.tensorAnnulusAction_add, Pi.add_apply, hr2, ArtinGaloisProofs.thm4.tensorAnnulusAction_smulX hfix, Pi.smul_apply, smul_eq_mul]
        have e : AnnulusBaseChangeX p R ^ 1 * (tensorAnnulusAction p R ρ th g q j - q j) = ιQ p R (r - r2 + s j) := by
          rw [map_add, map_sub]; linear_combination hr - h4 + hwj j
        exact div0 hQt hS 1 _ _ e
      intro j
      have := memBaseAddPowIdeal_add (memBaseAddPowIdeal_base (k + 1) (s j)) (memBaseAddPowIdeal_X_mul (ih q hq' j))
      rwa [← pow_one (AnnulusBaseChangeX p R), ← hwj j] at this
  exact closed hS hQH (w j) fun k => key k w hw j
end Dev

end
end ArtinGaloisProofs.CircleQuotientDevissage
