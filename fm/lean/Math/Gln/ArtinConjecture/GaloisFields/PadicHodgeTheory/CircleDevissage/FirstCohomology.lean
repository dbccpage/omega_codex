import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDevissage.CocycleSum
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.CircleQuotientDevissage
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (Polynomial ℤ_[p]) R]

theorem devissage_first_cohomology (hQt : ∀ y : AnnulusBaseChange p R, AnnulusBaseChangeX p R * y = 0 → y = 0)
    (hS : ∀ (r : R) (k : ℕ), ιQ p R r ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k → r ∈ Ideal.span {PolynomialVariableImage p R} ^ k)
    (hfix : ∀ (g : Γ p) (r : R), annulusBaseChangeAction p R g (ιQ p R r) = ιQ p R r)
    (hmul : ∀ (g h : Γ p) (y : AnnulusBaseChange p R), annulusBaseChangeAction p R (g * h) y = annulusBaseChangeAction p R g (annulusBaseChangeAction p R h y))
    {d : ℕ} {ρ : Γ p → Matrix (Fin d) (Fin d) R} {th : Γ p → R} {G'' : Subgroup (Γ p)} {a : ℕ}
    (hρm : ∀ g ∈ G'', ∀ h ∈ G'', ρ (g * h) = ρ g * ρ h) (hthm : ∀ g h : Γ p, th (g * h) = th g * th h)
    (hwc : ∀ (w : Fin d → AnnulusBaseChange p R) (k : ℕ), ∀ g₀ ∈ G'', ∀ᶠ g in 𝓝[(G'' : Set (Γ p))] g₀,
      tensorAnnulusAction p R ρ th g w - tensorAnnulusAction p R ρ th g₀ w ∈
        (Ideal.span {AnnulusBaseChangeX p R} ^ k) • (⊤ : Submodule (AnnulusBaseChange p R) (Fin d → AnnulusBaseChange p R)))
    [IsAdicComplete (Ideal.span {PolynomialVariableImage p R}) R] (hQH : IsHausdorff (Ideal.span {AnnulusBaseChangeX p R}) (AnnulusBaseChange p R))
    (hQP : IsPrecomplete (Ideal.span {AnnulusBaseChangeX p R}) (AnnulusBaseChange p R))
    (fin : ∀ y, Hyp G'' ρ th y → ∃ w : Fin d → AnnulusBaseChange p R, ∀ g ∈ G'', ∀ j,
      MemBaseAddPowIdeal (a + 1) (AnnulusBaseChangeX p R ^ a * y g j - (tensorAnnulusAction p R ρ th g w j - w j)))
    (y0 : Γ p → Fin d → AnnulusBaseChange p R) (hy0 : Hyp G'' ρ th y0) :
    ∃ W : Fin d → AnnulusBaseChange p R, ∀ g ∈ G'', ∀ j, ∃ r,
      AnnulusBaseChangeX p R ^ a * y0 g j - (tensorAnnulusAction p R ρ th g W j - W j) = ιQ p R r := by
  choose w y1 hy1 hrel using step hQt hS hfix hmul hρm hthm hwc fin
  let sq : ℕ → {y // Hyp G'' ρ th y} := fun t =>
    Nat.rec (motive := fun _ => {y // Hyp G'' ρ th y}) ⟨y0, hy0⟩ (fun _ s => ⟨y1 s.1 s.2, hy1 s.1 s.2⟩) t
  exact iter hS hfix hQH hQP (fun t => (sq t).1) (fun t => w (sq t).1 (sq t).2)
    (fun t g hg j => hrel (sq t).1 (sq t).2 g hg j)

end
end ArtinGaloisProofs.CircleQuotientDevissage
