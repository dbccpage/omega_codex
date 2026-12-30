import Gln.ArtinConjecture.GaloisFields.Families.DatumTransport.ZModReduction
set_option autoImplicit false
open Filter NumberField
open ArtinGalois.Fam (Base Datum)
noncomputable section
namespace ArtinGaloisProofs.rks_bad

variable {B : Base}

theorem lvl_key (D₀ D : Datum B) (hF : D₀.F ≤ D.F) (ρ : Fin D.r → Fin D₀.r) (n m : ℕ) (hl : n ≤ m) (hmn : m = n)
    (H : (∀ (i' : Fin D.r), ArtinGalois.Fam.PlaceLiesAbove (D.q i' n) (D₀.q (ρ i') n) ∧ ArtinGalois.Fam.PlaceLiesAbove (D.qt i' n) (D₀.qt (ρ i') n)) ∧
        (∀ (i : Fin D₀.r) (v' : RamanujanSelberg.Pl ↥D.F), ArtinGalois.Fam.PlaceLiesAbove v' (D₀.q i n) → ∃ i', ρ i' = i ∧ v' = D.q i' n) ∧
          (∀ (i : Fin D₀.r) (P : Ideal DworkFamily.St.Zb),
              ArtinGalois.Fam.Lies P (D₀.q i n) → DworkFamily.St.DecompositionGroupAt P ⊓ DworkFamily.St.Gal D₀.F ≤ DworkFamily.St.Gal D.F) ∧
            (∀ (i' : Fin D.r) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D₀.q (ρ i') n)) (LocalCorrespondence.lf (D.q i' n))),
                ArtinGalois.Fam.EOv hF e → e.f (D₀.unif (ρ i') n) = D.unif i' n) ∧
              ∀ (i' : Fin D.r) (y : 𝓞 ↥D₀.F) (y' : 𝓞 ↥D.F) (t : (𝓞 ↥D₀.F ⧸ (D₀.q (ρ i') n).asIdeal)ˣ)
                (t' : (𝓞 ↥D.F ⧸ (D.q i' n).asIdeal)ˣ),
                ((y' : D.F) : DworkFamily.St.Qb) = ((y : D₀.F) : DworkFamily.St.Qb) →
                  (t : 𝓞 ↥D₀.F ⧸ (D₀.q (ρ i') n).asIdeal) = (Ideal.Quotient.mk (D₀.q (ρ i') n).asIdeal) y →
                    (t' : 𝓞 ↥D.F ⧸ (D.q i' n).asIdeal) = (Ideal.Quotient.mk (D.q i' n).asIdeal) y' →
                      (D.lg i' n) t' = (D₀.lg (ρ i') n) t) :
      (∀ (i' : Fin D.r), ArtinGalois.Fam.PlaceLiesAbove (D.q i' m) (D₀.q (ρ i') n) ∧ ArtinGalois.Fam.PlaceLiesAbove (D.qt i' m) (D₀.qt (ρ i') n)) ∧
        (∀ (i : Fin D₀.r) (v' : RamanujanSelberg.Pl ↥D.F), ArtinGalois.Fam.PlaceLiesAbove v' (D₀.q i n) → ∃ i', ρ i' = i ∧ v' = D.q i' m) ∧
          (∀ (i : Fin D₀.r) (P : Ideal DworkFamily.St.Zb),
              ArtinGalois.Fam.Lies P (D₀.q i n) → DworkFamily.St.DecompositionGroupAt P ⊓ DworkFamily.St.Gal D₀.F ≤ DworkFamily.St.Gal D.F) ∧
            (∀ (i' : Fin D.r) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D₀.q (ρ i') n)) (LocalCorrespondence.lf (D.q i' m))),
                ArtinGalois.Fam.EOv hF e → e.f (D₀.unif (ρ i') n) = D.unif i' m) ∧
              ∀ (i' : Fin D.r) (y : 𝓞 ↥D₀.F) (y' : 𝓞 ↥D.F) (t : (𝓞 ↥D₀.F ⧸ (D₀.q (ρ i') n).asIdeal)ˣ)
                (t' : (𝓞 ↥D.F ⧸ (D.q i' m).asIdeal)ˣ),
                ((y' : D.F) : DworkFamily.St.Qb) = ((y : D₀.F) : DworkFamily.St.Qb) →
                  (t : 𝓞 ↥D₀.F ⧸ (D₀.q (ρ i') n).asIdeal) = (Ideal.Quotient.mk (D₀.q (ρ i') n).asIdeal) y →
                    (t' : 𝓞 ↥D.F ⧸ (D.q i' m).asIdeal) = (Ideal.Quotient.mk (D.q i' m).asIdeal) y' →
                      red B.p hl ((D.lg i' m) t') = (D₀.lg (ρ i') n) t := by
  subst hmn
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro i' y y' t t' a b c
  rw [red_self, h5 i' y y' t t' a b c]

theorem hr_reindex (D₀ D : Datum B) (h : ℕ → ℕ) (hle : ∀ n, n ≤ h n) (hinj : Function.Injective h)
    (hF : D₀.F ≤ D.F) (ρ : Fin D.r → Fin D₀.r) (hHR : ArtinGaloisProofs.rk_sk.LimitPrimesCompatible D₀ D hF ρ)
    (hfix : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, h n = n) : ArtinGaloisProofs.rk_sk.LimitPrimesCompatible D₀ (reidx D h hle hinj) hF ρ := by
  unfold ArtinGaloisProofs.rk_sk.LimitPrimesCompatible at hHR ⊢
  filter_upwards [hHR, hfix] with n hn hfn
  exact lvl_key D₀ D hF ρ n (h n) (hle n) hfn hn

end ArtinGaloisProofs.rks_bad
