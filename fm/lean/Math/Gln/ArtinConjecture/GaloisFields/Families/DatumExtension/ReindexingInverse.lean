import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.FixedPlaces
import Gln.ArtinConjecture.GaloisFields.Families.DatumTransport.ReindexedDatum
set_option autoImplicit false
open NumberField IsDedekindDomain
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt IsFrob)
open ArtinGalois.Fam (PlaceLiesAbove Lies Base Datum)
open LocalCorrespondence (lf)
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.DatumExtensionRelation

section bc
variable {B : Base} (D : Datum B) {F' : Fld} [NumberField F'] [IsTotallyReal F'] (h : D.F ≤ F')
  (hPl : ArtinGaloisProofs.rks_one.Places) (hspl : ∀ i n (P : Ideal Zb), Lies P (D.q i n) → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal F')

theorem q'_surj (i : Fin D.r) (n : ℕ) (v' : RamanujanSelberg.Pl F') (hv : PlaceLiesAbove v' (D.q i n)) :
    ∃ j, rho D F' j = i ∧ v' = q' D h hPl hspl j n := by
  refine ⟨finProdFinEquiv (i, (eqv D h hPl hspl i n).symm ⟨v', hv⟩), rho_eq D _ _, ?_⟩
  rw [q'_eq, Equiv.apply_symm_apply]

theorem exists_j {i : Fin D.r} {n : ℕ} {P : Ideal Zb} (hP : Lies P (D.q i n)) :
    ∃ j, rho D F' j = i ∧ Lies P (q' D h hPl hspl j n) := by
  obtain ⟨v', hv'⟩ := exists_place_lies_of_le h hP
  obtain ⟨j, hj, rfl⟩ := q'_surj D h hPl hspl i n v' (liesOver_of_lies hv' hP)
  exact ⟨j, hj, hv'⟩

variable (K' : Fld) [NumberField K'] (hEK : B.E ≤ K') (hFK : F' ≤ K') (hEF : B.E ⊓ F' = ⊥)
    (hK : ∀ P : Ideal Zb, DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D.K → DecompositionGroupAt P ⊓ Gal F' ≤ Gal K')

theorem hr_bcD_rho : ArtinGaloisProofs.rk_sk.LimitPrimesCompatible D (bcD D h hPl hspl K' hEK hFK hEF hK) h (rho D F') := by
  unfold ArtinGaloisProofs.rk_sk.LimitPrimesCompatible
  refine Filter.Eventually.of_forall fun n => ⟨fun j => ⟨extendedPrime_liesOver D h hPl hspl j n, (qt'_spec D h hPl hspl j n).2⟩,
    fun i v' hv => q'_surj D h hPl hspl i n v' hv, fun i P hP => hspl i n P hP,
    fun j e he => (unif'_spec D h hPl hspl j n).2 e he, ?_⟩
  intro j y y' t t' hy ht ht'
  exact lg'_eq D h hPl hspl j n y y' t t' hy ht ht'

end bc

theorem lvl_back {B : Base} (D₀ D : Datum B) (hF : D₀.F ≤ D.F) (ρ : Fin D.r → Fin D₀.r) (n m : ℕ) (hl : n ≤ m)
    (hmn : m = n)
    (H : (∀ i', PlaceLiesAbove (D.q i' n) (D₀.q (ρ i') m) ∧ PlaceLiesAbove (D.qt i' n) (D₀.qt (ρ i') m)) ∧
      (∀ i (v' : RamanujanSelberg.Pl D.F), PlaceLiesAbove v' (D₀.q i m) → ∃ i', ρ i' = i ∧ v' = D.q i' n) ∧
      (∀ i (P : Ideal Zb), Lies P (D₀.q i m) → DecompositionGroupAt P ⊓ Gal D₀.F ≤ Gal D.F) ∧
      (∀ i' (e : LocalCorrespondence.Ext (lf (D₀.q (ρ i') m)) (lf (D.q i' n))), ArtinGalois.Fam.EOv hF e →
        e.f (D₀.unif (ρ i') m) = D.unif i' n) ∧
      ∀ i' (y : 𝓞 D₀.F) (y' : 𝓞 D.F) (t : (𝓞 D₀.F ⧸ (D₀.q (ρ i') m).asIdeal)ˣ)
        (t' : (𝓞 D.F ⧸ (D.q i' n).asIdeal)ˣ), ((y' : D.F) : Qb) = ((y : D₀.F) : Qb) →
        (t : 𝓞 D₀.F ⧸ (D₀.q (ρ i') m).asIdeal) = Ideal.Quotient.mk _ y →
        (t' : 𝓞 D.F ⧸ (D.q i' n).asIdeal) = Ideal.Quotient.mk _ y' →
        D.lg i' n t' = ArtinGaloisProofs.rks_bad.red B.p hl (D₀.lg (ρ i') m t)) :
    (∀ i', PlaceLiesAbove (D.q i' n) (D₀.q (ρ i') n) ∧ PlaceLiesAbove (D.qt i' n) (D₀.qt (ρ i') n)) ∧
      (∀ i (v' : RamanujanSelberg.Pl D.F), PlaceLiesAbove v' (D₀.q i n) → ∃ i', ρ i' = i ∧ v' = D.q i' n) ∧
      (∀ i (P : Ideal Zb), Lies P (D₀.q i n) → DecompositionGroupAt P ⊓ Gal D₀.F ≤ Gal D.F) ∧
      (∀ i' (e : LocalCorrespondence.Ext (lf (D₀.q (ρ i') n)) (lf (D.q i' n))), ArtinGalois.Fam.EOv hF e →
        e.f (D₀.unif (ρ i') n) = D.unif i' n) ∧
      ∀ i' (y : 𝓞 D₀.F) (y' : 𝓞 D.F) (t : (𝓞 D₀.F ⧸ (D₀.q (ρ i') n).asIdeal)ˣ)
        (t' : (𝓞 D.F ⧸ (D.q i' n).asIdeal)ˣ), ((y' : D.F) : Qb) = ((y : D₀.F) : Qb) →
        (t : 𝓞 D₀.F ⧸ (D₀.q (ρ i') n).asIdeal) = Ideal.Quotient.mk _ y →
        (t' : 𝓞 D.F ⧸ (D.q i' n).asIdeal) = Ideal.Quotient.mk _ y' →
        D.lg i' n t' = D₀.lg (ρ i') n t := by
  subst hmn
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro i' y y' t t' a b c
  rw [h5 i' y y' t t' a b c, ArtinGaloisProofs.rks_bad.red_self]

theorem hr_of_hr_reindex {B : Base} (D₀ : Datum B) (φ : ℕ → ℕ) (hle : ∀ n, n ≤ φ n) (hinj : Function.Injective φ)
    (D : Datum B) (hF : D₀.F ≤ D.F) (ρ : Fin D.r → Fin D₀.r)
    (H : ArtinGaloisProofs.rk_sk.LimitPrimesCompatible (ArtinGaloisProofs.rks_bad.reidx D₀ φ hle hinj) D hF ρ) (hfix : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, φ n = n) :
    ArtinGaloisProofs.rk_sk.LimitPrimesCompatible D₀ D hF ρ := by
  unfold ArtinGaloisProofs.rk_sk.LimitPrimesCompatible at H ⊢
  filter_upwards [H, hfix] with n hn hfn
  exact lvl_back D₀ D hF ρ n (φ n) (hle n) hfn hn

end ArtinGaloisProofs.DatumExtensionRelation
