import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.Effacement.Main
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev}

theorem heckeFamily_isAdmissibleFamily (H : Hyp Th n) {h : MvPolynomial (HVar p (n + 2)) ℤ} (ok : ∀ v ∈ h.vars, v.Ok S ∧ v.Ok T) :
    Fam.Ok Th (heckeFam F Th h) S T := ArtinAllFieldsProofs.EffacementAlongTower.heckeFamily_isAdmissibleFamily H ok

theorem Site.efface (H : Hyp Th n) (σ : Site Th n A S) (hc : Mode Th n c) [IsLocalRing R] [IsArtinianRing R] [Algebra O R]
    {y : σ.𝒜.A →ₐ[O] R} (hy : σ.IsPoint c y) {d} (hd : d ∈ Der y.toRingHom ∅) {V : Option (Place p)}
    (hV : IsMarked (σ.𝒜.P.map y) (σ.𝒜.P.map d) V) (B : F.Lev) :
    ∃ (F' : Fld E) (T : F.Lev), Layer S 0 F' ∧ S ≤ T ∧ (∀ w ∈ T, w ∈ B → w ∈ S) ∧ UnramOutside F.G F'.G T.set ∧
      Sees S (σ.𝒜.P.map d) V F' ∧
      ∀ {ι : Type} [Fintype ι] (G : ι → Coef p n) (h : ι → MvPolynomial (HVar p (n + 2)) ℤ) (m e : ℕ), (∀ i, (G i).IsSupportedOnFieldGroup F') →
        (∀ i, ∀ v ∈ (h i).vars, v.Ok S ∧ v.Ok T ∧ v.place.Split F.G F'.G) →
        (∀ (K : Fld E) (U : K.Lev) (τ : Site Th n A U), Layer S 0 K → F' ≤ K → S.set ⊆ U.set → U.set ⊆ T.set →
          (∀ i, τ.Ord m (heckeFam K Th (h i))) ∧ (p : τ.Γ.C) ^ e ∣ τ.form m G fun i => heckeFam K Th (h i)) →
        ∀ s, σ.IsSym e c (σ.form m G fun i => heckeFam F Th (h i)) s → d s = 0 := ArtinAllFieldsProofs.EffacementAlongTower.efface H σ hc hy hd hV B

end ArtinAllFields.EisensteinLadder
