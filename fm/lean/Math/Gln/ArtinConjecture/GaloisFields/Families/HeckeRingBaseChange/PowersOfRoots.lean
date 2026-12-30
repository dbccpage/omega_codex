import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.ConstantSequenceOfPlaces
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter Polynomial
open scoped NumberField
noncomputable section
namespace ArtinGaloisProofs.ModelBaseChange
variable {B : ArtinGalois.Fam.Base}

theorem powRoots_map {R R' : Type} [CommRing R] [CommRing R'] (σ : R →+* R') {N f : ℕ} {P Q : R[X]}
    (h : ArtinGalois.Fam.PowRoots N f P Q) : ArtinGalois.ReciprocityTheoremAssembly.PowRoots N f (P.map σ) (Q.map σ) := by
  intro L _ _ y
  obtain ⟨α, h1, h2⟩ := h L (y.comp σ)
  exact ⟨α, by rw [Polynomial.map_map]; exact h1, by rw [Polynomial.map_map]; exact h2⟩

theorem card_eq_resDeg {D : ArtinGalois.Fam.Datum B} {S : Setting B.p}
    (hK : ∀ g, g ∈ S.K ↔ toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal D.K) {w : Place B.p} {v : QPlace} {g : 𝔾 B.p}
    (hw : w = g • Place.ofQ B.p v) (hI : Set.BijOn (toAbsoluteGalois B.p) w.I v.I)
    (hF : ∀ φ, w.IsFrobQ φ → v.IsFrob (toAbsoluteGalois B.p φ)) :
    Nat.card (𝓞 D.K ⧸ Ideal.under (𝓞 D.K) v.ideal) = v.char ^ w.resDeg S.K := by
  obtain ⟨f, -, hf⟩ := AutomorphyLiftingStatement.card_pow (k := D.K) inferInstance v.isMaximal v.char_prime v.char_mem
  rw [hf, resDeg_eq hw hI hF S.K D.K hK hf]

theorem H_at {D : ArtinGalois.Fam.Datum B} [ArtinGalois.Fam.CanP] {c : ArtinGalois.Fam.Coef B} {𝔊 : ArtinGalois.Fam.Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ} {S : Setting B.p} {k : ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂ B.p} {m : ℕ} {e : ArtinGalois.ReciprocityTheoremAssembly.WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c}
    {X : ArtinGalois.ReciprocityTheoremAssembly.Fam S k m} (l : ArtinGalois.ReciprocityTheoremAssembly.IsFam 𝓕 e X) (hK : ∀ g, g ∈ S.K ↔ toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal D.K)
    {w : Place B.p} (hT : ArtinGalois.ReciprocityTheoremAssembly.Tame w) (hl : w ∉ X.lev) {v : QPlace} {g : 𝔾 B.p} (hg : toAbsoluteGalois B.p g = 1)
    (hw : w = g • Place.ofQ B.p v) :
    X.H w = (𝓕.FamilyHeckePolynomial fun _ => ArtinGaloisProofs.DescentsExistUnique.plU D.K v.ideal).map l.eT.symm.toRingHom := by
  have hSR : w ∉ ArtinGalois.Fam.FamilyThroughAnchor.SR D := fun h => hl ((l.lev w).2 ⟨hT, h⟩)
  have hv := ofQ_notMem_SR_of_smul_notMem D hg hw hSR
  have hnp : Place.ofQ B.p v ∉ pPlaces B.p := by
    intro h; apply hT.2; show w.char = _; rw [hw, Place.char_smul]; exact h
  have hmov : ¬ (Place.ofQ B.p v).IsMoving := by
    rw [← Place.isMoving_smul (g := g), ← hw]; exact fun h => h hT.1
  have hX : X.H w = X.H (Place.ofQ B.p v) := by
    rw [hw]
    refine X.H_smul _ ?_ g ((hK g).2 (by rw [hg]; exact one_mem _))
    rintro ((h | h) | h)
    · exact hnp h
    · exact hmov (S.R_deep _ h).1
    · exact hv ((l.lev _).1 h).2
  have hH := l.H (fun _ => v) (fun _ => ArtinGaloisProofs.DescentsExistUnique.plU D.K v.ideal)
    (fun _ => ArtinGaloisProofs.DescentsExistUnique.lies_place_under v.ideal) (off_const D hv (ArtinGaloisProofs.DescentsExistUnique.lies_place_under v.ideal))
  rw [hX, ← hH, Polynomial.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Polynomial.map_id]
  rfl

theorem pow_part [ArtinGalois.Fam.CanP] (hin : ArtinGalois.ReciprocityTheoremAssembly.SIn) {D D' : ArtinGalois.Fam.Datum B} {c : ArtinGalois.Fam.Coef B}
    {𝔊 : ArtinGalois.Fam.Loci D c} {𝔊' : ArtinGalois.Fam.Loci D' c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ}
    {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ} {𝓕' : ArtinGalois.Fam.FamilyThroughAnchor 𝔊' φ'} {S S' : Setting B.p} {k : ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂ B.p} {m m' : ℕ}
    {e : ArtinGalois.ReciprocityTheoremAssembly.WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c} {e' : ArtinGalois.ReciprocityTheoremAssembly.WeightAlgebra k m' ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c}
    {X : ArtinGalois.ReciprocityTheoremAssembly.Fam S k m} {X' : ArtinGalois.ReciprocityTheoremAssembly.Fam S' k m'} (l : ArtinGalois.ReciprocityTheoremAssembly.IsFam 𝓕 e X) (l' : ArtinGalois.ReciprocityTheoremAssembly.IsFam 𝓕' e' X')
    (hK : ∀ g, g ∈ S.K ↔ toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal D.K) (hK' : ∀ g, g ∈ S'.K ↔ toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal D'.K)
    {s : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c →+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c} {t : 𝓕'.TT →+* 𝓕.TT} (ht : ArtinGalois.Fam.IsHeckeRootPowerMap 𝓕' 𝓕 s t) :
    ∀ w, ArtinGalois.ReciprocityTheoremAssembly.Tame w → w ∉ X.lev → w ∉ X'.lev → ∀ f, w.resDeg S'.K = f * w.resDeg S.K →
      ArtinGalois.ReciprocityTheoremAssembly.PowRoots B.p f (X.H w) ((X'.H w).map ((l.eT.symm.toRingHom.comp t).comp l'.eT.toRingHom)) := by
  intro w hT hl hl' f hf
  obtain ⟨v, -, ⟨g, hg, hw⟩, -, hI, hF⟩ := hin.Place_IsFixed_exists_qPlace hT.1
  have hSR : w ∉ ArtinGalois.Fam.FamilyThroughAnchor.SR D := fun h => hl ((l.lev w).2 ⟨hT, h⟩)
  have hSR' : w ∉ ArtinGalois.Fam.FamilyThroughAnchor.SR D' := fun h => hl' ((l'.lev w).2 ⟨hT, h⟩)
  have hl0 : ArtinGalois.Fam.Lies v.ideal (ArtinGaloisProofs.DescentsExistUnique.plU D.K v.ideal) := ArtinGaloisProofs.DescentsExistUnique.lies_place_under v.ideal
  have hl0' : ArtinGalois.Fam.Lies v.ideal (ArtinGaloisProofs.DescentsExistUnique.plU D'.K v.ideal) := ArtinGaloisProofs.DescentsExistUnique.lies_place_under v.ideal
  have hOff := off_const D (ofQ_notMem_SR_of_smul_notMem D hg hw hSR) hl0
  have hOff' := off_const D' (ofQ_notMem_SR_of_smul_notMem D' hg hw hSR') hl0'
  have hr := card_eq_resDeg (D := D) hK hw hI hF
  have hr' := card_eq_resDeg (D := D') hK' hw hI hF
  have hov : ArtinGalois.Fam.LiesOverWithResidueDegree (ArtinGaloisProofs.DescentsExistUnique.plU D'.K v.ideal) (ArtinGaloisProofs.DescentsExistUnique.plU D.K v.ideal) f := by
    refine ⟨⟨v.ideal, v.isMaximal, rfl, rfl⟩, ?_⟩
    rw [ArtinGaloisProofs.DescentsExistUnique.norm_lies hl0', ArtinGaloisProofs.DescentsExistUnique.norm_lies hl0]
    show Nat.card (𝓞 D'.K ⧸ Ideal.under (𝓞 D'.K) v.ideal) = Nat.card (𝓞 D.K ⧸ Ideal.under (𝓞 D.K) v.ideal) ^ f
    rw [hr', hr, hf, ← pow_mul, mul_comm]
  have hp := ht.2 (fun _ => ArtinGaloisProofs.DescentsExistUnique.plU D'.K v.ideal) (fun _ => ArtinGaloisProofs.DescentsExistUnique.plU D.K v.ideal) f hOff' hOff
    (Filter.Eventually.of_forall fun _ => hov)
  have key := powRoots_map l.eT.symm.toRingHom hp
  rw [Polynomial.map_map] at key
  rw [H_at l hK hT hl hg hw, H_at l' hK' hT hl' hg hw, Polynomial.map_map]
  have e2 : ((l.eT.symm.toRingHom.comp t).comp l'.eT.toRingHom).comp l'.eT.symm.toRingHom =
      l.eT.symm.toRingHom.comp t := by
    ext x; simp
  rw [e2]
  exact key

end ArtinGaloisProofs.ModelBaseChange
