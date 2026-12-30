import Gln.ArtinConjecture.GaloisFields.Families.BaseChangePeriods.HeckeCombination
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter Polynomial
open scoped Classical NumberField
noncomputable section
namespace ArtinGaloisProofs.rk_l6
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef Loci FamilyThroughAnchor CanP Lies PlaceLiesAbove Off DatumLiesOver)

variable [CanP] {B : Base}

set_option maxHeartbeats 800000 in
theorem baseChange_unique (hB : FamilyBaseChangeExistsUnique) (fin : FIn) (Δ : FamilySystemData B) {D D' : Datum B} {A : ArtinGalois.Fam.F0 D} {A' : ArtinGalois.Fam.F0 D'} (L : DatumLiesOver D D')
    {c : Coef B} {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} {𝔊 : Loci D c} {𝔊' : Loci D' c}
    (𝓕 : FamilyThroughAnchor 𝔊 φ) (𝓕' : FamilyThroughAnchor 𝔊' φ') (hg : BelongsToGroundField Δ A) (hg' : BelongsToGroundField Δ A') (hs : ArtinGalois.Fam.Seed A c φ) (hs' : ArtinGalois.Fam.Seed A' c φ')
    (f0 : 𝓕'.TT →+* 𝓕.TT) (hf0 : ArtinGalois.Fam.IsFamilyBaseChangeMap 𝓕' 𝓕 L f0)
    {S : Finset (RamanujanSelberg.Pl D.F)} {h : D.S0 ⊆ S} {hq} {nn} {hnn} {φ1 : RamanujanSelberg.G D.K D.N → ℂ} {𝔊1 : Loci (D.lev S h hq nn hnn) c}
    (𝓕1 : FamilyThroughAnchor 𝔊1 φ1) (f1 : 𝓕'.TT →+* 𝓕1.TT) (hf1 : ArtinGalois.Fam.IsHeckeRootPowerMap 𝓕' 𝓕1 (L.sm c) f1)
    (e : 𝓕1.TT ≃+* 𝓕.TT) (he : ∀ s : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c, e (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (D.lev S h hq nn hnn) c) _ s) = algebraMap _ _ s)
    (heH : ∀ w, Off (D.lev S h hq nn hnn) w → (𝓕1.FamilyHeckePolynomial w).map e.toRingHom = 𝓕.FamilyHeckePolynomial w) :
    e.toRingHom.comp f1 = f0 := by
  obtain ⟨t₀, ht₀, huniq⟩ := hB fin B Δ D D' A A' L c φ φ' 𝔊 𝔊' 𝓕 𝓕' hg hg' hs hs'
  set M : ℕ := B.p * ∏ s ∈ S, Ideal.absNorm s.asIdeal with hM
  have hM0 : M ≠ 0 := by
    refine mul_ne_zero B.fp.out.ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => ?_)
    exact fun h0 => s.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  let Z : Set (RamanujanSelberg.Pl D.K) := {w | w.asIdeal ∣ Ideal.span {(M : 𝓞 D.K)}}
  have hZ : Z.Finite := Ideal.finite_factors (by simpa [Ideal.span_singleton_eq_bot] using hM0)
  have good : ∀ w ∉ Z, (B.p : 𝓞 D.K) ∉ w.asIdeal ∧ ¬ D.LiesAbovePlaceSet₂ (S : Set (RamanujanSelberg.Pl D.F)) w := by
    intro w hw
    have hw' : (M : 𝓞 D.K) ∉ w.asIdeal := fun h => hw (Ideal.dvd_span_singleton.2 h)
    refine ⟨fun h => hw' ?_, fun ⟨s, hs, ho⟩ => hw' ?_⟩
    · rw [hM, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ h
    · rw [hM, Nat.cast_mul, Nat.cast_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_coe.1 hs)]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ ((ArtinGaloisProofs.FamilyBaseChangeExistence.natCast_mem ho _).1 (Ideal.absNorm_mem _)))
  have key : ∀ w' w, w ∉ Z → PlaceLiesAbove w' w → ∃ d, ArtinGalois.Fam.PowRoots D.N d (𝓕.FamilyHeckePolynomial fun _ => w) ((𝓕'.FamilyHeckePolynomial fun _ => w').map t₀) ∧
      ArtinGalois.Fam.PowRoots D.N d (𝓕.FamilyHeckePolynomial fun _ => w) ((𝓕'.FamilyHeckePolynomial fun _ => w').map f0) ∧
      ArtinGalois.Fam.PowRoots D.N d (𝓕.FamilyHeckePolynomial fun _ => w) ((𝓕'.FamilyHeckePolynomial fun _ => w').map (e.toRingHom.comp f1)) := by
    intro w' w hw ho
    obtain ⟨hp, hS⟩ := good w hw
    obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8T_form.ex_lies w
    let v : QPlace := ⟨P, hP.1⟩
    obtain ⟨P', hP'⟩ := ArtinGaloisProofs.F8T_form.ex_lies w'
    let v' : QPlace := ⟨P', hP'.1⟩
    have hp' : (B.p : 𝓞 D'.K) ∉ w'.asIdeal := fun h => hp ((ArtinGaloisProofs.FamilyBaseChangeExistence.natCast_mem ho _).2 h)
    have hS' : ¬ D'.LiesAbovePlaceSet₂ D'.S0 w' := fun ⟨s, hs, hos⟩ =>
      hp' ((ArtinGaloisProofs.FamilyBaseChangeExistence.natCast_mem hos _).1 ((hg'.1.2.2.2.2.2.1 s).1 hs))
    have o' : Off D' fun _ => w' := off_const D' (v := v') hP' (p_not_mem (v := v') hP' hp') hS'
    have o1 : Off (D.lev S h hq nn hnn) fun _ => w :=
      off_const (D.lev S h hq nn hnn) (v := v) hP (p_not_mem (D := D) (v := v) hP hp) hS
    have o : Off D fun _ => w := off_const D (v := v) hP (p_not_mem (v := v) hP hp)
      fun ⟨s, hs, hos⟩ => hS ⟨s, h hs, hos⟩
    have hK : D.K ≤ D'.K := ArtinGaloisProofs.HeckePolysInterpolate.reach_le L.reach
    obtain ⟨d, hd⟩ := ArtinGaloisProofs.F8T_form.exists_liesOverWithResidueDegree_below hK w'
    rw [← ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver hK ho] at hd
    refine ⟨d, ht₀.1.2 _ _ d o' o (.of_forall fun _ => hd), hf0.1.2 _ _ d o' o (.of_forall fun _ => hd), ?_⟩
    have h1 := ArtinGaloisProofs.HeckePolysInterpolate.powRoots_map e.toRingHom (hf1.2 _ _ d o' o1 (.of_forall fun _ => hd))
    rw [heH _ o1, Polynomial.map_map] at h1
    exact h1
  have e0 : f0 = t₀ := huniq f0 (fun s => (hf0.1.1 s).trans (ht₀.1.1 s).symm) Z hZ fun w' w hw ho => by
    obtain ⟨d, h1, h2, -⟩ := key w' w hw ho
    exact ArtinGaloisProofs.F9o_uniq.unique h2 h1
  have e1 : e.toRingHom.comp f1 = t₀ := huniq _ (fun s => ?_) Z hZ fun w' w hw ho => by
    obtain ⟨d, h1, -, h3⟩ := key w' w hw ho
    exact ArtinGaloisProofs.F9o_uniq.unique h3 h1
  · exact e1.trans e0.symm
  · refine ((congrArg e (hf1.1 s)).trans ?_).trans (ht₀.1.1 s).symm
    exact he _

end ArtinGaloisProofs.rk_l6
