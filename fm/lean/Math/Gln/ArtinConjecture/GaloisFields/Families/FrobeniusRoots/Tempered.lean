import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.Defs
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.Reduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.GoodPlace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors

set_option autoImplicit false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.FrobeniusEigenvalueRoots₂

theorem charpoly_castRep₂ {p m n : ℕ} [Fact p.Prime] (h : m = n) (r : DworkFamily.St.Rep p n) (g : DworkFamily.St.AbsGaloisRat) :
    ((ArtinGalois.BMid.castRepDimension h r) g).val.charpoly = (r g).val.charpoly := by
  subst h; rfl

set_option maxHeartbeats 800000 in
theorem temperedFrobeniusEigenvaluesNormOne_of (hSR : ArtinGalois.TopN.SatRec) (hLE : ArtinGalois.TopN.LocExists) : TemperedFrobeniusEigenvaluesNormOne := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt hTe K0 hQ hSol
  letI := d4.cm
  have hbel : ArtinGalois.Aut.Belongs d3.ι d4.f d4.r := d4.linked.bel
  have hsph : ArtinGalois.Aut.Sph d4.f.φ := hbel.1
  haveI : Infinite (RamanujanSelberg.Pl d2.k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂ (K := d2.k)
  have hbad : {v : RamanujanSelberg.Pl d2.k | ∃ l ∈ ({p} : Set ℕ), (l : 𝓞 d2.k) ∈ v.asIdeal}.Finite :=
    ArtinGaloisProofs.BaseChangeSatake.finite_places_over d2.k {p} (Set.finite_singleton p)
      (fun l hl => by rw [hl]; exact (Fact.out : p.Prime).ne_zero)
  obtain ⟨v, ⟨a, hsat⟩, hvp⟩ := (hsph.and hbad.compl_mem_cofinite).exists
  have hpv : (p : 𝓞 d2.k) ∉ v.asIdeal := fun h => hvp ⟨p, rfl, h⟩
  obtain ⟨P, hP, hPv⟩ := ArtinGaloisProofs.BaseChangeSatake.exists_max_over d2.k v
  haveI := hP
  have hp : (p : Zb) ∉ P := fun h => hpv (by rw [← hPv, Ideal.under, Ideal.mem_comap, map_natCast]; exact h)
  refine ⟨P, hP, hp, fun g hg z hz => ?_⟩
  obtain ⟨a', ε, r, hL⟩ := ArtinGaloisProofs.l3b.llc.2.2.1
  obtain ⟨-, -, -, hloc⟩ := hbel
  obtain ⟨σ, hσ⟩ := hLE d2.k d4.f.n d4.f.φ v d4.f.cusp hsph
  obtain ⟨hVU, hroots⟩ := hSR d2.k d4.f.n d4.f.φ v a d4.f.cusp hsph hsat a' ε r hL (r _ _ σ)
    ⟨σ, hσ, ArtinGaloisProofs.UnipotentCharpolySatake.iso_refl _⟩
  obtain ⟨i, θ, hov, himg, hdeg, -⟩ := ArtinGaloisProofs.UnipotentCharpolySatake.model d2.k v P hP hPv
  have hb := (hloc a' ε r hL v σ i hσ hov).1 hpv
  have : FiniteDimensional ℚ d1.L := d1.fdL
  have : FiniteDimensional ℚ d9.F := (ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9).2
  have : FiniteDimensional ℚ d6.Mt := ArtinGaloisProofs.PolarizedExtensionReduction.finiteDimensional_Mt₂
  haveI : NumberField d1.L := ⟨⟩
  haveI : NumberField K0 := ArtinGaloisProofs.TameLinkPieces.nfLe hSol.1
  have hkB : d2.k ≤ K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt := (le_sup_right.trans le_sup_left).trans le_sup_left
  have hFB : d9.F ≤ K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt := le_sup_right.trans le_sup_left
  obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ (P := P) hkB
  have hdg : WeilDeligneTheory.IsDeg d2.k P g f := ArtinGaloisProofs.BaseChangeSatake.isDeg_of_frob hkB hg hf
  have e1 := ArtinGaloisProofs.BaseChangeSatake.frob_pow hP θ himg hdeg hVU hroots hb hdg
  obtain ⟨hpn, Xc, hX⟩ := hAt.i1
  have hgk : g⁻¹ ∈ DworkFamily.St.Gal (d2.k ⊔ d9.F) :=
    ArtinGaloisProofs.PolarizedExtensionReduction.gal_le (sup_le hkB hFB) (Subgroup.inv_mem _ hg.1)
  have e2 : (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ g⁻¹).val.charpoly = (d4.r g⁻¹).val.charpoly := by
    rw [hX g⁻¹ hgk, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul,
      charpoly_castRep₂]
  have e3 : ((a.map fun w => X - C (w ^ f)).prod).map d3.ι.symm.toRingHom =
      ((a.map fun w => d3.ι.symm (w ^ f)).map fun z => X - C z).prod := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun w _ => ?_
    simp
  rw [e2, e1, e3, roots_multiset_prod_X_sub_C] at hz
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
  rw [RingEquiv.apply_symm_apply, norm_pow, hTe.2.2.2.1 v a hsat w hw, one_pow]

end ArtinGaloisProofs.FrobeniusEigenvalueRoots₂
