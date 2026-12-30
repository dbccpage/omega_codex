import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanParameters.BrauerRelation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ExactBaseChange.Restriction
import Gln.ArtinConjecture.GaloisFields.LFunctions.Entireness.ShiftMultisets
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ScalarProducts.CompositumFormula
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.BrauerInduction.FixedFieldsAndAverages
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.infGamS
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

theorem isTotallyComplex_of_le₂ {F E : DworkFamily.St.Fld} [NumberField F] [NumberField E] (h : F ≤ E) (hF : IsTotallyComplex F) :
    IsTotallyComplex E := by
  letI := ArtinGalois.alg h
  haveI := hF
  exact isTotallyComplex_of_algebra₂ (F := F)

theorem ae_top {F M L : DworkFamily.St.Fld} [NumberField F] [NumberField M] [NumberField L] (h1 : F ≤ M) (h2 : M ≤ L)
    {τ : RamanujanSelberg.RealIsobaricSum F} {SM : RamanujanSelberg.RealIsobaricSum M} {SL : RamanujanSelberg.RealIsobaricSum L}
    (hM' : letI := ArtinGalois.alg h1; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum τ)))
    (hL' : letI := ArtinGalois.alg (h1.trans h2); EqAtAlmostAllPlaces (isobaricSumDatum SL) (res L (isobaricSumDatum τ))) :
    letI := ArtinGalois.alg h2; EqAtAlmostAllPlaces (isobaricSumDatum SL) (res L (isobaricSumDatum SM)) := by
  letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2)
  haveI := ArtinGaloisProofs.BaseChangeExactness.tower h1 h2
  refine ArtinGaloisProofs.e_core.ae_trans hL' ?_
  rw [← ArtinGaloisProofs.e_s1.res_res (F := F) (K := M) (M := L)]
  exact ArtinGaloisProofs.SolvableBaseChangeClauses.ae_res (ArtinGaloisProofs.e_core.ae_symm hM')

theorem fibre (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hsmo : ArtinGalois.AutomorphicAnalyticInputs.StrongMultiplicityOne₆) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F L : DworkFamily.St.Fld} [NumberField F] [NumberField L] [IsTotallyComplex F] (h : F ≤ L)
    (hfd : FiniteDimensional ℚ L) (hgal : letI := ArtinGalois.alg h; IsGalois F L) (τ : RamanujanSelberg.RealIsobaricSum F)
    (hlay : ArtinGalois.BrauerParameterFamilies.Layers F L τ) (SL : RamanujanSelberg.RealIsobaricSum L) (hSL : IsSum SL)
    (hLAE : letI := ArtinGalois.alg h; EqAtAlmostAllPlaces (isobaricSumDatum SL) (res L (isobaricSumDatum τ))) (ψL : Fam L) (hψL : OfSum r SL ψL) :
    letI := ArtinGalois.alg h; ∀ v : InfinitePlace F, ∃ Y : Multiset ℂ, Multiset.card Y = ψL.n ∧
      ∀ (M : DworkFamily.St.Fld) [NumberField M] (hFM : F ≤ M), ArtinGalois.FieldTowers.ALayer F L M →
        ∀ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM → (letI := ArtinGalois.alg hFM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum τ))) →
        ∀ ψ : Fam M, OfSum r SM ψ → letI := ArtinGalois.alg hFM;
          ∀ (w : InfinitePlace M) (hw : w.IsComplex), w.comap (algebraMap F M) = v → G (ψ.co w hw) = Y := by
  letI := ArtinGalois.alg h
  haveI := hgal
  haveI : IsTotallyComplex L := isTotallyComplex_of_le₂ h inferInstance
  have down : ∀ (M : DworkFamily.St.Fld) [NumberField M] (hFM : F ≤ M) (hl : ArtinGalois.FieldTowers.ALayer F L M)
      (SM : RamanujanSelberg.RealIsobaricSum M), IsSum SM → (letI := ArtinGalois.alg hFM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum τ))) →
      ∀ ψ : Fam M, OfSum r SM ψ → letI := ArtinGalois.alg hl.2.1; ∀ (u : InfinitePlace L)
        (hw : (u.comap (algebraMap M L)).IsComplex),
        G (ψL.co u (IsTotallyComplex.isComplex u)) = G (ψ.co _ hw) := by
    intro M _ hFM hl SM hSM hae ψ hψ
    letI := ArtinGalois.alg hFM; letI := ArtinGalois.alg hl.2.1
    haveI := ArtinGaloisProofs.BaseChangeExactness.tower hFM hl.2.1
    haveI : IsTotallyComplex M := isTotallyComplex_of_le₂ hFM inferInstance
    haveI hg : IsGalois M L := IsGalois.tower_top_of_isGalois F M L
    haveI := ArtinGaloisProofs.e_s1.nil_layer hl hg
    exact fun u hw => same_sol hM hsmo hL hl.2.1 hg inferInstance SM SL hSM hSL (ae_top hFM hl.2.1 hae hLAE)
      ψ ψL hψ hψL u _ hw
  have hinv : ∀ (σ : L ≃ₐ[F] L) (u : InfinitePlace L),
      G (ψL.co (σ • u) (IsTotallyComplex.isComplex _)) = G (ψL.co u (IsTotallyComplex.isComplex _)) := by
    intro σ u
    obtain ⟨Γ, _, _, π, hπs, hπ⟩ := ArtinGaloisProofs.BrauerInductionData.setup F L h (ArtinGaloisProofs.brauerCore.galOver_of_galois h hgal)
    haveI : IsScalarTower F L DworkFamily.St.Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Normal F DworkFamily.St.Qb := Normal.tower_top_of_normal ℚ F DworkFamily.St.Qb
    let g₀ : DworkFamily.St.Qb ≃ₐ[F] DworkFamily.St.Qb := σ.symm.liftNormal DworkFamily.St.Qb
    let g : DworkFamily.St.AbsGaloisRat := g₀.restrictScalars ℚ
    have hgF : g ∈ DworkFamily.St.Gal F := (IntermediateField.mem_fixingSubgroup_iff F g).2
      fun x hx => g₀.commutes ⟨x, hx⟩
    obtain ⟨M, hNM, hFM, hl, hgM⟩ := ArtinGaloisProofs.BrauerInductionData.field F L h π hπ (Subgroup.zpowers (π ⟨g, hgF⟩))
      (by
        letI := IsCyclic.commGroup (α := Subgroup.zpowers (π ⟨g, hgF⟩))
        infer_instance)
    haveI := hNM
    obtain ⟨SM, hSM, hae⟩ := hlay M hFM hl
    obtain ⟨ψ, hψ⟩ := (hM.comp a ε r hL M SM hSM.2).1
    letI := ArtinGalois.alg hl.2.1
    haveI : IsTotallyComplex M := isTotallyComplex_of_le₂ hFM inferInstance
    have hfix : ∀ x : M, σ.symm (algebraMap M L x) = algebraMap M L x := fun x => by
      apply Subtype.ext
      have h1 := AlgEquiv.liftNormal_commutes σ.symm DworkFamily.St.Qb (algebraMap M L x)
      have h2 := (IntermediateField.mem_fixingSubgroup_iff M g).1
        ((hgM g).2 ⟨hgF, Subgroup.mem_zpowers _⟩) x.1 x.2
      exact h1.symm.trans h2
    have hcm : (σ • u).comap (algebraMap M L) = u.comap (algebraMap M L) := by
      rw [InfinitePlace.smul_eq_comap, ← InfinitePlace.comap_comp]
      congr 1
      exact RingHom.ext hfix
    rw [down M hFM hl SM hSM hae ψ hψ (σ • u) (IsTotallyComplex.isComplex _),
      down M hFM hl SM hSM hae ψ hψ u (IsTotallyComplex.isComplex _)]
    congr 2
  intro v
  obtain ⟨u0, hu0⟩ := InfinitePlace.comap_surjective (K := L) v
  refine ⟨G (ψL.co u0 (IsTotallyComplex.isComplex _)), by rw [G, Multiset.card_map, ψL.dimC], ?_⟩
  intro M _ hFM hl SM hSM hae ψ hψ
  letI := ArtinGalois.alg hFM; letI := ArtinGalois.alg hl.2.1
  haveI := ArtinGaloisProofs.BaseChangeExactness.tower hFM hl.2.1
  intro w hw hwv
  obtain ⟨u, hu⟩ := InfinitePlace.comap_surjective (K := L) w
  subst hu
  rw [← down M hFM hl SM hSM hae ψ hψ u hw]
  obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (k := F) (K := L) (w := u0) (w' := u) (by
    refine (hu0 : u0.comap (algebraMap F L) = v).trans ?_
    rw [← hwv]
    exact (InfinitePlace.comap_comp u _ _).symm)
  subst hσ
  exact hinv σ u0

theorem mem_rel {P Y : Multiset ℂ} {p q : ℕ} (h : P + p • Y = q • Y) :
    (∀ x ∈ P, x ∈ Y) ∧ (P ≠ 0 → ∀ y ∈ Y, y ∈ P) := by
  refine ⟨fun x hx => Multiset.mem_of_mem_nsmul (h ▸ Multiset.mem_add.2 (Or.inl hx)), fun hP y hy => ?_⟩
  by_contra hn
  have hc := congrArg (Multiset.count y) h
  rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem hn, Multiset.count_nsmul, Multiset.count_nsmul,
    zero_add] at hc
  have hpq : p = q := Nat.eq_of_mul_eq_mul_right (Multiset.count_pos.2 hy) hc
  subst hpq
  exact hP (add_eq_right.1 h)

end ArtinGaloisProofs.infGamS
