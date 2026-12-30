import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.Statement
import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.WeightGroupAutomorphism
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.WeightGroup
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.PlacesBelow
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.WeightGaloisAction
open ArtinGalois.Fam ArtinGaloisProofs.rk_cyc
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam.WeightGaloisAction (PDense NormInvariantUnderConjugation PTorsor SplitWeightSpaceProduct SplitDiamondGroupPower)

theorem movesPlace_plMap (σ : AbsGaloisRat) {L : Fld} [NumberField L] (gO : 𝓞 L ≃+* 𝓞 L)
    (hg : ∀ x : 𝓞 L, ((gO x : L) : Qb) = σ ((x : L) : Qb)) (v : RamanujanSelberg.Pl L) : MvP σ v (plMap gO v) := by
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8E_pol.exists_lies v
  refine ⟨P, hP, smul_max σ P hP.1, ?_⟩
  rw [under_smul σ L gO hg, hP.2]; rfl

theorem moves_inv₂ {σ : AbsGaloisRat} {L : Fld} {v v' : RamanujanSelberg.Pl L} (h : MvP σ v v') : MvP σ⁻¹ v' v := by
  obtain ⟨P, h1, h2⟩ := h
  exact ⟨σ • P, h2, by rw [inv_smul_smul]; exact h1⟩

theorem t2W {B : Base} (D : Datum B) : T2Space (WeightGroup D) := by
  obtain ⟨-, m, ⟨e⟩⟩ := ArtinGaloisProofs.F8R_S.exists_weightGroup_equiv_padicInt_pi D
  exact e.toHomeomorph.symm.t2Space

theorem t2Space_weight_prod_diamond {B : Base} (D : Datum B) : T2Space (WeightGroup D × Dg D) := by
  have := t2W D
  infer_instance

section gen
variable [CanP] {B : Base} {D D' : Datum B} (L : DatumLiesOver D D') (γ : AbsGaloisRat) (hγF : γ ∈ Gal D.F)
  (hn : ∀ g ∈ Gal D.F, ∀ x ∈ D'.F, g x ∈ D'.F)

include L hγF hn in
theorem gen_W (v : D'.P) (x : D'.F) (u : (v.1.adicCompletionIntegers D'.F)ˣ)
    (hu : ((u : v.1.adicCompletionIntegers D'.F) : v.1.adicCompletion D'.F) = algebraMap D'.F _ x) :
    ∃ (v' : D'.P) (x' : D'.F) (u' : (v'.1.adicCompletionIntegers D'.F)ˣ), MvP γ v.1 v'.1 ∧ (x' : Qb) = γ x ∧
      ((u' : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F) = algebraMap D'.F _ x' :=
  ⟨eP L γ hγF hn v, gR γ hγF hn x, umap (gR γ hγF hn) v.1 (eP L γ hγF hn v).1 (valuation_eP_gR L γ hγF hn v) u,
    movesPlace_plMap γ _ (coe_mapRingEquiv_restrictToStableField D'.F γ (hn γ hγF) (hn γ⁻¹ (inv_mem hγF))) v.1, rfl,
    coe_umap_eq_algebraMap _ _ _ _ u x hu⟩

theorem gen_D (i : Fin D'.r) : (∀ᶠ n in NatHyperfilter₂, MvP γ (D'.q i n) (D'.q (πI γ hγF hn i) n)) ∧
    L.ρ (πI γ hγF hn i) = L.ρ i := by
  have hg := coe_mapRingEquiv_restrictToStableField D'.F γ (hn γ hγF) (hn γ⁻¹ (inv_mem hγF))
  have key : ∀ᶠ n in NatHyperfilter₂, plMap (RingOfIntegers.mapRingEquiv (gR γ hγF hn)) (D'.q i n) = D'.q (πI γ hγF hn i) n ∧
      PlaceLiesAbove (D'.q (πI γ hγF hn i) n) (D.q (L.ρ i) n) ∧ PlaceLiesAbove (D'.q (πI γ hγF hn i) n) (D.q (L.ρ (πI γ hγF hn i)) n) := by
    filter_upwards [L.hR, (ev_const fun n => tI γ hγF hn n i).choose_spec] with n hR ht
    have h1 : PlaceLiesAbove (plMap (RingOfIntegers.mapRingEquiv (gR γ hγF hn)) (D'.q i n)) (D.q (L.ρ i) n) :=
      liesOver_plMap γ D.F D'.F _ hg (fixF hγF) _ _ (hR.1 i).1
    obtain ⟨i', -, e⟩ := hR.2.1 (L.ρ i) _ h1
    have ex : ∃ i'', plMap (RingOfIntegers.mapRingEquiv (gR γ hγF hn)) (D'.q i n) = D'.q i'' n := ⟨i', e⟩
    have e2 : tI γ hγF hn n i = ex.choose := dif_pos ex
    have e3 : plMap (RingOfIntegers.mapRingEquiv (gR γ hγF hn)) (D'.q i n) = D'.q (πI γ hγF hn i) n := by
      rw [ex.choose_spec, ← e2, ht]; rfl
    refine ⟨e3, e3 ▸ h1, (hR.1 _).1⟩
  refine ⟨key.mono fun n h => h.1 ▸ movesPlace_plMap γ _ hg _, ?_⟩
  obtain ⟨n, h⟩ := key.exists
  have e := (ArtinGaloisProofs.F8R_T.placeBelow_eq_of_liesOver L.hF h.2.1).symm.trans (ArtinGaloisProofs.F8R_T.placeBelow_eq_of_liesOver L.hF h.2.2)
  have := D.hq (a₁ := (L.ρ i, n)) (a₂ := (L.ρ (πI γ hγF hn i), n)) e
  exact ((Prod.ext_iff.1 this).1).symm
end gen

theorem ext_gen (hD : PDense) {B : Base} {D : Datum B} {G : Type} [CommGroup G] [TopologicalSpace G] [T2Space G]
    (τ1 τ2 : WeightGroup D × Dg D →* G) (h1 : Continuous τ1) (h2 : Continuous τ2)
    (hW : ∀ (v : D.P) (x : D.F) (u : (v.1.adicCompletionIntegers D.F)ˣ),
      ((u : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) = algebraMap D.F _ x →
      τ1 (QuotientGroup.mk (atv v u), 1) = τ2 (QuotientGroup.mk (atv v u), 1))
    (hΔ : ∀ i z, τ1 (1, Multiplicative.ofAdd (Pi.single i z)) = τ2 (1, Multiplicative.ofAdd (Pi.single i z))) :
    τ1 = τ2 := by
  have eW : τ1.comp (MonoidHom.inl _ _) = τ2.comp (MonoidHom.inl _ _) :=
    hD B D G _ _ (h1.comp (continuous_id.prodMk continuous_const)) (h2.comp (continuous_id.prodMk continuous_const)) hW
  have eD : ∀ d : Dg D, τ1 (1, d) = τ2 (1, d) := by
    intro d
    have hd : d = ∏ i, Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd d i)) := by
      rw [← ofAdd_sum, Finset.univ_sum_single]; rfl
    have e1 : ∀ τ : WeightGroup D × Dg D →* G, τ (1, d) = ∏ i, τ (1, Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd d i))) := by
      intro τ
      have := map_prod (τ.comp (MonoidHom.inr _ _)) (fun i => Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd d i))) Finset.univ
      rw [← hd] at this
      exact this
    rw [e1, e1]
    exact Finset.prod_congr rfl fun i _ => hΔ i _
  refine MonoidHom.ext fun ⟨a, d⟩ => ?_
  have e : ((a, d) : WeightGroup D × Dg D) = (a, 1) * (1, d) := by simp
  rw [e, map_mul, map_mul, eD]
  exact congrArg (· * τ2 (1, d)) (DFunLike.congr_fun eW a)
end ArtinGaloisProofs.WeightGaloisAction
