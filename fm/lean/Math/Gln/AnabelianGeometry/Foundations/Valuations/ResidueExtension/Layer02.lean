import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.TrivialInertia
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.AbelianGalois
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.DecompositionGroup
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.Main
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.Finiteness
import Gln.AnabelianGeometry.Foundations.Valuations.AbelianLayerFibre.GenusAssembly
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Galois
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.Transfer
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.UniformizerPreserved
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B

set_option maxHeartbeats 1000000 in
theorem goodRingResidueExtension_of_unramified (hR4 : GoodReductionGeneraSumEq) (hLay : LayerResidueExtensionUnramified) : GoodRingResidueExtension := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn
  obtain ⟨hLf, -, -, -, -, -⟩ := id hC
  have keyF : ∀ (T : Type) [Field T] [Algebra L T] (N : IntermediateField L T), FiniteDimensional L N →
      (letI := (grdOneIota (k₁ := k₁) N).toAlgebra; IsFunField k₁ N) := by
    intro T _ _ N hN
    letI := (grdOneIota (k₁ := k₁) N).toAlgebra
    have : IsScalarTower k₁ L N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact isFunField_of_finiteDimensional₅ hLf
  have keyW : ∀ (T : Type) [Field T] [Algebra L T] (N F : IntermediateField L T) (hle : N ≤ F) (gv : ℤ)
      (W : ValuationSubring T),
      grdOneGood (grdOneIota (k₁ := k₁) N) O ((W.comap (IntermediateField.val F).toRingHom).comap (IntermediateField.inclusion hle).toRingHom) gv →
      (∀ c : k₁, algebraMap L T (algebraMap k₁ L c) ∈ W ↔ c ∈ O) ∧
        grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gv := by
    intro T _ _ N F hle gv W h
    have e : (W.comap (IntermediateField.val F).toRingHom).comap (IntermediateField.inclusion hle).toRingHom = W.comap N.val.toRingHom := by
      ext x; exact Iff.rfl
    rw [e] at h
    refine ⟨?_, h⟩
    obtain ⟨hv, -⟩ := h
    exact fun c => hv c
  have keyC : ∀ (T : Type) [Field T] [Algebra L T] (N F : IntermediateField L T) (hle : N ≤ F)
      (hst : ∀ σ ∈ N.fixingSubgroup, ∀ y ∈ F, σ y ∈ F) (W : ValuationSubring T),
      (letI := GrdOne2GenResGal.alg hle;
        (valuationDecompositionSubgroup (K := N) (W.comap (IntermediateField.val F).toRingHom)).comap (GrdOne2GenResGal.res hle hst) =
          (grdOne2AbvFibG_St N F W hst).subgroupOf N.fixingSubgroup) := by
    intro T _ _ N F hle hst W
    letI := GrdOne2GenResGal.alg hle
    ext σ
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      exact ⟨σ.2, fun y hy => h ⟨y, hy⟩⟩
    · rintro ⟨-, h⟩ y
      exact h y y.2
  have keyD : ∀ (T : Type) [Field T] [Algebra L T] [IsGalois L T] (N : IntermediateField L T)
      (H0 : Subgroup (T ≃ₐ[L] T)) (hcl : IsClosed (H0 : Set (T ≃ₐ[L] T))) (hH0 : H0 ≤ N.fixingSubgroup)
      (hle : N ≤ IntermediateField.fixedField H0)
      (hst : ∀ σ ∈ N.fixingSubgroup, ∀ y ∈ IntermediateField.fixedField H0, σ y ∈ IntermediateField.fixedField H0)
      (W : ValuationSubring T) (a b : ℕ), H0.relIndex N.fixingSubgroup = l ^ a →
      H0.relIndex (grdOne2AbvFibG_St N (IntermediateField.fixedField H0) W hst) = l ^ b →
      (letI := GrdOne2GenResGal.alg hle;
        Nat.card (valuationDecompositionSubgroup (K := N) (W.comap (IntermediateField.val (IntermediateField.fixedField H0)).toRingHom)) = l ^ b) := by
    intro T _ _ _ N H0 hcl hH0 hle hst W a b hA0' hNormalizationSpecialFibreConnected
    letI := GrdOne2GenResGal.alg hle
    have hSt := grdOne2AbvFibG_St_eq N _ hcl hH0 W hst
    have hsurj := GrdOne2GenResGal.res_surj hle hst
    have hker := GrdOne2GenResGal.res_ker hcl hle hst
    have hcomap : (valuationDecompositionSubgroup (K := N) (W.comap (IntermediateField.val (IntermediateField.fixedField H0)).toRingHom)).comap (GrdOne2GenResGal.res hle hst) =
        (grdOne2AbvFibG_St N (IntermediateField.fixedField H0) W hst).subgroupOf N.fixingSubgroup := keyC T N _ hle hst W
    have h1 : Nat.card ((IntermediateField.fixedField H0) ≃ₐ[N] (IntermediateField.fixedField H0)) = H0.relIndex N.fixingSubgroup := by
      rw [Subgroup.relIndex, ← hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj,
        Subgroup.card_top]
    have h2 : (valuationDecompositionSubgroup (K := N) (W.comap (IntermediateField.val (IntermediateField.fixedField H0)).toRingHom)).index =
        (grdOne2AbvFibG_St N (IntermediateField.fixedField H0) W hst).relIndex N.fixingSubgroup := by
      rw [Subgroup.relIndex, ← hcomap, Subgroup.index_comap_of_surjective _ hsurj]
    have h3 := Subgroup.card_mul_index (valuationDecompositionSubgroup (K := N) (W.comap (IntermediateField.val (IntermediateField.fixedField H0)).toRingHom))
    have hStle : H0 ≤ grdOne2AbvFibG_St N (IntermediateField.fixedField H0) W hst := by rw [hSt]; exact le_sup_right
    have hStH : grdOne2AbvFibG_St N (IntermediateField.fixedField H0) W hst ≤ N.fixingSubgroup := fun σ hσ => hσ.1
    have h4 := Subgroup.relIndex_mul_relIndex _ _ _ hStle hStH
    have hne : (grdOne2AbvFibG_St N (IntermediateField.fixedField H0) W hst).relIndex N.fixingSubgroup ≠ 0 := by
      intro h0
      rw [h0, mul_zero, hA0'] at h4
      exact pow_ne_zero _ hl.ne_zero h4.symm
    rw [h2, h1, ← h4, hNormalizationSpecialFibreConnected] at h3
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) h3
  have key : ∀ (T : Type) [Field T] [Algebra L T] [IsGalois L T] (N F : IntermediateField L T) (hle : N ≤ F) (gv : ℤ)
      (u : ValuationSubring F) (hv : valuationLiesOverAlong (grdOneIota (k₁ := k₁) N) O (u.comap (IntermediateField.inclusion hle).toRingHom)) (hi : valuationLiesOverAlong (IntermediateField.inclusion hle).toRingHom (u.comap (IntermediateField.inclusion hle).toRingHom) u),
      (letI := (grdOneResHom (grdOneIota (k₁ := k₁) N) O (u.comap (IntermediateField.inclusion hle).toRingHom) hv).toAlgebra;
        IsFunField (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom)) ∧ IsGenus (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom)) gv) →
      FiniteDimensional L F → (∀ σ ∈ N.fixingSubgroup, ∀ y ∈ F, σ y ∈ F) →
      (letI := GrdOne2GenResGal.alg hle; ∀ τ₁ τ₂ : F ≃ₐ[N] F, τ₁ * τ₂ = τ₂ * τ₁) →
      (letI := GrdOne2GenResGal.alg hle; ∀ τ : F ≃ₐ[N] F, τ ^ l = 1) →
      (letI := GrdOne2GenResGal.alg hle; Nat.card (valuationDecompositionSubgroup (K := N) u) = l ^ (2 * gv.toNat)) →
      (letI : Algebra N F := (IntermediateField.inclusion hle).toRingHom.toAlgebra;
        letI alg0 : Algebra (IsLocalRing.ResidueField (u.comap (algebraMap N F))) (IsLocalRing.ResidueField u) := (grdResGalMap (K := N) u).toAlgebra;
        ∀ hov : valuationLiesOverAlong (grdOneIota (k₁ := k₁) N) O (u.comap (algebraMap N F)),
        letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField u) :=
          ((grdResGalMap (K := N) u).comp (grdOneResHom (grdOneIota (k₁ := k₁) N) O (u.comap (algebraMap N F)) hov)).toAlgebra;
        ∀ (V : HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField u)) (σ : IsLocalRing.ResidueField u ≃ₐ[IsLocalRing.ResidueField (u.comap (algebraMap N F))] IsLocalRing.ResidueField u),
          (∀ a, σ a ∈ V.1 ↔ a ∈ V.1) → σ = 1) →
      ∃ hu0 : valuationLiesOverAlong (grdOneIota (k₁ := k₁) F) O u,
        (grdOneResHom (IntermediateField.inclusion hle).toRingHom (u.comap (IntermediateField.inclusion hle).toRingHom) u hi).comp (grdOneResHom (grdOneIota (k₁ := k₁) N) O (u.comap (IntermediateField.inclusion hle).toRingHom) hv) =
          grdOneResHom (grdOneIota (k₁ := k₁) F) O u hu0 ∧
        (letI := (grdOneResHom (IntermediateField.inclusion hle).toRingHom (u.comap (IntermediateField.inclusion hle).toRingHom) u hi).toAlgebra;
          letI := (grdOneResHom (grdOneIota (k₁ := k₁) N) O (u.comap (IntermediateField.inclusion hle).toRingHom) hv).toAlgebra;
          letI := (grdOneResHom (grdOneIota (k₁ := k₁) F) O u hu0).toAlgebra;
          FiniteDimensional (IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom)) (IsLocalRing.ResidueField u) ∧
          IsGalois (IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom)) (IsLocalRing.ResidueField u) ∧
          (∀ σ τ : IsLocalRing.ResidueField u ≃ₐ[IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom)] IsLocalRing.ResidueField u, σ * τ = τ * σ) ∧
          (∀ σ : IsLocalRing.ResidueField u ≃ₐ[IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom)] IsLocalRing.ResidueField u, σ ^ l = 1) ∧
          Module.finrank (IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom)) (IsLocalRing.ResidueField u) = l ^ (2 * gv.toNat) ∧
          ∀ (P : HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom))) (P' : HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField u)),
            P'.1.comap (algebraMap (IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom)) (IsLocalRing.ResidueField u)) = P.1 →
            ∀ t, IsUnif P t → IsUnif P' (algebraMap (IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom)) (IsLocalRing.ResidueField u) t)) := by
    intro T _ _ _ N F hle gv u hv hi hgood hfd0 hst hcommN hpowN hD hLay0
    have hu0 : valuationLiesOverAlong (grdOneIota (k₁ := k₁) F) O u := fun c => hv c
    have hcm : (grdOneResHom (IntermediateField.inclusion hle).toRingHom
        (u.comap (IntermediateField.inclusion hle).toRingHom) u hi).comp
          (grdOneResHom (grdOneIota (k₁ := k₁) N) O (u.comap (IntermediateField.inclusion hle).toRingHom) hv) =
        grdOneResHom (grdOneIota (k₁ := k₁) F) O u hu0 := by
      ext r
      obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
      have e1 : grdOneResHom (grdOneIota (k₁ := k₁) N) O (u.comap (IntermediateField.inclusion hle).toRingHom) hv
          (IsLocalRing.residue O c) = IsLocalRing.residue _ (grdOneLoc _ O _ hv c) := by
        unfold grdOneResHom
        have := grdOneLoc_isLocalHom (grdOneIota (k₁ := k₁) N) O _ hv
        exact IsLocalRing.ResidueField.map_residue _ _
      have e2 : grdOneResHom (grdOneIota (k₁ := k₁) F) O u hu0
          (IsLocalRing.residue O c) = IsLocalRing.residue _ (grdOneLoc _ O _ hu0 c) := by
        unfold grdOneResHom
        have := grdOneLoc_isLocalHom (grdOneIota (k₁ := k₁) F) O _ hu0
        exact IsLocalRing.ResidueField.map_residue _ _
      have e3 : ∀ a, grdOneResHom (IntermediateField.inclusion hle).toRingHom
          (u.comap (IntermediateField.inclusion hle).toRingHom) u hi
          (IsLocalRing.residue _ a) = IsLocalRing.residue _ (grdOneLoc _ _ _ hi a) := by
        intro a
        unfold grdOneResHom
        have := grdOneLoc_isLocalHom (IntermediateField.inclusion hle).toRingHom
          (u.comap (IntermediateField.inclusion hle).toRingHom) u hi
        exact IsLocalRing.ResidueField.map_residue _ _
      rw [RingHom.comp_apply, e1, e3, e2]
      rfl
    refine ⟨hu0, hcm, ?_⟩
    letI := GrdOne2GenResGal.alg hle
    obtain ⟨hfdN, hGalN⟩ := GrdOne2GenResGal.galois hle hst
    have hpg : IsPGroup l (F ≃ₐ[N] F) := fun τ => ⟨1, by rw [pow_one]; exact hpowN τ⟩
    have hns : ¬ Function.Surjective (grdOneResHom (grdOneIota (k₁ := k₁) F) O u hu0) := by
      intro hs
      obtain ⟨x, hx, -⟩ := hgood.1.2.1
      obtain ⟨c, hc⟩ := hs (grdOneResHom (IntermediateField.inclusion hle).toRingHom (u.comap (IntermediateField.inclusion hle).toRingHom) u
        hi x)
      have hxe : x = grdOneResHom (grdOneIota (k₁ := k₁) N) O (u.comap (IntermediateField.inclusion hle).toRingHom) hv c :=
        (grdOneResHom (IntermediateField.inclusion hle).toRingHom (u.comap (IntermediateField.inclusion hle).toRingHom) u hi).injective
          (by rw [← hc, ← hcm]; rfl)
      letI := (grdOneResHom (grdOneIota (k₁ := k₁) N) O (u.comap (IntermediateField.inclusion hle).toRingHom) hv).toAlgebra
      rw [hxe] at hx
      exact hx (isAlgebraic_algebraMap c)
    have hl0 : ((l : ℕ) : IsLocalRing.ResidueField u) ≠ 0 := by
      have hch := grdOne2AbvGen_charP p hp O
      intro h
      have h' : ((l : ℕ) : IsLocalRing.ResidueField O) = 0 :=
        (grdOneResHom (grdOneIota (k₁ := k₁) F) O u hu0).injective (by rw [map_natCast, h, map_zero])
      rw [CharP.cast_eq_zero_iff _ p] at h'
      exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h')
    have hI : ∀ σ ∈ valuationDecompositionSubgroup (K := N) u, (∀ y ∈ u, u.valuation (σ y - y) < 1) → σ = 1 := by
      intro σ hσD hσI
      letI : Algebra k₁ N := (grdOneIota (k₁ := k₁) N).toAlgebra
      letI : Algebra k₁ F := (grdOneIota (k₁ := k₁) F).toAlgebra
      have : IsScalarTower k₁ N F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      have : IsScalarTower k₁ L F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      have hN0F : IsFunField k₁ F := isFunField_of_finiteDimensional₅ hLf
      exact grdOne2GenResIn_holds k₁ N F p l hp hl hpl inferInstance hfdN hGalN hpg hN0F O hO u hu0 hns
        σ hσD hσI
    have hRG := @GrdResGal_holds N F _ _ (GrdOne2GenResGal.alg hle) hfdN hGalN l hl hpg u hl0
    obtain ⟨hfdR, hGalR, -⟩ := hRG
    have hcR := @grdOne2GenResCnt_comm N F _ _ (GrdOne2GenResGal.alg hle) hfdN hGalN u hcommN
    have hpR := @grdOne2GenResCnt_pow N F _ _ (GrdOne2GenResGal.alg hle) hfdN hGalN u l hpowN
    have hcard := @grdOne2GenResCnt_card N F _ _ (GrdOne2GenResGal.alg hle) hfdN hGalN u hI
    refine ⟨hfdR, hGalR, hcR, hpR, ?_, ?_⟩
    · rw [← hD, ← hcard]
      exact (@IsGalois.card_aut_eq_finrank _ _ _ _ (grdResGalMap (K := N) u).toAlgebra hfdR hGalR).symm
    · have hLay' := hLay0 hv
      have hsc : ∀ c, grdOneResHom (grdOneIota (k₁ := k₁) F) O u hu0 c =
          grdOneResHom (IntermediateField.inclusion hle).toRingHom (u.comap (IntermediateField.inclusion hle).toRingHom) u hi
            (grdOneResHom (grdOneIota (k₁ := k₁) N) O (u.comap (IntermediateField.inclusion hle).toRingHom) hv c) := fun c => (RingHom.congr_fun hcm c).symm
      have := GrdNineADropBasic_res_algClosed O
      letI iKF : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom)) :=
        (grdOneResHom (grdOneIota (k₁ := k₁) N) O (u.comap (IntermediateField.inclusion hle).toRingHom) hv).toAlgebra
      letI iKE : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField u) :=
        (grdOneResHom (grdOneIota (k₁ := k₁) F) O u hu0).toAlgebra
      letI iFE : Algebra (IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom)) (IsLocalRing.ResidueField u) :=
        (grdOneResHom (IntermediateField.inclusion hle).toRingHom (u.comap (IntermediateField.inclusion hle).toRingHom) u hi).toAlgebra
      have hT : IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom))
          (IsLocalRing.ResidueField u) := IsScalarTower.of_algebraMap_eq hsc
      have hfdR' : @FiniteDimensional (IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom)) (IsLocalRing.ResidueField u) _ _
          iFE.toModule := hfdR
      have hGalR' : @IsGalois (IsLocalRing.ResidueField (u.comap (IntermediateField.inclusion hle).toRingHom)) _ (IsLocalRing.ResidueField u) _ iFE := hGalR
      refine grdOne2GenResUnrG_main hgood.1 ?_
      intro V' σ hσ
      exact hLay' ⟨V'.1, fun c => by
        have h := V'.2.1 c
        show (grdOneResHom (IntermediateField.inclusion hle).toRingHom (u.comap (IntermediateField.inclusion hle).toRingHom) u hi
          (grdOneResHom (grdOneIota (k₁ := k₁) N) O (u.comap (IntermediateField.inclusion hle).toRingHom) hv c)) ∈ V'.1
        rw [← hsc]
        exact h, V'.2.2⟩ σ hσ
  intro N hN hle v gv hv hgood u hu
  subst hu
  have hGal : IsGalois L (twT k₁ L A l (Set.range S)) := twT_isGalois k₁ L A l (Set.range S)
  have hcl : IsClosed ((grdOneH0 (l := l) N) : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) := Subgroup.isClosed_topologicalClosure _
  have hH0 : (grdOneH0 (l := l) N) ≤ N.fixingSubgroup := grdOne2R4Fin_leLayerGroup N
  have hcomm : ∀ a ∈ N.fixingSubgroup, ∀ b ∈ N.fixingSubgroup, a * b * a⁻¹ * b⁻¹ ∈ (grdOneH0 (l := l) N) :=
    ringOverBase_comm N
  have hpow : ∀ a ∈ N.fixingSubgroup, a ^ l ∈ (grdOneH0 (l := l) N) := fun a ha =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  have hst : ∀ σ ∈ N.fixingSubgroup, ∀ y ∈ (IntermediateField.fixedField (grdOneH0 (l := l) N)), σ y ∈ (IntermediateField.fixedField (grdOneH0 (l := l) N)) :=
    fun σ hσ y hy => grdOne2AbvFibG_stable N _ hcomm hH0 σ hσ y hy
  have hNF := keyF _ N hN
  obtain ⟨gN, hgN⟩ := (letI := (grdOneIota (k₁ := k₁) N).toAlgebra; (PadicSections.V.CBaseT_base k₁ N hNF).1)
  have hgenN : grdOneGen (k₁ := k₁) N gN := hgN
  have hA0 := GrdOne2A0_holds hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN gN hgenN
  have hfd0 : FiniteDimensional L (IntermediateField.fixedField (grdOneH0 (l := l) N)) := by
    have hfix := InfiniteGalois.fixingSubgroup_fixedField (⟨(grdOneH0 (l := l) N), hcl⟩ : ClosedSubgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)))
    refine (InfiniteGalois.isOpen_iff_finite _).1 ?_
    rw [hfix]; exact hA0.1
  have hcommN := GrdOne2GenResGal.comm hcl hcomm hle hst
  have hpowN := GrdOne2GenResGal.pow hcl hpow hle hst
  obtain ⟨W, rfl⟩ := exists_valuationSubring_comap_eq₆ (IntermediateField.val (IntermediateField.fixedField (grdOneH0 (l := l) N))).toRingHom u
  obtain ⟨hWO', hgoodW⟩ := keyW _ N _ hle gv W ⟨hv, hgood⟩
  have hWO : TowerValuationLiesOver O W := hWO'
  have hR4c := (hR4 hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN gN hgenN).2.1 W hWO gv hgoodW
  have hSt := grdOne2AbvFibG_St_eq N _ hcl hH0 W hst
  have hA0' : (grdOneH0 (l := l) N).relIndex N.fixingSubgroup = l ^ (2 * (gN : ℤ).toNat) := hA0.2
  have hNormalizationSpecialFibreConnected : (grdOneH0 (l := l) N).relIndex (grdOne2AbvFibG_St N (IntermediateField.fixedField (grdOneH0 (l := l) N)) W hst) = l ^ (2 * gv.toNat) := by
    rw [hSt]; exact hR4c
  have hD := keyD _ N _ hcl hH0 hle hst W _ _ hA0' hNormalizationSpecialFibreConnected
  have hnorm : ∀ h ∈ grdOneH N, ∀ x ∈ (grdOneH0 (l := l) N), h * x * h⁻¹ ∈ (grdOneH0 (l := l) N) := by
    intro h hh x hx
    have := (grdOneH0 (l := l) N).mul_mem (hcomm h hh x (hH0 hx)) hx
    convert this using 1
    group
  have hIntegralUnitriangularSet : DecompositionImageBoundData p l n g k₁ L A S O N (grdOneH0 (l := l) N) :=
    ⟨hP, hp, hl, hpl, hfin, hC, hG, hO, hIn, hN, hA0.1, hH0, hnorm⟩
  have htrans := GrdR1Trans_holds p l n g k₁ L A S O N (grdOneH0 (l := l) N) hIntegralUnitriangularSet le_rfl
  have hLay' := hLay p l n g k₁ L A S O N (grdOneH0 (l := l) N) hIntegralUnitriangularSet hpow hcomm htrans W hWO gv hgoodW hle
  exact key _ N _ hle gv _ hv _ hgood hfd0 hst hcommN hpowN hD hLay'

end G
end PadicSections
