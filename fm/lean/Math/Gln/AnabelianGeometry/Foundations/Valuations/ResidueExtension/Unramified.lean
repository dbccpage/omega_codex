import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.FiniteGalois
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.CompositeValuation
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.ValuationLemmas
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.LiftedAutomorphism
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.AutomorphismOrder
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.DecompositionSurjective
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Galois
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.SuccessiveRoots
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

set_option maxHeartbeats 2000000 in
theorem layerResidueExtensionUnramified_holds : LayerResidueExtensionUnramified := by
  intro p l n g k₁ L A _ _ _ _ _ _ _ S O N U hset hpow hcomm hT W hW gW hgood hle
  intro hov V σ hσ
  letI algN : Algebra N (IntermediateField.fixedField U) :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  letI modN : Module N (IntermediateField.fixedField U) := algN.toModule
  letI alg0 : Algebra (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) :=
    (grdResGalMap (K := N) (W.comap (IntermediateField.fixedField U).val.toRingHom)).toAlgebra
  letI mod0 : Module (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) := alg0.toModule
  letI algO0 : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) :=
    (grdOneResHom (grdOneIota (k₁ := k₁) N) O ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U))) hov).toAlgebra
  letI algO1 : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) :=
    ((grdResGalMap (K := N) (W.comap (IntermediateField.fixedField U).val.toRingHom)).comp (grdOneResHom (grdOneIota (k₁ := k₁) N) O ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U))) hov)).toAlgebra
  obtain ⟨hPic, hp, hl, hpl, hfin, hC, hG, hO, hIn, hN, hUo, hUH, hUn⟩ := hset
  haveI hTG : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  haveI hfd : FiniteDimensional N (IntermediateField.fixedField U) := finiteDimensional_fixedField_over_intermediate N U hUo hUH
  haveI hgal : IsGalois N (IntermediateField.fixedField U) := isGalois_fixedField_over_intermediate N U hUo hUH hUn
  obtain ⟨-, hsurj⟩ := GrdResSurj_holds N (IntermediateField.fixedField U)
    (W.comap (IntermediateField.fixedField U).val.toRingHom)
  obtain ⟨σ1, hσ1k, hσ1r⟩ := hsurj σ
  haveI : Normal N (twT k₁ L A l (Set.range S)) := Normal.tower_top_of_normal L N _
  letI : IsScalarTower N (IntermediateField.fixedField U) (twT k₁ L A l (Set.range S)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let σ2' := σ1.liftNormal (twT k₁ L A l (Set.range S))
  have hc : ∀ y : IntermediateField.fixedField U, σ2' (y : twT k₁ L A l (Set.range S)) =
      ((σ1 y : IntermediateField.fixedField U) : twT k₁ L A l (Set.range S)) :=
    fun y => σ1.liftNormal_commutes _ y
  let σ2 : towerGaloisGroup₂ k₁ L A l (Set.range S) := σ2'.restrictScalars L
  have hσ2N : σ2 ∈ grdOneH N := by
    rw [grdOneH, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ2'.commutes ⟨x, hx⟩
  obtain ⟨V', hV'⟩ := exists_valuationSubring_comap_eq₈ (IntermediateField.fixedField U).val.toRingHom (compositeValuationSubring (W.comap (IntermediateField.fixedField U).val.toRingHom) V.1)
  have hmemV' : ∀ y : IntermediateField.fixedField U,
      (y : twT k₁ L A l (Set.range S)) ∈ V' ↔ y ∈ compositeValuationSubring (W.comap (IntermediateField.fixedField U).val.toRingHom) V.1 := fun y => by
    rw [← hV']; rfl
  have hres : ∀ (c : k₁) (hc : c ∈ O) (hw : (⟨algebraMap L _ (algebraMap k₁ L c),
      IntermediateField.algebraMap_mem _ _⟩ : IntermediateField.fixedField U) ∈
        W.comap (IntermediateField.fixedField U).val.toRingHom),
      IsLocalRing.residue (W.comap (IntermediateField.fixedField U).val.toRingHom) ⟨_, hw⟩ =
        algebraMap (IsLocalRing.ResidueField O)
          (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom))
          (IsLocalRing.residue O ⟨c, hc⟩) := fun c hc hw => rfl
  have hV'O : TowerValuationLiesOver O V' := by
    intro c
    have e := hmemV' ⟨algebraMap L _ (algebraMap k₁ L c), IntermediateField.algebraMap_mem _ _⟩
    rw [e]
    constructor
    · rintro ⟨hw, -⟩
      exact (hW c).1 hw
    · intro hc
      have hw := (hW c).2 hc
      refine ⟨hw, ?_⟩
      rw [hres c hc hw]
      exact V.2.1 _
  have hkeep : ∀ y ∈ IntermediateField.fixedField U, σ2 y ∈ V' ↔ y ∈ V' := by
    intro y hy
    have e : σ2 y = ((σ1 ⟨y, hy⟩ : IntermediateField.fixedField U) : twT k₁ L A l (Set.range S)) :=
      hc ⟨y, hy⟩
    change σ2 y ∈ V' ↔ ((⟨y, hy⟩ : IntermediateField.fixedField U) : twT k₁ L A l (Set.range S)) ∈ V'
    rw [e, hmemV', hmemV']
    exact lift_mem_compositeValuationSubring_iff (K0 := N) (K1 := IntermediateField.fixedField U) (W.comap (IntermediateField.fixedField U).val.toRingHom) V.1 σ1 σ hσ1k hσ1r hσ ⟨y, hy⟩
  haveI := GrdNineADropBasic_res_algClosed O
  have heq : (W.comap (IntermediateField.fixedField U).val.toRingHom).comap
      (algebraMap N (IntermediateField.fixedField U)) = W.comap N.val.toRingHom := by
    ext y; rfl
  have hgood' := hgood
  rw [← heq] at hgood'
  obtain ⟨hov', hF0, -⟩ := hgood'
  have hF0' : IsFunField (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) := hF0
  have hτl := fixedFieldAutOrderDvdPrime_holds L (twT k₁ L A l (Set.range S)) N U hUH l hUn hpow
  have hpg : IsPGroup l (IntermediateField.fixedField U ≃ₐ[N] IntermediateField.fixedField U) :=
    fun τ => ⟨1, by rw [pow_one]; exact hτl τ⟩
  have hp0 : ((p : ℕ) : IsLocalRing.ResidueField O) = 0 := by
    have h0 : ((p : ℕ) : O) = 0 := Subtype.ext (by
      change ((p : ℕ) : k₁) = 0
      exact CharP.cast_eq_zero k₁ p)
    rw [← map_natCast (IsLocalRing.residue O), h0, map_zero]
  have hl1 : ((l : ℕ) : (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom))) ≠ 0 := by
    intro hl0
    have hlO : ((l : ℕ) : IsLocalRing.ResidueField O) = 0 := by
      apply (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom))).injective
      rw [map_natCast, map_zero]; exact hl0
    have hcop : Nat.Coprime l p := (Nat.coprime_primes hl hp).2 (Ne.symm hpl)
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
    have h2 := congrArg (Int.cast : ℤ → IsLocalRing.ResidueField O) huv
    push_cast at h2
    rw [hlO, hp0] at h2
    simp at h2
  obtain ⟨hfd1, hgal1, -⟩ := GrdResGal_holds N (IntermediateField.fixedField U) l hl hpg
    (W.comap (IntermediateField.fixedField U).val.toRingHom) hl1
  letI : IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hresidueFunField : IsFunField (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) :=
    (fundamentalIdentityRamification_holds (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) hF0' hfd1 hgal1.to_isSeparable).1
  have hsmall := place_valuation_sub_lt_one_of_fixes_constants hresidueFunField V σ (fun c => σ.commutes _) hσ
  have htriv : ∀ y ∈ IntermediateField.fixedField U, y ∈ V' → V'.valuation (σ2 y - y) < 1 := by
    intro y hy hyV
    have hv := (hmemV' ⟨y, hy⟩).1 hyV
    have h1 := compositeValuationSubring_valuation_lift_sub_lt_one (W.comap (IntermediateField.fixedField U).val.toRingHom) V.1 σ1 σ hσ1k hσ1r hsmall ⟨y, hy⟩ hv
    rw [← hV', comap_valuation_lt_one_iff₈] at h1
    have e : σ2 y - y = (IntermediateField.fixedField U).val.toRingHom
        (σ1 ⟨y, hy⟩ - ⟨y, hy⟩) := by
      rw [map_sub]
      exact congrArg (· - y) (hc ⟨y, hy⟩)
    rw [e]
    exact h1
  have hσ2U : σ2 ∈ U := hT V' hV'O σ2 hσ2N hkeep htriv
  have hσ1 : ∀ y : IntermediateField.fixedField U, σ1 y = y := fun y => by
    apply Subtype.ext
    rw [← hc y]
    exact (IntermediateField.mem_fixedField_iff U _).1 y.2 σ2 hσ2U
  apply AlgEquiv.ext
  intro r
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  have hs : σ1 (a : IntermediateField.fixedField U) ∈ (W.comap (IntermediateField.fixedField U).val.toRingHom) := by rw [hσ1]; exact a.2
  rw [AlgEquiv.one_apply, ← hσ1r (a : IntermediateField.fixedField U) a.2 hs]
  congr 1
  exact Subtype.ext (hσ1 a)

end G
end PadicSections
