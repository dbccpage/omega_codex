import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Statement
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FiniteResidueField
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.ValuationSubrings
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedSeparatingElement.IntegralResidues

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

namespace GenusZeroGoodPlace

private theorem mem_of_pow {F : Type} [Field F] (v : ValuationSubring F) {x : F} {N : ℕ}
    (hN : N ≠ 0) (h : x ^ N = 1) : x ∈ v := by
  rw [← v.valuation_le_one_iff]
  by_contra hx0
  have hx := lt_of_not_ge hx0
  have h1 := one_lt_pow₀ hx hN
  rw [← map_pow, h, map_one] at h1
  exact lt_irrefl _ h1

private theorem pow_res {K : Type} [Field K] [NumberField K] (u : ValuationSubring (HE.Cl K))
    (hu : u ≠ ⊤) (y : K) (hy : algebraMap K (HE.Cl K) y ∈ u) :
    IsLocalRing.residue u ⟨_, hy⟩ ^ GenusZeroNumberField.nrm u = IsLocalRing.residue u ⟨_, hy⟩ := by
  have hfin := ValuationSubringLocalisation.fin_res (HE.below u) (comap_algebraMap_ne_top₂ hu)
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField (HE.below u))
  have hyb : y ∈ HE.below u := hy
  have hr : IntegralResidueLocalHom.rho u ⟨y, hyb⟩ = ⟨_, hy⟩ := Subtype.ext rfl
  rw [← hr, ← IsLocalRing.ResidueField.map_residue, ← map_pow]
  congr 1
  show _ ^ Nat.card _ = _
  rw [Nat.card_eq_fintype_card, FiniteField.pow_card]

end GenusZeroGoodPlace

open GenusZeroGoodPlace in
set_option maxHeartbeats 1000000 in
theorem goodPlaceFrobeniusData_of (hS : ExistsSpecialisationIsomorphism) (hSu : GaloisLiftsToTower) :
    ∀ (l n : ℕ), l.Prime → ∀ (hn : 3 ≤ n) (K : Type) [Field K] [NumberField K]
    (a : Fin n → Option (HE.Cl K)) (ze : ℕ → HE.Cl K) (c0 : Fin n → (towerPairProj l a).ker),
    PtNorm a → Fixed a → IsCompatiblePrimitiveRootsOfUnity l ze → CuspsGenerateInertia l a c0 → Canon0 l hn a ze c0 →
    ∀ (p : ℕ) (u : ValuationSubring (HE.Cl K)), Good p l u a → GoodPlaceFrobeniusData l hn a ze c0 u := by
  intro l n hl hn K _ _ a ze c0 ha hf hze hc0 hcan p u hg
  obtain ⟨sp, hsp1, hsp2⟩ := hS K p l n a u hl hn ha hg
  have hu : u ≠ ⊤ := hg.1
  let al : MarkedLineGaloisGroup l (abar u a) ≃ₜ* (towerPairProj l a).ker := sp.symm.trans (deckEquivTowerPairKer l a)
  refine ⟨fun i => ?_, al, fun i => ?_, ?_, fun g hgF => ?_⟩
  ·
    cases h : a i with
    | none => simp [abar, redPt, h]
    | some c =>
      have hcK : c ∈ Set.range (algebraMap K (HE.Cl K)) := by
        rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
        intro g
        have := hf g i
        rw [h] at this
        simpa using this
      obtain ⟨y, rfl⟩ := hcK
      by_cases hc : algebraMap K (HE.Cl K) y ∈ u
      · simp only [abar, redPt, h, dif_pos hc, Option.map_some]
        rw [pow_res u hu y hc]
      · simp [abar, redPt, h, dif_neg hc]
  ·
    obtain ⟨W, hW, hst⟩ := hc0 i
    obtain ⟨Wb, hWb, hstab, -⟩ := hsp1 i W hW
    refine ⟨Wb, hWb, 1, ?_⟩
    rw [map_one, one_smul, ← hst, ← hstab, Subgroup.map_map]
    congr 1
    refine MonoidHom.ext fun x => ?_
    show deckEquivTowerPairKer l a (sp.symm (sp x)) = deckToTowerPairKer l a x
    rw [ContinuousMulEquiv.symm_apply_apply]
    rfl
  ·
    obtain ⟨W, hW, hcb⟩ := hcan
    obtain ⟨Wb, hWb, -, hiff⟩ := hsp1 ⟨0, by omega⟩ W hW
    refine ⟨Wb, hWb, fun b => ?_⟩
    have hN : l ^ b ≠ 0 := pow_ne_zero _ hl.ne_zero
    have hz : ze b ∈ u := mem_of_pow u hN (hze b).1.pow_eq_one
    have key := (hiff b (ze b) hz ((deckEquivTowerPairKer l a).symm (c0 ⟨0, by omega⟩))
      (hze b).1.pow_eq_one).1 (hcb b)
    have e1 : resOr u (ze b) = res u (ze b) hz := dif_pos hz
    have e2 : al.symm (c0 ⟨0, by omega⟩) = sp ((deckEquivTowerPairKer l a).symm (c0 ⟨0, by omega⟩)) := rfl
    rw [e1, e2]
    exact key
  ·
    obtain ⟨e, he⟩ := hSu K l n a hl hf g
    have hact : HE.act (towerPairProj l a e) u = u := by
      rw [he]
      ext x
      show g.symm x ∈ u ↔ x ∈ u
      have := hgF.1 (g.symm x)
      rw [AlgEquiv.apply_symm_apply] at this
      exact this.symm
    obtain ⟨ph, hT, hres, hcj⟩ := hsp2 e hact
    refine ⟨e, he, ph, hT, fun c => ?_, fun σ σ' hc => ?_⟩
    · obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective c
      have hgx : towerPairProj l a e x ∈ u := by rw [he]; exact (hgF.1 x).2 hx
      have h1 := hres x hx hgx
      change ph (cM l _ (res u x hx)) = _
      rw [h1]
      congr 1
      show IsLocalRing.residue u ⟨_, hgx⟩ = (IsLocalRing.residue u ⟨x, hx⟩) ^ GenusZeroNumberField.nrm u
      rw [← map_pow]
      show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
      rw [Ideal.Quotient.eq, ValuationSubring.valuation_lt_one_iff]
      have h2 := hgF.2 x hx
      rw [← he] at h2
      simpa [GenusZeroNumberField.nrm] using h2
    ·
      have hmem : e * ((deckEquivTowerPairKer l a (sp.symm σ) : (towerPairProj l a).ker) : TowerAutPairGroup l a) * e⁻¹ ∈
          (towerPairProj l a).ker :=
        (towerPairProj l a).normal_ker.conj_mem _ (deckEquivTowerPairKer l a (sp.symm σ)).2 e
      set f'' := (deckEquivTowerPairKer l a).symm ⟨_, hmem⟩ with hf''
      have hJ : ((deckEquivTowerPairKer l a f'' : (towerPairProj l a).ker) : TowerAutPairGroup l a) =
          e * ((deckEquivTowerPairKer l a (sp.symm σ) : (towerPairProj l a).ker) : TowerAutPairGroup l a) * e⁻¹ := by
        rw [hf'', ContinuousMulEquiv.apply_symm_apply]
      have hconj : twIsConj e.1.2 (sp.symm σ) f'' := by
        intro x
        have h1 := congrArg (fun z : TowerAutPairGroup l a => z.1.2 x) hJ
        exact h1
      have h2 := hcj _ _ hconj
      rw [ContinuousMulEquiv.apply_symm_apply] at h2
      have hσ' : σ' = sp f'' := AlgEquiv.ext fun x => by rw [hc x, h2 x]
      have hal : al σ' = deckEquivTowerPairKer l a f'' := by
        show deckEquivTowerPairKer l a (sp.symm σ') = _
        rw [hσ', ContinuousMulEquiv.symm_apply_apply]
      rw [hal, hJ]
      rfl

end G
end PadicSections
