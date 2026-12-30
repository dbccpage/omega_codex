import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelBijection

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

namespace InnerInertia

theorem fix {k' : Type} [Field k'] (l : ℕ) {n : ℕ} (a : Fin n → Option k') (ρ : MarkedLineTower l a ≃+* MarkedLineTower l a)
    (h1 : FixesLineCoordinate l a ρ) (h2 : ∀ c : k', ρ (cM l a c) = cM l a c) (r : RatFunc k') :
    ρ (algebraMap (RatFunc k') (MarkedLineTower l a) r) = algebraMap (RatFunc k') (MarkedLineTower l a) r := by
  have key : ρ.toRingHom.comp (algebraMap (RatFunc k') (MarkedLineTower l a)) =
      algebraMap (RatFunc k') (MarkedLineTower l a) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k'))
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RatFunc.algebraMap_C, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom]
      rw [← RatFunc.algebraMap_eq_C]
      exact h2 c
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom]
      exact h1
  exact DFunLike.congr_fun key r

theorem act_eq {K : Type} [Field K] (g : HE.GK K) (u : ValuationSubring (HE.Cl K))
    (h : ∀ x, g x ∈ u ↔ x ∈ u) : HE.act g u = u := by
  ext x
  show g.symm x ∈ u ↔ x ∈ u
  have := h (g.symm x)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem res_eq {K : Type} [Field K] (u : ValuationSubring (HE.Cl K)) (g : HE.GK K) (c : HE.Cl K)
    (hc : c ∈ u) (hgc : g c ∈ u) (hv : u.valuation (g c - c) < 1) : res u (g c) hgc = res u c hc := by
  have hm : (⟨g c - c, u.sub_mem hgc hc⟩ : u) ∈ IsLocalRing.maximalIdeal u :=
    (ValuationSubring.valuation_lt_one_iff u _).2 hv
  have h0 := (IsLocalRing.residue_eq_zero_iff _).2 hm
  unfold res
  rw [← sub_eq_zero, ← map_sub]
  convert h0 using 2

end InnerInertia

def GenusZeroDef1 : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (a : Fin n → Option (HE.Cl K)),
    PtNorm a → Fixed a → ∃ S : Set (ValuationSubring K), S.Finite ∧
      ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∃ p : ℕ, Good p l u a

set_option maxHeartbeats 1000000 in
theorem genusZero_lemma1 (hS : ExistsSpecialisationIsomorphism) (hG : GenusZeroDef1) :
    ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K] (a : Fin n → Option (HE.Cl K)),
      PtNorm a → Fixed a → ∃ S : Set (ValuationSubring K), S.Finite ∧ InertiaInnerOutside (towerPairProj l a) S := by
  intro l n hl hn K _ _ a ha hf
  obtain ⟨S, hSf, hg⟩ := hG l n hl K a ha hf
  refine ⟨S, hSf, fun u hu hb e he => ?_⟩
  obtain ⟨p, hp⟩ := hg u hu hb
  obtain ⟨sp, -, hsp⟩ := hS K p l n a u hl hn ha hp
  obtain ⟨ph, hph1, hph2, hph3⟩ := hsp e (InnerInertia.act_eq _ u he.1)
  have hcst : ∀ c : ClosureResidueField u, ph (cM l (abar u a) c) = cM l (abar u a) c := by
    intro c
    obtain ⟨⟨c', hc'⟩, rfl⟩ := IsLocalRing.residue_surjective c
    have hgc : towerPairProj l a e c' ∈ u := (he.1 c').2 hc'
    have h1 := hph2 c' hc' hgc
    rw [InnerInertia.res_eq u _ c' hc' hgc (he.2 c' hc')] at h1
    exact h1
  let eb : MarkedLineGaloisGroup l (abar u a) := AlgEquiv.ofRingEquiv (f := ph) (InnerInertia.fix l (abar u a) ph hph1 hcst)
  let f0 : MarkedLineGaloisGroup l a := sp.symm eb
  refine ⟨((deckToTowerPairKer l a f0 : (towerPairProj l a).ker) : TowerAutPairGroup l a), (deckToTowerPairKer l a f0).2,
    fun x hx => ?_⟩
  obtain ⟨σ, hσ⟩ := deckToTowerPairKer_surjective l a ⟨x, hx⟩
  have hx' : x = ((deckToTowerPairKer l a σ : (towerPairProj l a).ker) : TowerAutPairGroup l a) := by rw [hσ]
  subst hx'
  have hmem : e * ((deckToTowerPairKer l a σ : (towerPairProj l a).ker) : TowerAutPairGroup l a) * e⁻¹ ∈ (towerPairProj l a).ker :=
    (towerPairProj l a).normal_ker.conj_mem _ (deckToTowerPairKer l a σ).2 e
  obtain ⟨σ', hσ'⟩ := deckToTowerPairKer_surjective l a ⟨_, hmem⟩
  have hconj : twIsConj e.1.2 σ σ' := by
    intro z
    have := congrArg (fun w : (towerPairProj l a).ker => (w.1.1.2 : RingAut (MarkedLineTower l a)) z) hσ'
    exact this
  have h3 := hph3 σ σ' hconj
  have hsp' : sp σ' = eb * sp σ * eb⁻¹ := by
    refine AlgEquiv.ext fun z => ?_
    rw [h3 z]
    rfl
  have hσ'' : σ' = f0 * σ * f0⁻¹ := by
    have := congrArg sp.symm hsp'
    rw [ContinuousMulEquiv.symm_apply_apply] at this
    rw [this, map_mul, map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply]
  have hJ : ((deckToTowerPairKer l a σ' : (towerPairProj l a).ker) : TowerAutPairGroup l a) =
      e * ((deckToTowerPairKer l a σ : (towerPairProj l a).ker) : TowerAutPairGroup l a) * e⁻¹ := by
    rw [hσ']
  rw [← hJ, hσ'']
  apply Subtype.ext
  refine Prod.ext ?_ (RingEquiv.ext fun _ => rfl)
  show (1 : HE.GK K) = 1 * 1 * 1⁻¹
  rw [inv_one, mul_one, mul_one]

end G
end PadicSections
