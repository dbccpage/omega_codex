import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ExactTensorProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.MonomialOrbits
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerInduction
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SplitInduction
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace ExactTensorProducts
open LocalLanglandsCorrespondence
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem reidx (C : CycExt k k' d s σ η) (hd : d.Prime) (F : G → ℂ) (hF : ∀ t, ∀ a ∈ Gal k', F (t * a) = F t) :
    ∑ᶠ t : Gal k ⧸ (Gal k').subgroupOf (Gal k), F (t.out : G) = ∑ j ∈ Finset.range d, F (s ^ j)⁻¹ := by
  have : NeZero d := ⟨hd.ne_zero⟩
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  set S : Gal k := ⟨s, C.mem⟩ with hS
  have pw : ∀ j : ℕ, Multiplicative.toAdd (ξ (S ^ j)) = (j : ZMod d) := fun j => by
    rw [map_pow, hs, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
  have eq : ∀ (j : ℕ) (a : Gal k), ((QuotientGroup.mk (S ^ j)⁻¹ : Gal k ⧸ (Gal k').subgroupOf (Gal k)) = QuotientGroup.mk a) ↔
      (j : ZMod d) + Multiplicative.toAdd (ξ a) = 0 := fun j a => by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, ← hξ, inv_inv, map_mul, ← pw, ← toAdd_mul, toAdd_eq_zero]
  have bij : Function.Bijective fun j : Fin d => (QuotientGroup.mk (S ^ (j : ℕ))⁻¹ : Gal k ⧸ (Gal k').subgroupOf (Gal k)) := by
    refine ⟨fun i j e => ?_, fun t => ?_⟩
    · have := (eq _ _).1 e
      rw [map_inv, toAdd_inv, pw, ← sub_eq_add_neg, sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i.2,
        Nat.mod_eq_of_lt j.2] at this
      exact Fin.ext this
    · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective t
      exact ⟨⟨(-Multiplicative.toAdd (ξ a)).val, ZMod.val_lt _⟩, (eq _ _).2 (by simp)⟩
  rw [Finset.sum_range, ← finsum_eq_sum_of_fintype]
  refine (finsum_eq_of_bijective _ bij fun j => ?_).symm
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((Gal k').subgroupOf (Gal k)) (S ^ (j : ℕ))⁻¹
  rw [ha]
  exact (hF _ _ (Subgroup.mem_subgroupOf.1 a.2)).symm
theorem pow_res (C : CycExt k k' d s σ η) (j : ℕ) (a : k') : ((σ ^ j) a : Qb) = (s ^ j) a := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ← ih, ← C.res]; rfl
theorem wS_eq_zero_of_notMem_WW (A : Isob k) (P : Ideal Zb) {g : G} (hg : g ∉ WW k P) : wS A P g = 0 := by
  by_cases hP : P.IsMaximal
  · rw [weilSystem_eq_localChar_of_isMaximal A hP]
    exact (isWeilCharacter_iff.1 (CharacterInduction.isCharacter_isobaricParameter (PolarisedDeformation.pt k P hP) A)).not_mem hg
  · rw [weilSystem_eq_zero_of_not_isMaximal A hP]; rfl
theorem wS_eq_zero_of_notMem_gal (A : Isob k) (P : Ideal Zb) {g : G} (hg : g ∉ Gal k) : wS A P g = 0 := by
  by_cases hP : P.IsMaximal
  · exact wS_eq_zero_of_notMem_WW A P fun m => hg (WeilDeligneTheory.weilGroup_le_loc m).2
  · rw [weilSystem_eq_zero_of_not_isMaximal A hP]; rfl
theorem weilSystem_finset_sum (W : WsA) {ι : Type} (T : Finset ι) (f : ι → Isob k) : wS (∑ i ∈ T, f i) = ∑ i ∈ T, wS (f i) := by
  induction T using Finset.induction_on with
  | empty =>
    have := (W k 0 0).2.1
    simpa using this
  | insert i T hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, (W k _ _).2.1, ih]
theorem characterSystem_eq_induced_of_twist_eq (W : WsA) (C : CycExt k k' d s σ η) (hd : d.Prime) {A : Isob k} {B : Isob k'} (hb : wS (orb σ d B) = CharacterSystemRestriction k' (wS A))
    (ht : twI η A = A) : wS A = IndS k k' (wS B) := by
  funext P g
  by_cases hg : g ∈ Gal k'
  · have e1 : wS A P g = CharacterSystemRestriction k' (wS A) P g := by
      by_cases m : g ∈ WW k' P
      · rw [CharacterSystemRestriction, restrictConjCharacter_of_mem m]; simp
      · rw [CharacterSystemRestriction, restrictConjCharacter_of_not_mem m]
        by_cases hP : P.IsMaximal
        · exact wS_eq_zero_of_notMem_WW A P fun m' => m (((weil.sub (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt k' P hP) ⟨C.le, rfl⟩).1).ge ⟨m', hg⟩)
        · rw [weilSystem_eq_zero_of_not_isMaximal A hP]; rfl
    rw [e1, ← hb, orb, weilSystem_finset_sum W, Finset.sum_apply, Finset.sum_apply, IndS,
      reidx C hd (fun t => wS B (t⁻¹ • P) (t⁻¹ * g * t)) fun t a ha => by
        have := (W k' B B).1.2.2 a⁻¹ (inv_mem ha) (t⁻¹ • P) (t⁻¹ * g * t)
        rw [← this, mul_inv_rev, mul_smul]
        simp only [mul_assoc, inv_inv]]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(W k' B B).2.2.2.2.2.2 (s ^ j) (σ ^ j) (pow_res C j), inv_inv]
  · obtain ⟨χ, hχ, ar⟩ := C.eta
    have z : wS A P g = 0 := by
      by_cases hP : P.IsMaximal
      swap
      · rw [weilSystem_eq_zero_of_not_isMaximal A hP]; rfl
      by_cases m : g ∈ WW k P
      swap
      · exact wS_eq_zero_of_notMem_WW A P m
      have e := congrFun (congrFun ((W k A A).2.2.2.1 χ η ⟨k', inferInstance, fun g m => (hχ g).2 m⟩ ar) P) g
      have g2 : g ∈ Gal k := (WeilDeligneTheory.weilGroup_le_loc m).2
      rw [ht, Pi.mul_apply, Pi.mul_apply, cS, if_pos hP, restrictConjCharacter_of_mem m, inv_one, one_mul, mul_one, subgroupExtendByZero_of_mem₂ _ g2] at e
      by_contra c
      exact hg ((hχ ⟨g, g2⟩).1 (Units.ext (mul_left_cancel₀ c (by rw [← e]; simp))))
    rw [z, IndS]
    refine (finsum_eq_zero_of_forall_eq_zero fun t => wS_eq_zero_of_notMem_gal B _ fun m => hg ?_).symm
    have := bct.normal_of_cyclicExtension C _ t.out.2 _ m
    simpa [mul_assoc] using this
end ExactTensorProducts
theorem xC (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hS : FamilySpansTotallyComplex) (hR : SpanningFamilyReciprocity) (ac : CyclicInductionAndBaseChange) (tw : TwF) (W : WsA) : WeakCyclicLiftsExact₂ := by
  intro k k' _ _ d s σ η C hd b A A' uA uA'
  have b' : IsTowerOverCMField k' := by
    obtain ⟨k₀, _, n, cm, t⟩ := b
    exact ⟨k₀, inferInstance, n + 1, cm, PrimeCyclicTowerLe.step n k₀ k k' d s σ η C t hd⟩
  obtain ⟨ai, bc, -⟩ := ac k k' d s σ η C hd ((tw.2.2.2.2.2.1 k).2.1 (Or.inr b))
  have x : ∀ {A : Isob k} {A' : Isob k'}, AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → IsExactBaseChange₂ k' A A' := fun u u' w =>
    ExactTensorProducts.xbc I Z hS hR b b' C.le (At.exists_unitary_weakBaseChange I C.le bc) (fun B uB => by
      obtain ⟨X, a, c, -⟩ := InductionAlongTowers.hasAutomorphicInduction_of_unitary C.le ai B uB
      exact ⟨X, a, c⟩) u u' w
  refine ⟨x uA uA', fun w => ⟨uA, ?_⟩⟩
  obtain ⟨hb, ht⟩ := ((I.p1 k k' d s σ η C hd A A A' A' uA uA uA' uA').2.1).1 w
  exact ExactTensorProducts.characterSystem_eq_induced_of_twist_eq W C hd (x uA (BaseChangeAndInduction.TwistActionPoleCount.unit_orb σ d uA') hb).2 ht
end SolubleTowers.N
