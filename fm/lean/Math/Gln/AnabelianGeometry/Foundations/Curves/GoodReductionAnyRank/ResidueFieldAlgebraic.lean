import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.ResidueFieldClosed
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.IndependentResidues

noncomputable section

namespace PadicSections
namespace G

theorem isAlgebraic_intermediateField_iff_subfield {F K : Type} [Field F] [Field K] [Algebra F K] (I : IntermediateField F K)
    (J : Subfield K) (h : ∀ x, x ∈ I ↔ x ∈ J) :
    Algebra.IsAlgebraic I K ↔ Algebra.IsAlgebraic J K := by
  let f : I →+* J :=
    { toFun := fun x => ⟨x.1, (h _).1 x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let f' : J →+* I :=
    { toFun := fun x => ⟨x.1, (h _).2 x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  constructor
  · intro hI
    exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq f' (RingHom.id K)
      (fun y => ⟨⟨y.1, (h _).1 y.2⟩, rfl⟩) (fun _ _ h => h) (by ext x; rfl)
  · intro hJ
    exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq f (RingHom.id K)
      (fun y => ⟨⟨y.1, (h _).2 y.2⟩, rfl⟩) (fun _ _ h => h) (by ext x; rfl)

theorem mem_adjoin_zmod_iff_mem_subfield_closure (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] (S : Set K) :
    ∀ x, x ∈ IntermediateField.adjoin (ZMod p) S ↔ x ∈ Subfield.closure S := by
  intro x
  rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield]
  have hr : Set.range (algebraMap (ZMod p) K) ⊆ Subfield.closure S := by
    rintro _ ⟨r, rfl⟩
    rw [← ZMod.natCast_zmod_val r, map_natCast]
    exact natCast_mem _ _
  have : Subfield.closure (Set.range (algebraMap (ZMod p) K) ∪ S) = Subfield.closure S :=
    le_antisymm (Subfield.closure_le.2 (Set.union_subset hr Subfield.subset_closure))
      (Subfield.closure_mono Set.subset_union_right)
  rw [this]

theorem exists_card_lt_residueField_isAlgebraic_closure (p : ℕ) (hp : p.Prime) (k₁ : Type) [Field k₁] [CharP k₁ p]
    (O₁ : ValuationSubring k₁) (hO₁ : O₁ ≠ ⊤) (s : Finset k₁)
    (hs : Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) :
    ∃ s' : Finset (IsLocalRing.ResidueField O₁), s'.card < s.card ∧
      Algebra.IsAlgebraic (Subfield.closure (s' : Set (IsLocalRing.ResidueField O₁)))
        (IsLocalRing.ResidueField O₁) := by
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) k₁ := ZMod.algebra k₁ p
  haveI : CharP O₁ p := (CharP.charP_iff_prime_eq_zero hp).2 (Subtype.ext (by simp))
  letI : Algebra (ZMod p) O₁ := ZMod.algebra O₁ p
  haveI hA : Algebra.IsAlgebraic (Algebra.adjoin (ZMod p) (s : Set k₁)) k₁ :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1
      ((isAlgebraic_intermediateField_iff_subfield _ _ (mem_adjoin_zmod_iff_mem_subfield_closure p _)).2 hs)
  have hB := Algebra.IsAlgebraic.trdeg_le_cardinalMk (ZMod p) (s : Set k₁)
  haveI : FaithfulSMul (ZMod p) (IsLocalRing.ResidueField O₁) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap (ZMod p) (IsLocalRing.ResidueField O₁)).injective
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis (ZMod p) (IsLocalRing.ResidueField O₁)
  let y : t → O₁ := fun i => (IsLocalRing.residue_surjective i.1).choose
  have hyr : IsScalarTower.toAlgHom (ZMod p) O₁ (IsLocalRing.ResidueField O₁) ∘ y = ((↑) : t → _) := by
    funext i; exact (IsLocalRing.residue_surjective i.1).choose_spec
  obtain ⟨c, hc⟩ : ∃ c : k₁, c ∉ O₁ := by
    by_contra hno; push_neg at hno
    exact hO₁ (eq_top_iff.2 fun x _ => hno x)
  have hc0 : c ≠ 0 := fun h => hc (h ▸ O₁.zero_mem)
  have hci : c⁻¹ ∈ O₁ := (O₁.mem_or_inv_mem c).resolve_left hc
  let x : O₁ := ⟨c⁻¹, hci⟩
  have hx : x ∈ IsLocalRing.maximalIdeal O₁ := by
    rw [ValuationSubring.valuation_lt_one_iff]
    refine lt_of_le_of_ne ((O₁.valuation_le_one_iff _).2 hci) fun he => hc ?_
    change O₁.valuation c⁻¹ = 1 at he
    rw [map_inv₀, inv_eq_one] at he
    exact (O₁.valuation_le_one_iff c).1 he.le
  have hx0 : x ≠ 0 := fun h => inv_ne_zero hc0 (congrArg Subtype.val h)
  have hind := algebraicIndependent_option_of_residues_key y (by rw [hyr]; exact ht.1) x hx hx0
  let f : O₁ →ₐ[ZMod p] k₁ :=
    { O₁.subtype with
      commutes' := fun r => RingHom.congr_fun
        (Subsingleton.elim (O₁.subtype.comp (algebraMap (ZMod p) O₁)) (algebraMap (ZMod p) k₁)) r }
  have hk := hind.map' (f := f) Subtype.val_injective
  have hC := hk.cardinalMk_le_trdeg.trans hB
  rw [Cardinal.mk_option, Finset.coe_sort_coe, Cardinal.mk_coe_finset] at hC
  have hfin : t.Finite := Cardinal.lt_aleph0_iff_set_finite.1
    ((le_self_add.trans hC).trans_lt (Cardinal.nat_lt_aleph0 _))
  have ht' : Cardinal.mk t = (hfin.toFinset.card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset, ← Finset.coe_sort_coe, hfin.coe_toFinset]
  rw [ht'] at hC
  have hC2 : hfin.toFinset.card + 1 ≤ s.card := by exact_mod_cast hC
  refine ⟨hfin.toFinset, by omega, ?_⟩
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range ((↑) : t → IsLocalRing.ResidueField O₁)))
      (IsLocalRing.ResidueField O₁) := ht.isAlgebraic
  rw [Subtype.range_coe] at h1
  have h2 := IntermediateField.isAlgebraic_adjoin_iff_top.2 h1
  rw [hfin.coe_toFinset]
  exact (isAlgebraic_intermediateField_iff_subfield _ _ (mem_adjoin_zmod_iff_mem_subfield_closure p t)).1 h2

theorem residueFieldClosedSmallerTrdeg_holds : ResidueFieldClosedSmallerTrdeg := fun p hp k₁ _ _ _ O₁ hO₁ s hs =>
  ⟨isAlgClosed_residueField_valuationSubring₃ O₁, charP_residueField_valuationSubring₂ p hp O₁, exists_card_lt_residueField_isAlgebraic_closure p hp k₁ O₁ hO₁ s hs⟩

end G
end PadicSections
