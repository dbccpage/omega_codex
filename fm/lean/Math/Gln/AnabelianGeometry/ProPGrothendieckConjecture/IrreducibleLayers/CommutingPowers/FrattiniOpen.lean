import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowersStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Descent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.FiniteIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.OpenSubgroupCriterionFirstCase
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem exists_isOpen_frattini {p g : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {a b : Fin g → Q} (hs : IsProPSurfaceGroup p a b) : ∃ U : Subgroup Q, IsOpen (U : Set Q) ∧ LiesInFrattiniSubgroup p U := by
  have : Finite {f : Q →* Multiplicative (ZMod p) // Continuous f} := .of_injective (fun f => (f.1 ∘ a, f.1 ∘ b)) fun f f' e => Subtype.ext
    ((hs.2.2 (Multiplicative (ZMod p)) (.of_card (n := 1) (by simp)) _ _ (surface_relation_eq_one_of_comm _ _)).unique ⟨(IsLocallyConstant.iff_continuous _).2 f.2, congrArg Prod.fst e, congrArg Prod.snd e⟩
      ⟨(IsLocallyConstant.iff_continuous _).2 f'.2, rfl, rfl⟩)
  refine ⟨⨅ f : {f : Q →* Multiplicative (ZMod p) // Continuous f}, f.1.ker, ?_, fun f c => iInf_le_of_le ⟨f, c⟩ le_rfl⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun f => (isOpen_discrete {1}).preimage f.2
theorem oneLayerCriterionIff_of (t2 : T2) (r3 : R3) (vb : SmallLayersNoCommutingPowers) (vg : CofinalIrreducibilityCriterion) (hif : IrreducibleLayersCriterion) : OneLayerCriterionIff := by
  rintro p _ K _ hp hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π a1 a2 hj hi hπ ho hk a8 g a b _ hs hpro hc rfl
  rw [← propext (hif p K hp hK Ω Q E F A R j π a1 a2 hj hi hπ ho hk a8 g a b hs hpro hc)]
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := hK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  have k2 : ∀ d, κ (j d) = MulAut.conj d := fun d => MulEquiv.ext fun u => hi (by rw [hκ]; simp)
  have n1 : MulAut.conj.range ≤ ((Ge F).comap π).map κ := by
    rintro _ ⟨q, rfl⟩
    exact ⟨j q, Subgroup.ker_le_comap _ _ (hk.ge ⟨q, rfl⟩), k2 q⟩
  have n2 : ∀ k ∈ ((Ge F).comap π).map κ, Continuous k ∧ ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ a) (k ∘ b) l m = om p a b l m := by
    rintro _ ⟨e, o, rfl⟩
    refine ⟨(continuous_action_of_conj_embedding hj hi hκ).comp (Continuous.prodMk_right e), fun l m u v => ?_⟩
    rw [hc e _ (hκ e) l m u v, CurvesBelowTowersStatements.chi_eq p (algebraicClosure K Ω).val.toRingHom 1 (π e).toRingEquiv
      fun z => ((_root_.mem_fixingSubgroup_iff _).1 o z (mem_algebraicClosure_iff.1 z.2)).symm, map_one, Units.val_one, one_mul]
  have eq : {k : Q → Q | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹} = cs (((Ge F).comap π).map κ) := Set.ext fun c =>
    ⟨fun ⟨e, e1, e2⟩ => ⟨_, ⟨e, e1, rfl⟩, funext fun q => hi (by rw [e2, hκ])⟩, by rintro ⟨_, ⟨e, e1, rfl⟩, rfl⟩; exact ⟨e, e1, hκ e⟩⟩
  rw [eq]
  have : CompactSpace ((Ge F).comap π) := isCompact_iff_compactSpace.1 ((isClosed_Ge F).preimage hπ).isCompact
  have ac : ∀ {T}, ForallCompactLayerPair T → ∀ O, IsOpenCharacteristicSubgroup O → ActsIrreduciblyOnLayer p (cs (((Ge F).comap π).map κ)) O → ∃ M h x χ, T p Q (((Ge F).comap π).map κ) M O O h x χ := fun H O cr ir => by
    obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b _ hp (fun N o _ => hpro ⟨N, o⟩) hs n1 n2 O cr.1
    obtain ⟨M, hM⟩ := exists_subgroup_fixing_additive_homs (p := p) (((Ge F).comap π).map κ) O
    exact ⟨M, h, x, χ, H p Q g a b _ hp (fun N o _ => hpro ⟨N, o⟩) hs n1 n2 ((Ge F).comap π) (κ.comp (Subgroup.subtype _)) M O O h x χ
      ((continuous_action_of_conj_embedding hj hi hκ).comp (continuous_subtype_val.prodMap continuous_id)) (by rw [MonoidHom.range_comp, Subgroup.range_subtype]) cr cr le_rfl u hM ir⟩
  tfae_have 1 → 2 := fun ⟨O, cr, ph, ir, va⟩ => by
    obtain ⟨_, _, _, _, u⟩ := ac t2 O cr ir
    obtain ⟨_, _, _, _, v⟩ := ac r3 O cr ir
    exact ⟨O, cr, ir, v (u ph) va, .inl ph⟩
  tfae_have 2 → 3 := fun ⟨O, cr, ir, r2, pn⟩ => by
    obtain ⟨_, _, _, _, u⟩ := ac vg O cr ir
    exact u r2 pn
  tfae_have 3 → 1 := fun gl => by
    obtain ⟨O, -, cr, ir⟩ := exists_irreducible_layer_le gl ⊤ isOpen_univ
    obtain ⟨_, _, _, _, U, u⟩ := ac vb O cr ir
    obtain ⟨V, o, ph⟩ := exists_isOpen_frattini hs
    obtain ⟨O, le, cr, ir⟩ := exists_irreducible_layer_le gl (U.toSubgroup ⊓ V) (U.isOpen.inter o)
    exact ⟨O, cr, fun f c => (le.trans inf_le_right).trans (ph f c), ir, u O (le.trans inf_le_left) cr⟩
  tfae_finish
end ProPGrothendieck.IR
