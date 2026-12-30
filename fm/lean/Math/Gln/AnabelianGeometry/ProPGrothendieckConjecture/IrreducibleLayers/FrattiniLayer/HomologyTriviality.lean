import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniLayerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.FrattiniOpen
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CyclotomicCharacter.InfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.OpenSubgroupCriterionFirstCase
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem trivial_on_homology_of_trivial_on_layer {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] {O : Subgroup Q} (cr : IsOpenCharacteristicSubgroup O) {c : MulAut Q} (cc : Continuous c)
    (h : ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ c = l) (l : Q →* Multiplicative ℤ_[p]) (cl : Continuous l) (y : Q) : l (c y) = l y := by
  have := O.quotient_finite_of_isOpen cr.1
  obtain ⟨n, n0, -, m⟩ := O.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite y
  have cz : Continuous (zC p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  have := congrFun (h (Set.indicator O fun u => zC p (l u).toAdd) ⟨IsClopen.continuous_indicator ⟨O.isClosed_of_isOpen cr.1, cr.1⟩ (cz.comp cl), fun u => Set.indicator_of_notMem (f := _),
    fun u s v t => by rw [Set.indicator_of_mem s, Set.indicator_of_mem t, Set.indicator_of_mem (mul_mem s t), map_mul, toAdd_mul, map_add]⟩) (y ^ n)
  rw [Function.comp_apply, Set.indicator_of_mem m, Set.indicator_of_mem (cr.2 c cc _ m), map_pow c, map_pow l, map_pow l, toAdd_pow, toAdd_pow] at this
  exact Multiplicative.toAdd.injective (nsmul_right_injective n0.ne' (((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective) this))
theorem auxiliaryStatement_of_irreducibleLayersCriterion (t2 : ProPGrothendieck.IR.T2) (r4 : ProPGrothendieck.IR.R4) (vg : ProPGrothendieck.IR.CofinalIrreducibilityCriterion) (hif : ProPGrothendieck.IR.IrreducibleLayersCriterion) : ProPGrothendieck.IR.BB := by
  intro p _ K _ hp hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π a1 a2 hj hi hπ ho hk a8 g a b hs hpro hc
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
  refine ⟨fun ⟨O, cr, ph, ir⟩ => ?_, fun gl => ?_⟩
  swap
  · obtain ⟨V, o, ph⟩ := exists_isOpen_frattini hs
    obtain ⟨O, le, cr, ir⟩ := exists_irreducible_layer_le gl V o
    exact ⟨O, cr, fun f c => le.trans (ph f c), ir⟩
  obtain ⟨_, _, _, _, u⟩ := ac t2 O cr ir
  obtain ⟨_, _, _, _, v⟩ := ac r4 O cr ir
  obtain ⟨_, _, _, _, w⟩ := ac vg O cr ir
  refine w (by_contra fun r => ?_) (.inl ph)
  have := isGalois_of_isAlgClosed_of_charZero F
  have hF : IsSubPadic p F := OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K _ hK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, a1.symm⟩))
  have nm : (Ge F).Normal := ⟨fun k a g => (_root_.mem_fixingSubgroup_iff _).2 fun x (b : IsAlgebraic K x) => by
    have : k (g.symm x) = g.symm x := (_root_.mem_fixingSubgroup_iff _).1 a _ (b.algHom (g.symm.restrictScalars K).toAlgHom)
    change g (k (g.symm x)) = x
    rw [this, g.apply_symm_apply]⟩
  have : NeZero (p - 1) := ⟨(Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'⟩
  refine MarkedSurfaceGroups.infinite_range_cyclotomicCharacter_of_subPadic (Ω := Ω) hF (Set.Finite.subset (s := (rootsOfUnity (p - 1) ℤ_[p] : Set ℤ_[p]ˣ)) (inferInstance : Finite (rootsOfUnity (p - 1) ℤ_[p])) ?_)
  rintro _ ⟨s, rfl⟩
  obtain ⟨e, rfl⟩ := ho s
  have ck : ∀ e, Continuous (κ e) := fun e => (continuous_action_of_conj_embedding hj hi hκ).comp (Continuous.prodMk_right e)
  obtain ⟨n, n0, hn⟩ := v (u ph) r (κ e) (Subgroup.le_normalizer_map κ ⟨e, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) (ck e)
  rw [← map_pow] at hn
  obtain ⟨l, m, cl, cm, o⟩ := FinitelyGeneratedFields.et_ex_one hs
  have := hc (e ^ n) _ (hκ _) l m cl cm
  simp only [om, Function.comp_apply, trivial_on_homology_of_trivial_on_layer cr (ck _) hn l cl, trivial_on_homology_of_trivial_on_layer cr (ck _) hn m cm] at this o
  rw [o, mul_one] at this
  exact by_contra fun h' => (FinitelyGeneratedFields.ab p ℂ _ hp h').1 n n0
    ((map_pow (((cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut (Ω ≃ₐ[F] Ω) Ω)).comp π) e n).symm.trans (Units.ext this.symm))
end ProPGrothendieck.IR
