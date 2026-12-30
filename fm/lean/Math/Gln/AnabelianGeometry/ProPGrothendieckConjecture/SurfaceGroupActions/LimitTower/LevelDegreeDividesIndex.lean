import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.FaithfulCompactAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField
section
variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]
theorem relfinrank_adjoin_coe_eq_finrank (M : IntermediateField k L) (f : M) : relfinrank k⟮(f : L)⟯ M = Module.finrank k⟮f⟯ M := by
  have h := relfinrank_map_map k⟮f⟯ ⊤ M.val
  rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val, relfinrank_top_right] at h
  exact h
theorem exists_algebraMap_eq_of_forall_mem_place [IsAlgClosed k] (f : L) (h : ∀ O : Place k L, f ∈ O.1) : ∃ c, algebraMap k L c = f := by
  by_contra hn
  let R : Subring L := (algebraMap k L).range
  have : IsIntegrallyClosedIn R L := by
    refine isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} hx => ?_⟩
    let _ : Algebra k R := (algebraMap k L).rangeRestrict.toAlgebra
    have : IsScalarTower k R L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsIntegral k R := Algebra.isIntegral_of_surjective (algebraMap k L).rangeRestrict_surjective
    have h1 : IsIntegral k x := isIntegral_trans x hx
    obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.mp (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h1))
    exact ⟨⟨x, c, hc⟩, rfl⟩
  obtain ⟨V, h1, h2⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := f) (R := R) hn
  exact h2 (h ⟨V, fun c => h1 ⟨c, rfl⟩, fun e => h2 (e ▸ trivial)⟩)
end
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem finrank_adjoin_eq_zero_iff (f : F) : Module.finrank k⟮f⟯ F = 0 ↔ ∃ c, algebraMap k F c = f := by
  constructor
  · intro h
    by_cases hf : IsAlgebraic k f
    · obtain ⟨c, hc⟩ := const_of_algebraic hf
      exact ⟨c, hc.symm⟩
    · have := (poleDivisorDegree_holds₂ f hf).1
      exact absurd h Module.finrank_pos.ne'
  · rintro ⟨c, rfl⟩
    refine Module.finrank_of_not_finite fun h => ?_
    have : FiniteDimensional k k⟮algebraMap k F c⟯ := adjoin.finiteDimensional isIntegral_algebraMap
    have : Module.Finite k F := Module.Finite.trans k⟮algebraMap k F c⟯ F
    exact (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).2 RatFunc.transcendental_X
      (Algebra.IsAlgebraic.isAlgebraic (R := k) _)
theorem finrank_adjoin_eq_finsum_poles (f : F) : (Module.finrank k⟮f⟯ F : ℤ) = ∑ᶠ V : Place k F, max 0 (-ord V f) := by
  by_cases hf : IsAlgebraic k f
  · obtain ⟨c, rfl⟩ := const_of_algebraic hf
    rw [(finrank_adjoin_eq_zero_iff _).2 ⟨c, rfl⟩]
    simp [ord_const]
  · exact (poleDivisorDegree_holds₂ f hf).2
theorem finite_support_pole_order (f : F) : (Function.support fun V : Place k F => max 0 (-ord V f)).Finite :=
  (ord_finite f).subset fun V hV h => hV (by simp only at h ⊢; rw [h]; rfl)
theorem finrank_adjoin_le_add_of_pole_order_le (f g s : F) (h : ∀ V : Place k F, max 0 (-ord V s) ≤ max 0 (-ord V f) + max 0 (-ord V g)) :
    Module.finrank k⟮s⟯ F ≤ Module.finrank k⟮f⟯ F + Module.finrank k⟮g⟯ F := by
  zify
  rw [finrank_adjoin_eq_finsum_poles, finrank_adjoin_eq_finsum_poles, finrank_adjoin_eq_finsum_poles, ← finsum_add_distrib (finite_support_pole_order f) (finite_support_pole_order g)]
  exact finsum_le_finsum' (finite_support_pole_order s) (((finite_support_pole_order f).union (finite_support_pole_order g)).subset (Function.support_add _ _)) h
theorem finrank_adjoin_add_le (f g : F) : Module.finrank k⟮f + g⟯ F ≤ Module.finrank k⟮f⟯ F + Module.finrank k⟮g⟯ F := by
  refine finrank_adjoin_le_add_of_pole_order_le f g _ fun V => ?_
  rcases ord_add_ge V (n := min (ord V f) (ord V g)) (Or.inr (min_le_left _ _)) (Or.inr (min_le_right _ _)) with h | h
  · rw [h, ord_zero]; omega
  · omega
theorem finrank_adjoin_mul_le (f g : F) : Module.finrank k⟮f * g⟯ F ≤ Module.finrank k⟮f⟯ F + Module.finrank k⟮g⟯ F := by
  refine finrank_adjoin_le_add_of_pole_order_le f g _ fun V => ?_
  by_cases hf : f = 0
  · rw [hf, zero_mul, ord_zero]; omega
  by_cases hg : g = 0
  · rw [hg, mul_zero, ord_zero]; omega
  rw [ord_mul V hf hg]; omega
theorem exists_single_pole_of_order (P : Place k F) (m : ℕ) (hm : 2 * gen k F < m) :
    ∃ f : F, Module.finrank k⟮f⟯ F = m ∧ ord P f = -m ∧ ∀ V : Place k F, f ∉ V.1 ↔ V = P := by
  classical
  have h1 := (riemann_roch_of_large_deg (D := Finsupp.single P (m : ℤ)) (by rw [deg_single]; omega)).2
  have h2 := (riemann_roch_of_large_deg (D := Finsupp.single P ((m : ℤ) - 1)) (by rw [deg_single]; omega)).2
  rw [deg_single, dim_eq_finrank_riemannRochSpace] at h1 h2
  have h3 : ¬ RiemannRochSubspace₄ (Finsupp.single P (m : ℤ)) ≤ RiemannRochSubspace₄ (Finsupp.single P ((m : ℤ) - 1)) := fun h => by
    have := riemannRochSpace_finiteDimensional (Finsupp.single P ((m : ℤ) - 1))
    have := Submodule.finrank_mono h
    omega
  obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 h3
  rw [mem_riemannRochSpace_iff₆] at hf hf'
  push Not at hf'
  obtain ⟨h0, W, hW⟩ := hf'
  have hf := hf.resolve_left h0
  have ho : ∀ V, V ≠ P → 0 ≤ ord V f := fun V hV => by
    have := hf V
    rwa [Finsupp.single_eq_of_ne hV, neg_zero] at this
  have hP : ord P f = -m := by
    by_cases e : W = P
    · subst e
      have := hf W
      rw [Finsupp.single_eq_same] at this hW
      omega
    · have := ho W e
      rw [Finsupp.single_eq_of_ne e] at hW
      omega
  refine ⟨f, ?_, hP, fun V => ?_⟩
  · zify
    rw [finrank_adjoin_eq_finsum_poles, finsum_eq_single _ P fun V hV => by have := ho V hV; omega, hP]
    omega
  · rw [mem_iff_ord]
    refine ⟨fun h => by_contra fun e => h (ho V e), fun e => ?_⟩
    rw [e, hP]; omega
end
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {L : Type} [Field L] [Algebra k L] (M : IntermediateField k L)
  [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [IsScalarTower k (RatFunc k) M]
theorem relfinrank_adjoin_eq_finsum_poles (f : M) : (relfinrank k⟮(f : L)⟯ M : ℤ) = ∑ᶠ V : Place k M, max 0 (-ord V f) := by
  rw [relfinrank_adjoin_coe_eq_finrank, finrank_adjoin_eq_finsum_poles]
end
section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
variable {k L Q : Type} [Field k] [Field L] [Algebra k L] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  {af : Q →* RingAut L}
omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem lin_comp_subtype (h : ProfiniteSurfaceGroupLocal.Lin k af) (N : Subgroup Q) : ProfiniteSurfaceGroupLocal.Lin k (af.comp N.subtype) :=
  ⟨fun f c => h.1 f.1 c, fun z => (h.2 z).preimage continuous_subtype_val⟩
omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem fix_comp_subtype_fx (h : ProfiniteSurfaceGroupLocal.Lin k af) (N : Subgroup Q) : ProfiniteSurfaceGroupLocal.Fix (af.comp N.subtype) (fx k af N).val := fun z =>
  ⟨fun hz => ⟨⟨z, (mem_fixedField_iff_of_linear_action k Q L af h N z).2 fun d hd => hz ⟨d, hd⟩⟩, rfl⟩,
    fun ⟨m, hm⟩ f => hm ▸ (mem_fixedField_iff_of_linear_action k Q L af h N m.1).1 m.2 f.1 f.2⟩
omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem fx_le_fx_of_le (h : ProfiniteSurfaceGroupLocal.Lin k af) {N N' : Subgroup Q} (e : N' ≤ N) : fx k af N ≤ fx k af N' := fun z hz =>
  (mem_fixedField_iff_of_linear_action k Q L af h _ z).2 fun d hd => (mem_fixedField_iff_of_linear_action k Q L af h _ z).1 hz d (e hd)
theorem relfinrank_fx_dvd_index (h : ProfiniteSurfaceGroupLocal.Lin k af) (N N' : OpenSubgroup Q) (e : N' ≤ N) :
    relfinrank (fx k af N) (fx k af N') ∣ N'.toSubgroup.index := by
  have : CompactSpace N.toSubgroup := isCompact_iff_compactSpace.1 N.isClosed.isCompact
  have hO := (lin_comp_subtype h N.toSubgroup).2
  have hF : ∀ z : L, (∀ f, af.comp N.toSubgroup.subtype f z = z) → z ∈ Set.range (algebraMap (fx k af N) L) :=
    fun z hz => (fix_comp_subtype_fx h _ z).1 hz
  have hM : ∀ f (m : fx k af N), af.comp N.toSubgroup.subtype f (algebraMap _ L m) = algebraMap _ L m :=
    fun f m => (fix_comp_subtype_fx h _ m.1).2 ⟨m, rfl⟩ f
  have := isGalois_of_isOpen_stabiliser hO hF
  have hs : Function.Surjective (actionToAlgEquiv hM) := fun δ => by
    obtain ⟨f, hf⟩ := exists_group_element_eq_algEquiv hO hF hM δ
    exact ⟨f, AlgEquiv.ext hf⟩
  rw [relfinrank_eq_finrank_of_le (fx_le_fx_of_le h e), IntermediateField.finrank_eq_fixingSubgroup_index,
    ← Subgroup.index_comap_of_surjective _ hs]
  refine (Subgroup.index_dvd_of_le (H := N'.toSubgroup.subgroupOf N.toSubgroup) fun f hf => ?_).trans
    (Subgroup.relIndex_dvd_index_of_le e)
  rw [Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff]
  exact fun x hx => (mem_fixedField_iff_of_linear_action k Q L af h _ x).1 hx f.1 hf
end
end ProPGrothendieck.SurfaceActionLimitTower.C
