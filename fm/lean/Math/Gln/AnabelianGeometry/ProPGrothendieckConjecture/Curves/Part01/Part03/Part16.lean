import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Multiplicative
theorem groupTupleAuxiliaryLemma_holds : ProPGrothendieck.CurveTowers.A.GroupTupleAuxiliaryLemma := by
  intro p hp Q _ _ _ _ _ r x _ ⟨pro, fe⟩ S hS
  obtain ⟨e, he⟩ := pro S.toOpenSubgroup
  have : Finite (Q ⧸ S.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ S.isOpen'
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have c1 : Nat.card (Q ⧸ S.toSubgroup) = p ^ e := he
  have c2 : Nat.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2 := by simp [sq]
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := fe _ (.of_card c2) fun i => if i = 0 then ofAdd (1, 0) else ofAdd (0, 1)
  have : ∀ i, ∃ w ∈ Subgroup.closure {x 0, x 1}, (w : Q ⧸ S.toSubgroup) = x i ∧ (x i ∈ Subgroup.closure {x 0, x 1} → w = x i) := fun i => by
    by_cases h : x i ∈ Subgroup.closure {x 0, x 1}
    · exact ⟨_, h, rfl, fun _ => rfl⟩
    obtain ⟨s, a, w, b, c⟩ := Subgroup.mem_sup_of_normal_left.1 (hS.ge (Subgroup.mem_top (x i)))
    exact ⟨w, b, by rw [← c, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff s).2 a, one_mul], fun o => (h o).elim⟩
  choose w w1 w2 w3 using this
  let g := (QuotientGroup.mk' S.toSubgroup).prod φ
  obtain ⟨t', ⟨lc, ht⟩, -⟩ := fe ((Subgroup.closure {x 0, x 1}).map g) ((IsPGroup.of_card (n := e + 2) (by rw [Nat.card_prod, c1, c2, pow_add])).to_subgroup _) fun i => ⟨_, w i, w1 i, rfl⟩
  let t := (Subgroup.subtype _).comp t'
  have lt : IsLocallyConstant t := lc.comp Subtype.val
  have tx : ∀ i, t (x i) = g (w i) := fun i => congrArg Subtype.val (congrFun ht i)
  have t0 : t (x 0) = g (x 0) := by rw [tx, w3 0 (Subgroup.subset_closure (by simp))]
  have t1 : t (x 1) = g (x 1) := by rw [tx, w3 1 (Subgroup.subset_closure (by simp))]
  have u := (fe _ (.of_card c1) fun i => (x i : Q ⧸ S.toSubgroup)).unique (y₁ := (MonoidHom.fst _ _).comp t) (y₂ := QuotientGroup.mk' _)
    ⟨lt.comp Prod.fst, funext fun i => (congrArg Prod.fst (tx i)).trans (w2 i)⟩ ⟨by
      have := QuotientGroup.discreteTopology S.isOpen'
      exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, rfl⟩
  refine ⟨⟨⟨t.ker, lt {1}⟩, inferInstance⟩, fun y m => (QuotientGroup.eq_one_iff (N := S.toSubgroup) y).1 ((DFunLike.congr_fun u y).symm.trans (congrArg Prod.fst m)),
    eq_top_iff.2 fun y _ => ?_, fun ⟨q, hq⟩ => ?_⟩
  · obtain ⟨c, m, o⟩ := (t' y).2
    have : t c = g c := MonoidHom.eqOn_closure (by rintro _ (rfl | rfl); exacts [t0, t1]) m
    rw [← inv_mul_cancel_right y c]
    refine mul_mem (Subgroup.mem_sup_left (show t _ = 1 from ?_)) (Subgroup.mem_sup_right m)
    rw [map_mul, map_inv, this, o]
    exact mul_inv_cancel _
  · obtain ⟨a, ha⟩ := hq (x 0)
    obtain ⟨b, hb⟩ := hq (x 1)
    have A : a • (QuotientGroup.kerLift t q).2.toAdd = (1, 0) := congrArg (·.2.toAdd) (((map_zpow _ _ _).symm.trans (congrArg (QuotientGroup.kerLift t) ha)).trans t0) |>.trans
      (congrArg toAdd (congrFun hφ 0))
    have B : b • (QuotientGroup.kerLift t q).2.toAdd = (0, 1) := congrArg (·.2.toAdd) (((map_zpow _ _ _).symm.trans (congrArg (QuotientGroup.kerLift t) hb)).trans t1) |>.trans
      ((congrArg toAdd (congrFun hφ 1)).trans (by simp))
    generalize (QuotientGroup.kerLift t q).2.toAdd = v at A B
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd] at A B
    simp only [zsmul_eq_mul] at A B
    exact one_ne_zero (α := ZMod p) (by linear_combination (b * v.1) * A.2 - (b * v.2) * A.1 - B.2)
theorem groupTupleAuxiliaryLemma_proof : ProPGrothendieck.CurveTowers.A.GroupTupleAuxiliaryLemma := groupTupleAuxiliaryLemma_holds
end ProPGrothendieck.CurveTowers.A
