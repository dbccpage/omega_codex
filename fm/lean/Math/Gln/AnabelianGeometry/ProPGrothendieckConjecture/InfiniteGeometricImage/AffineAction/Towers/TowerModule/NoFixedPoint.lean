import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.OrthogonalWeightZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.UnipotentLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LeastTower

namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.U ProPGrothendieck.SO.C ProPGrothendieck.SO.F Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
theorem mem_imageRootWeightZeroSubgroup_of_log_eq_zero (fr : AffineActionFrame) : ForallAutomorphismPairWithLogs fun p _ Y t s _ _ => ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → ∀ x ∈ V, (∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom V l → (∀ y ∈ ImageRootWeightZeroSubgroup t s V, l y = 0) → lg s l x = 0) → x ∈ ImageRootWeightZeroSubgroup t s V := by
  intro p _ Y τ s q u a b c d V o x m h
  have f := (fr p Y τ s q u a b c d).2.2.2 V o
  generalize τ (.ofAdd 1) = t at *
  obtain ⟨S, e, -⟩ := exists_log_end_formSubmodule b o
  obtain ⟨T, e', -⟩ := exists_log_end_formSubmodule c o
  have := finiteDimensional_formSubmodule (p := p) o
  have it : ∀ n l, ((S ^ n) l).1 = (lg s)^[n] l := fun n l => by rw [Module.End.pow_apply]; exact Function.Semiconj.iterate_right (f := Subtype.val) e n l
  let W := (T.ker ⊓ ⨅ z ∈ {z | IsRootDifference (.zpowers t) V z}, (LinearMap.proj z ∘ₗ (formSubmodule V).subtype).ker) ⊓ ⨅ n, (S ^ n).range
  have w : ∀ l, l ∈ W ↔ lg t l.1 = 0 ∧ (∀ z, IsRootDifference (.zpowers t) V z → l.1 z = 0) ∧ ∀ n, ∃ l', IsZeroExtendedHom V l' ∧ l.1 = (lg s)^[n] l' := fun l => by
    simp only [W, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff, e', it, and_assoc, Subtype.exists, exists_prop, eq_comm (a := l.1)]; rfl
  have st : ∀ l ∈ W, S l ∈ W := fun l n => let ⟨n1, n2, n3⟩ := (w l).1 n; (w _).2 (e l ▸ ⟨by simpa [n1, log_zero_form] using (f l l.2).1, fun z r => by rw [(f l l.2).2 z r n1, n2 z r, mul_zero],
    fun i => let ⟨l', k, g⟩ := n3 i; ⟨_, log_form_isForm b o k, by rw [g, ← Function.iterate_succ_apply, Function.iterate_succ_apply']⟩⟩)
  refine Subgroup.subset_closure ⟨m, fun l n1 n2 n3 => ?_⟩
  obtain ⟨⟨l', k⟩, g⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero (S.restrict st)).2 fun l z => Subtype.ext (Submodule.disjoint_def.1 S.isCompl_iSup_ker_pow_iInf_range_pow.disjoint _
    (Submodule.mem_iSup_of_mem 1 (by simpa using congrArg Subtype.val z)) l.2.2)) ⟨⟨l, (n3 0).elim fun _ k => k.2 ▸ k.1⟩, (w _).2 ⟨n1, n2, n3⟩⟩
  obtain ⟨k1, k2, k3⟩ := (w _).1 k
  rw [← show lg s l' = l from (e _).symm.trans (congrArg (·.1.1) g)]
  exact h _ l'.2 fun y n => (Subgroup.closure_induction (p := fun y _ => y ∈ V ∧ l'.1 y = 0) (fun y n => ⟨n.1, n.2 _ k1 k2 k3⟩) ⟨one_mem V, form_apply_one_eq_zero l'.2⟩
    (fun y z _ _ i j => ⟨mul_mem i.1 j.1, by rw [l'.2.2.2 y i.1 z j.1, i.2, j.2, add_zero]⟩) (fun y _ i => ⟨inv_mem i.1, by rw [form_apply_inv l'.2 i.1, i.2, neg_zero]⟩) n).2
theorem mem_Hs_of_lift_pow_fixes (fr : AffineActionFrame) (tx : RootTowerProperties) : ForallLongBlocks fun _ _ Y X _ s _ _ => ∀ O : Subgroup Y.Q, IsOpen (O : Set Y.Q) → ∀ N ≠ 0, IsOpenInvariant (s ^ (N : ℕ)) O → ∀ x ∈ O, ∀ y ∈ O, (y * x * y⁻¹)⁻¹ * (s ^ N) x ∈ FrattiniTowerIntersection X O → x ∈ FrattiniTowerIntersection X O := by
  intro p _ Y τ s q u a b c d k bk O o N N0 ke x xO y yO h
  obtain ⟨tw, -, ks, -⟩ := tx p Y τ s q u a b c d k bk
  have on := mem_imageRootWeightZeroSubgroup_of_log_eq_zero fr p Y τ s q u a b c d
  beta_reduce at on
  generalize ImageRootWeightZeroSubgroup (τ (.ofAdd 1)) s = X at *
  obtain ⟨T, T', -⟩ := SO.U.t0_of p Y X O tw o
  have cn := continuous_coe_pow b.1 N
  have kh : ∀ {κ : MulAut Y.Q}, Continuous κ → PreservesSubgroupFamily X κ → IsOpenInvariant κ O → ∀ z ∈ FrattiniTowerIntersection X O, κ z ∈ FrattiniTowerIntersection X O := fun c k e z m => Subgroup.mem_iInf.2 fun i => ((T i).2.2.2 _ c k (t1_mk e)).le ⟨z, Subgroup.mem_iInf.1 m i, rfl⟩
  have k1 := kh (t1_cc y⁻¹) (tw.2 _ ⟨_, rfl⟩) (preserves_conj_of_mem o (inv_mem yO))
  have f : ∀ j : ℕ, x⁻¹ * ((conj y⁻¹ * s ^ N) ^ j) x ∈ FrattiniTowerIntersection X O := Nat.rec (by simpa using one_mem _) fun j i => by
    simpa [pow_succ', mul_assoc] using mul_mem (k1 _ h) (k1 _ (kh cn (preservesSubgroupFamily_pow b.1 ks N) ke _ i))
  refine Subgroup.mem_iInf.2 (Nat.rec xO fun i m => (T i).2.1 (on _ (T i).1 x m fun l g z => ?_))
  obtain ⟨C, le, cr⟩ := exists_cr_le_of_isOpen (T i).1
  have := normal_of_Cr cr
  have : C.FiniteIndex := have := C.quotient_finite_of_isOpen cr.1; Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨M, M0, e, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr cn)
  obtain ⟨w, hw⟩ := t1_c1 (s ^ N) y⁻¹ M
  obtain ⟨_, g'⟩ := tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero b cr 2
  refine (mul_eq_zero.1 (tendsto_nhds_unique ((g' l (VirtuallySolubleAction.logarithmCondition_mono (VirtuallySolubleAction.matrixLog_ho g) le le_rfl)).2.1 (N * M * C.index) x) (tendsto_const_nhds.congr fun j => ?_))).resolve_left (by simp [N0, M0, this.1])
  obtain ⟨v, n, r⟩ := t1_c2 e w (C.index * p ^ j)
  have := f (M * (C.index * p ^ j))
  rw [pow_mul, hw, r] at this
  have y := g.2.2 x m _ (iInf_le (FrattiniTowerStep X O) i this)
  rw [z _ (T' _ (T i).1 (iInf_le _ i) this), mul_inv_cancel_left, add_zero] at y
  rw [← pow_mul, mul_assoc (N * M), pow_mul, pow_mul s]
  exact (mul_eq_zero_of_right _ (sub_eq_zero.2 ((congrFun (t1_ci (le (mul_mem (pow_mul w _ _ ▸ pow_mem (C.pow_index_mem w) _) n)) g) _).symm.trans y))).symm
end ProPGrothendieck.SO.A.B
