import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.LieAlgebra.TangentMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.HyperbolicCurves (lg)
section
variable {C V : Type} [Field C] [AddCommGroup V] [Module C V] [FiniteDimensional C V]
def wcE (N : End C V) (z : C) : Prop := ∃ v ≠ 0, N v = z • v
theorem eigenvalue_iff_charpoly_eval_eq_zero {N : End C V} {z : C} : wcE N z ↔ N.charpoly.eval z = 0 := Iff.trans ⟨fun ⟨_, a, b⟩ => End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 b, a⟩,
  fun h => h.exists_hasEigenvector.imp fun _ k => ⟨k.2, k.apply_eq_smul⟩⟩ (End.hasEigenvalue_iff_isRoot_charpoly N z)
theorem eigenvalue_add_eq_of_weights_on_line [IsAlgClosed C] [CharZero C] (N N' : End C V) {c c' : C} (c0 : c ≠ 0) (h0 : ∀ z, wcE N z → z = c)
    (h : ∀ t : ℕ, c + t * c' ≠ 0 → ∀ z, wcE (N + (t : C) • N') z → z = 0 ∨ z = c + t * c' ∨ z = 2 * (c + t * c')) {z} (e : wcE (N + N') z) : z = c + c' := by
  let b := finBasis C V
  let g (w : C[X]) := (scalar _ w - ((LinearMap.toMatrix b b N).map Polynomial.C + (X : C[X]) • (LinearMap.toMatrix b b N').map Polynomial.C)).det
  have ev : ∀ w t, (g w).eval t = (N + t • N').charpoly.eval (w.eval t) := fun w t => by
    rw [← LinearMap.charpoly_toMatrix _ b, Matrix.eval_charpoly, ← coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j
    simp [diagonal_apply, apply_ite (eval t), mul_comm t]
  have cp : ∀ (M : End C V) a, (∀ z, wcE M z → z = a) → ∀ w, M.charpoly.eval w = (w - a) ^ finrank C V := fun M a k w => by
    rw [(IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic, Multiset.eq_replicate_of_mem fun z m => k z (eigenvalue_iff_charpoly_eval_eq_zero.2 (isRoot_of_mem_roots m)),
      IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]
    simp
  let k : C[X] := Polynomial.C c + X * Polynomial.C c'
  have ek : ∀ t, k.eval t = c + t * c' := fun t => by simp [k, mul_comm t]
  have q : g 0 * g (2 * k) * k * (g (Polynomial.C z) - (Polynomial.C z - k) ^ finrank C V) = 0 := eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem Nat.cast_injective fun t : ℕ => by
    show eval _ _ = 0
    simp only [eval_mul, eval_sub, eval_pow, eval_C, ev, ek, eval_zero, eval_ofNat, mul_eq_zero, ← eigenvalue_iff_charpoly_eval_eq_zero, or_iff_not_imp_left]
    refine fun o => sub_eq_zero.2 (cp _ _ (fun y m => ?_) z)
    push Not at o
    rcases h t o.2 y m with rfl | a | rfl
    exacts [(o.1.1 m).elim, a, (o.1.2 m).elim])
  refine (mul_eq_zero.1 q).elim (fun o => ?_) fun o => ?_
  · have := congrArg (eval 0) o
    simp only [eval_mul, ev, ek, eval_zero, zero_smul, add_zero, zero_mul, cp N c h0, two_mul, eval_add, add_sub_cancel_right] at this
    simp [c0] at this
  · have := congrArg (eval 1) o
    simp only [eval_sub, eval_pow, eval_C, ev, ek, one_smul, one_mul, eigenvalue_iff_charpoly_eval_eq_zero.1 e, zero_sub, eval_zero, neg_eq_zero] at this
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero this)
theorem quotient_eigenvalue_iff_exists_not_mem {K : Submodule C V} {B : End C V} {N : End C (V ⧸ K)} (r : ∀ x, N (K.mkQ x) = K.mkQ (B x)) (β : C) : wcE N β ↔ ∃ x ∉ K, ∃ m : ℕ, ((B - β • 1) ^ m) x = 0 := by
  have pw : ∀ (m : ℕ) x, ((N - β • 1) ^ m) (K.mkQ x) = K.mkQ (((B - β • 1) ^ m) x) := fun m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m i => exact fun x => by rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ← i]; simp [r, -Submodule.mkQ_apply]
  have u : wcE N β ↔ ¬ IsUnit (N - β • 1) := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    simp [wcE, sub_eq_zero, and_comm]
  rw [u, not_iff_comm]
  refine ⟨fun h => ?_, fun h ⟨x, a, m, b⟩ => a ((Submodule.Quotient.mk_eq_zero K).1 (LinearMap.ker_eq_bot'.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1 (h.pow m)) _ (by rw [← K.mkQ_apply, pw, b, map_zero])))⟩
  obtain ⟨m, c, m0⟩ := ((LinearMap.eventually_codisjoint_ker_pow_range_pow (B - β • 1)).and (eventually_ne_atTop 0)).exists
  refine (isUnit_pow_iff m0).1 ((LinearMap.isUnit_iff_range_eq_top _).2 (eq_top_iff.2 fun y _ => ?_))
  obtain ⟨x, rfl⟩ := K.mkQ_surjective y
  obtain ⟨a, _, k, ⟨w, rfl⟩, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 c x
  exact ⟨K.mkQ w, by rw [pw, map_add, show K.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero K).2 (by_contra fun o => h ⟨a, o, m, k⟩), zero_add]⟩
end
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y}
theorem hm_of_h2_commonKernel {e} (h : Z.H2 e) : HasMultiplier₂ (Z.κ e) (ch e) := ⟨(k_con Z).comp (.prodMk_right e), (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul ..).1 h⟩
theorem exists_log_character_eq_zero_iff_isOfFinOrder (h : ∀ e, Z.H2 e) {e} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) : ∃ c : ℚ_[p], laL p ((ch e : ℤ_[p]) : ℚ_[p]) c ∧ lm p (zC p (ch e)) = algebraMap _ _ c ∧ (c = 0 ↔ IsOfFinOrder (ch e)) := by
  obtain ⟨l, m, cl, cm, o⟩ := FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
  have t := fun (l : Y.Q →* Multiplicative ℤ_[p]) (c : Continuous l) y => ((continuous_toAdd.comp c).tendsto _).comp (tendsto_aut_pow_apply (fun N o _ => Y.pro ⟨N, o⟩) Y.sf s y)
  have t1 : Tendsto (fun k : ℕ => (ch e : ℤ_[p]) ^ p ^ k) atTop (𝓝 1) := o ▸ (tendsto_finsetSum _ fun i _ => ((t l cl _).mul (t m cm _)).sub ((t l cl _).mul (t m cm _))).congr fun k => by
    have := (hm_of_h2_commonKernel (h (e ^ p ^ k))).2 l m cl cm
    rw [o, mul_one, map_pow, ch, map_pow, map_pow] at this
    exact this
  obtain ⟨c, a⟩ := exists_log_of_tendsto_pow_one (p := p) (u := ((ch e : ℤ_[p]) : ℚ_[p])) (((continuous_subtype_val.tendsto _).comp t1).congr fun k => PadicInt.coe_pow ..)
  refine ⟨c, a, Tendsto.limUnder_eq ((((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto _).comp a).congr fun k => by simp; exact .inl rfl), fun z => ?_, fun f => ?_⟩
  · obtain ⟨k, sk⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pow_prime_pow_one_of_isLog a)).eventually (ge_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2))).exists
    have := sub_one_mem_of_log_mem ⊥ sk (isLog_pow a _) (by simp [z])
    rw [NonUnitalAlgebra.mem_bot, sub_eq_zero] at this
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos (Fact.out : p.Prime).pos k, Units.ext (Subtype.ext (by simpa using this))⟩
  · obtain ⟨k, k0, u⟩ := isOfFinOrder_iff_pow_eq_one.1 f
    have := isLog_pow a k
    rw [← PadicInt.coe_pow, ← Units.val_pow_eq_pow_val, u] at this
    simpa [k0.ne'] using tendsto_nhds_unique this log_one_eq_zero
variable (Z) in
theorem exists_closed_subgroup_small_elements : ∃ P : Subgroup Z.E, IsClosed (P : Set Z.E) ∧ ∀ e, e ∈ P ↔ HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := by
  have c : ∀ e, Continuous (Z.κ e) := fun e => (k_con Z).comp (.prodMk_right e)
  have ad : ∀ {l}, PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → ∀ a b : Y.Q, l (a * b) = l a + l b := fun z a b => by simpa using (z.2.2.2 a trivial b trivial).2
  have on : ∀ {l}, PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → l (1 : Y.Q) = 0 := fun z => by simpa using ad z 1 1
  refine ⟨⟨⟨⟨{e | ∀ u, ∃ v, ∀ l, PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → l (Z.κ e u) = l u + p * l v}, fun {a b} x y u => ?_⟩, fun u => ⟨1, fun l z => by simp [on z]⟩⟩, fun {a} x u => ?_⟩, ?_, fun e => by simp [HyperbolicCurves.ActsTriviallyOnFrattiniQuotient, c]⟩
  · obtain ⟨v, i⟩ := x (Z.κ b u)
    obtain ⟨w, j⟩ := y u
    exact ⟨w * v, fun l z => by rw [map_mul, MulAut.mul_apply, i l z, j l z, ad z]; ring⟩
  · obtain ⟨v, i⟩ := x (Z.κ a⁻¹ u)
    refine ⟨v⁻¹, fun l z => ?_⟩
    have h1 := i l z
    have h2 := ad z v v⁻¹
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at h1
    rw [mul_inv_cancel, on z] at h2
    linear_combination -h1 + p * h2
  · show IsClosed {e | ∀ u, _}
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun u => ?_
    convert isClosedMap_fst_of_compactSpace (⋂ l, ⋂ _ : PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l, {z : Z.E × Y.Q | l (Z.κ z.1 u) = l u + p * l z.2}) (isClosed_iInter fun l => isClosed_iInter fun z => ?_) using 1
    · ext e; simp
    have cl : Continuous l := continuousOn_univ.1 z.2.1
    exact isClosed_eq (cl.comp ((k_con Z).comp (continuous_fst.prodMk continuous_const))) (by fun_prop)
theorem mem_map_action_of_isClosed_of_approx {P : Subgroup Z.E} (c : IsClosed (P : Set Z.E)) {k : MulAut Y.Q} (h : ∀ N : OpenSubgroup Y.Q, ∃ k' ∈ P.map Z.κ, ∀ y, (k y)⁻¹ * k' y ∈ N) : k ∈ P.map Z.κ := by
  let C (N : OpenSubgroup Y.Q) : Set Z.E := P ∩ ⋂ y, (fun e => (k y)⁻¹ * Z.κ e y) ⁻¹' N
  have cC : ∀ N, IsClosed (C N) := fun N => c.inter (isClosed_iInter fun y => N.isClosed.preimage (continuous_const.mul ((k_con Z).comp (.prodMk_left y))))
  obtain ⟨e, m⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C (directed_of_isDirected_ge fun a b l => Set.inter_subset_inter_right _ (Set.iInter_mono fun y => Set.preimage_mono l))
    (fun N => let ⟨_, ⟨e, a, rfl⟩, b⟩ := h N; ⟨e, a, Set.mem_iInter.2 b⟩) (fun N => (cC N).isCompact) cC
  rw [Set.mem_iInter] at m
  refine ⟨e, (m ⊤).1, MulEquiv.ext fun y => (inv_mul_eq_one.1 (by_contra fun o => ?_)).symm⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := (k y)⁻¹ * Z.κ e y)) (Ne.symm o)
  exact hN (Set.mem_iInter.1 (m N.toOpenSubgroup).2 y) rfl
end ProPGrothendieck.SO.F
