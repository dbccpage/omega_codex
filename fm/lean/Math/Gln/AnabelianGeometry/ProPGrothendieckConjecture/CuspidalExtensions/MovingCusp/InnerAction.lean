import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Combined
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.MarkedLineExtension

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open IntermediateField ProPGrothendieck.MarkedLine
variable {p : ℕ} [Fact p.Prime] {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {M : IntermediateField k Ω} [Algebra.IsAlgebraic M Ω] {ζ : ℕ → Ω}
theorem exists_generator_In_Pz_ck (inf : ∃ s : Ω ≃ₐ[M] Ω, ¬ IsOfFinOrder (ck p s)) (ep : IsCompatiblePrimitiveRootSystem₄ p ζ) {w : M} (w1 : k⟮w.1⟯ = M) (w2 : Transcendental k w) {c : Ω} (al : IsAlgebraic k c) {U : ValuationSubring Ω} (u1 : IsPlaceTrivialOnConstants k U)
    (u2 : U.valuation (w - c) < 1) : ∃ (s u : Ge M) (t : Ω ≃ₐ[M] Ω), FinitelyGeneratedFields.In U s.1 ∧ MovesRootsByKummerValue p ζ 1 s.1 (w - c) ∧ (∀ y, t y ∈ U ↔ y ∈ U) ∧ ¬ IsOfFinOrder (ck p t) ∧ u.1 = t * s.1 * t⁻¹ ∧
      MarkedLine.ForallProPGroups p fun Q _ _ _ => ∀ g : Ge M →* Q, Continuous g → IsPadicPower₅ p (g s) (ck p t) (g u) ∧ (g s = 1 → ∀ s' : Ge M, FinitelyGeneratedFields.In U s'.1 → g s' = 1) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := hs_gal M
  obtain ⟨r1, r2, -, -, r5⟩ := (rootsOfUnity_holds p _).2 ζ ep
  obtain ⟨t1, t2, t3⟩ := ti_holds₂ p k Ω M w _ w1 w2 ep
  replace t3 := (t3 c al).2
  obtain ⟨s, s1, s2⟩ := (t3 U u1 u2).2.1 1
  obtain ⟨t, tc, ti⟩ : ∃ t : Ω ≃ₐ[M] Ω, t c = c ∧ ¬ IsOfFinOrder (ck p t) := by
    obtain ⟨t, h⟩ := inf
    have := Subgroup.quotient_finite_of_isOpen (MulAction.stabilizer (Ω ≃ₐ[M] Ω) c) (isOpen_stabilizer_algEquiv M c)
    obtain ⟨m, m0, -, e⟩ := (MulAction.stabilizer (Ω ≃ₐ[M] Ω) c).exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite t
    refine ⟨_, e, fun o => h ?_⟩
    rw [show ck p (t ^ m) = ck p t ^ m from (congrArg Units.val (map_pow (MeasureValuedCocycles.cy p M Ω) t m)).trans (Units.val_pow_eq_pow_val ..)] at o
    exact (isOfFinOrder_pow.1 o).resolve_right m0.ne'
  have tw : t (w - c) = w - c := by rw [map_sub, tc]; exact congrArg (· - _) (t.commutes w)
  obtain ⟨o, o1⟩ := (t3 U u1 u2).1 _ (pl_comap_algEquiv _ u1 t) (by rwa [valuation_comap_algEquiv_lt_one_iff, tw])
  have fw : ∀ o : Ge M, o.1 (w - c) = w - c := fun o => by rw [map_sub, (hs_mem _).1 o.2 c al]; exact congrArg (· - _) (o.1.commutes w)
  obtain ⟨t, h1, h2, h3⟩ : ∃ t : Ω ≃ₐ[M] Ω, (∀ y, t y ∈ U ↔ y ∈ U) ∧ t (w - c) = w - c ∧ ¬ IsOfFinOrder (ck p t) := ⟨t * o.1, o1, by rw [AlgEquiv.mul_apply, fw, tw], by
    rwa [show ck p (t * o.1) = ck p t * ck p o.1 from congrArg Units.val (map_mul (MeasureValuedCocycles.cy p M Ω) t o.1), cyclotomic_eq_one_of_mem_geometricGalois p o.2, mul_one]⟩
  obtain ⟨u, i⟩ : ∃ u : Ge M, u.1 = t * s.1 * t⁻¹ := ⟨⟨_, (Ge_normal₃ M).1 _ s.2 t⟩, rfl⟩
  have i' : ∀ y, u.1 (t y) = t (s.1 y) := fun y => by rw [i]; exact congrArg (fun y => t (s.1 y)) (t.symm_apply_apply y)
  refine ⟨s, u, t, s1, s2, h1, h3, i, fun Q _ _ _ _ _ _ hP g g1 => ?_⟩
  have pz := (t3 U u1 u2).2.2 Q hP g g1 s
  obtain ⟨l, -, l1, -⟩ := t1 _ (fun e => w2 (isAlgebraic_iff.2 (by rwa [sub_eq_zero.1 e]))) fw
  exact ⟨pz u (ck p t) s1 (((t2 U u1).2 u).1 (t.surjective.forall.2 fun y => by rw [i', h1, h1]; exact ((t2 U u1).2 s).2 s1 y)) s2 fun m => t.surjective.forall.2 fun y j => by
    rw [i', s2 m y (t.injective (by rw [map_pow, j, h2])), map_mul, r1, r5], fun h s' i => eq_one_of_padicPow_one (p := p) (u := (l s').toAdd) (by rw [← h]; exact pz s' _ s1 i s2 ((l1 s' _).2 rfl))⟩
theorem exists_generator_valuation_sub_algebraic_lt_one (ep : IsCompatiblePrimitiveRootSystem₄ p ζ) {z : M} (z1 : k⟮z.1⟯ = M) (z2 : Transcendental k z) {U : ValuationSubring Ω} (u1 : IsPlaceTrivialOnConstants k U) :
    ∃ w : M, k⟮w.1⟯ = M ∧ Transcendental k w ∧ ∃ c, IsAlgebraic k c ∧ U.valuation (w - c) < 1 := by
  by_cases o : z.1 ∈ U
  · exact ⟨_, z1, z2, ((ti_holds₂ p k Ω M z _ z1 z2 ep).2.1 U u1).1 _ o⟩
  exact ⟨z⁻¹, le_antisymm (adjoin_simple_le_iff.2 z⁻¹.2) (z1.ge.trans (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k z.1⁻¹)))),
    mt IsAlgebraic.inv_iff.1 z2, 0, isAlgebraic_zero, (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (by simpa))⟩
omit [CharZero k] [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω] in
theorem Nu_le_ker {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (hP : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e)
    {C : Set (ValuationSubring M)} {g : Ge M →* Q} (g1 : Continuous g) (h : ∀ U, IsPlaceTrivialOnConstants k U → U.comap (algebraMap M Ω) ∉ C → ∀ s : Ge M, FinitelyGeneratedFields.In U s.1 → g s = 1) : MaxProPUnramifiedKernel M C p ≤ g.ker :=
  fun s m => by_contra fun ne => by
    obtain ⟨N, i⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := g s)) (Ne.symm ne)
    obtain ⟨e, he⟩ := hP N.toOpenSubgroup
    exact i (Subgroup.mem_sInf.1 m (N.toSubgroup.comap g) ⟨inferInstance, N.isOpen.preimage g1, exists_eq_pow_of_dvd_prime_pow (e := e) Fact.out (by
      rw [Subgroup.index_comap, ← he]; exact Subgroup.relIndex_dvd_index_of_normal _ _), fun U u1 u2 t t1 => Subgroup.ker_le_comap g _ (h U u1 u2 t t1)⟩) rfl
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {n : ℕ} {x : Fin n → Q}
  (mk : ProPGrothendieck.IsProPPuncturedSphereGroup p x) (hP : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) {κ : Type} [Field κ] [Algebra k κ] {ξ : ℕ → κ} {b : Fin n → k} (S : MarkedPuncturedLine p x ξ b)
  (inf : ∃ s : S.Ω ≃ₐ[S.M] S.Ω, ¬ IsOfFinOrder (ck p s))
include mk hP inf
theorem character_eq_one_of_conj_weight (j : ℕ) (l : Ge S.M →* Multiplicative ℤ_[p]) (l1 : Continuous l)
    (h : ∀ (s : S.Ω ≃ₐ[S.M] S.Ω) (u v : Ge S.M), v.1 = s * u.1 * s⁻¹ → (l v).toAdd = ck p s ^ (j + 2) * (l u).toAdd) : l = 1 := by
  have ep := S.ep.map S.θ.toRingHom
  have a : ∀ U, IsPlaceTrivialOnConstants k U → ∀ s : Ge S.M, FinitelyGeneratedFields.In U s.1 → l s = 1 := fun U u1 => by
    obtain ⟨w, w1, w2, c, c1, c2⟩ := exists_generator_valuation_sub_algebraic_lt_one ep S.gen S.tr u1
    obtain ⟨s, u, t, -, -, -, t1, t2, t3⟩ := exists_generator_In_Pz_ck inf ep w1 w2 c1 u1 c2
    obtain ⟨a, b⟩ := t3 _ g1_pro l l1
    refine b (by_contra fun n0 => t1 (isOfFinOrder_iff_pow_eq_one.2 ⟨j + 1, j.succ_pos, ?_⟩))
    have := mul_right_cancel₀ (b := (l s).toAdd) n0 ((h t s u t2).symm.trans (toAdd_eq_mul_of_padicPow a (l := .id _) continuous_id))
    exact mul_right_cancel₀ (Units.ne_zero (MeasureValuedCocycles.cy p _ _ t)) ((pow_succ _ _).symm.trans (this.trans (one_mul _).symm))
  have := compactSpace_Ge S.M
  obtain ⟨β, β1, β2⟩ := hs_via (.id Q) S.h l continuous_id S.hc l1 S.hs (S.hk.le.trans (Nu_le_ker g1_pro l1 fun U u _ => a U u))
  have : β = 1 := ((MarkedLine.marksGenerate_holds p Q n x mk hP).2 _ g1_pro 1 (by simp [List.prod_eq_one])).unique ⟨β1, funext fun i => by
    obtain ⟨V, s, v, -, i1, i2, -⟩ := S.can i
    exact (β2 _ s i2.symm).trans (a V v s i1)⟩ ⟨continuous_const, rfl⟩
  exact MonoidHom.ext fun u => (β2 _ u rfl).symm.trans (DFunLike.congr_fun this _)
theorem Io_id_of_ka_eq_zero (D : (S.Ω ≃ₐ[S.M] S.Ω) →* MulAut Q) (dc : ∀ q, Continuous fun s => D s q) (st : ∀ s, PreservesMarks p x (D s) (ck p s))
    (h : ∀ s ∈ Ge S.M, ∀ i i' j k, MarkIndicesDistinct i i' j k → ka p x i i' j k (D s) = 0) : ∀ s ∈ Ge S.M, DifferByInner id (D s) := by
  obtain ⟨L, I, φ, h0, hi, hj⟩ := mg_holds p Q n x mk hP
  refine fun s m => (hi _).1 fun j => ?_
  induction j generalizing s with
  | zero => exact (h0 _).2 ⟨cyclotomic_eq_one_of_mem_geometricGalois p m ▸ st s, h s m⟩
  | succ j ih =>
    obtain ⟨a1, a2, a3⟩ := hj j
    refine (a1 _).2 ⟨ih s m, fun w => ?_⟩
    obtain ⟨a3, a4⟩ := a3 w
    let l : Ge S.M →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun u => .ofAdd (φ j w (D u))) fun a b => by
      rw [← ofAdd_add, ← a3 _ (ih _ a.2) _ (ih _ b.2), ← map_mul]; rfl
    have := character_eq_one_of_conj_weight mk hP S inf j l (continuous_ofAdd.comp (a4 _ (fun u : Ge S.M => D u) (fun u => ih _ u.2) fun q => (dc q).comp continuous_subtype_val)) fun s u v e => by
      change φ j w (D v) = _ * φ j w (D u)
      rw [e, map_mul, map_mul, map_inv, (a2 _ (ih _ u.2) _ _ (st s)).2]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun this ⟨s, m⟩)
end ProPGrothendieck.CuspidalExtension
