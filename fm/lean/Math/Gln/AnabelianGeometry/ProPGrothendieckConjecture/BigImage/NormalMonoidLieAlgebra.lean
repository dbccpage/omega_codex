import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.KroneckerSquareConjugation

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix ProPGrothendieck.MonodromyTensorLemmas.K
attribute [local instance 100] LieRing.ofAssociativeRing
theorem isConjugationStable_of_maps_to {K m : Type} [Field K] [Fintype m] [DecidableEq m] {G} {S T : Set (Matrix m m K)} (s : IsConjugationStable₂ G S) (h : ∀ g, (∀ a ∈ S, cj g a ∈ S) → ∀ a ∈ T, cj g a ∈ T) : IsConjugationStable₂ G T := fun g n a => ⟨fun o => by
  have e : ∀ a, cj (g.1.symm, Units.map g.1.symm.mapMatrix.toMonoidHom g.2⁻¹) (cj g a) = a := fun a => show g.1.symm.mapMatrix g.2⁻¹.1 * g.1.symm.mapMatrix (cj g a) * g.1.symm.mapMatrix g.2.1 = a by
    rw [← map_mul, ← map_mul, semilinearConj_apply]; exact (congrArg _ (by simp [mul_assoc])).trans (g.1.mapMatrix.symm_apply_apply a)
  exact e a ▸ h _ ((cj g).surjective.forall.2 fun b i => (e b).symm ▸ (s g n b).1 i) _ o, h g (fun b => (s g n b).2) a⟩
theorem normalMonoidLieAlgebraTrichotomy_of_stableSubspaceTrichotomy (pj : StableSubspaceTrichotomy) : NormalMonoidLieAlgebraTrichotomy := by
  intro K m _ _ _ _ r3 G N rd ir nm
  have : Nontrivial m := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have st : IsConjugationStable₂ G (conjugationLieAlgebra (N : Set (Matrix m m K))) := isConjugationStable_of_maps_to (S := (N : Set (Matrix m m K))) nm fun g h a i => (mem_conjugationLieAlgebra_iff_adjoint_mem ..).2 (kroneckerSquareConj_adjointKroneckerMatrix g a ▸ Submodule.span_induction (p := fun x _ => kroneckerSquareConj g x ∈ conjugationSpan (N : Set (Matrix m m K)))
    (by rintro _ ⟨b, j, rfl⟩; exact kroneckerSquareConj_kronecker_adjugate g b ▸ Submodule.subset_span ⟨_, h b j, rfl⟩) (by rw [kroneckerSquareConj_zero]; exact zero_mem _) (fun x y _ _ u v => kroneckerSquareConj_add g x y ▸ add_mem u v) (fun c x _ u => kroneckerSquareConj_smul g c x ▸ Submodule.smul_mem _ _ u) ((mem_conjugationLieAlgebra_iff_adjoint_mem ..).1 i))
  have li := @conjugationLieAlgebra_lie_mem _ _ _ _ _ N
  have o1 := one_mem_conjugationLieAlgebra (N : Set (Matrix m m K))
  generalize conjugationLieAlgebra (N : Set (Matrix m m K)) = L at *
  obtain ⟨R, hR⟩ : ∃ R : Submodule K (Matrix m m K), ∀ a, a ∈ R ↔ a ∈ L ∧ ∀ b ∈ L, (a * b).trace = 0 := ⟨⟨⟨⟨{a | a ∈ L ∧ ∀ b ∈ L, (a * b).trace = 0}, fun u v => ⟨add_mem u.1 v.1, fun b i => by simp [add_mul, u.2 b i, v.2 b i]⟩⟩, by simp⟩,
    fun c _ u => ⟨L.smul_mem c u.1, fun b i => by simp [u.2 b i]⟩⟩, fun _ => .rfl⟩
  have sr : IsConjugationStable₂ G R := fun g n a => (hR _).trans ((isConjugationStable_trace_radical G _ st g n a).trans (hR a).symm)
  obtain ⟨v, v0, hv⟩ := exists_vector_killed_by_commutators_of_trace_form_zero ⟨R.map toLinAlgEquiv'.toLinearMap, by
    rintro _ _ ⟨a, i, rfl⟩ ⟨b, j, rfl⟩
    exact ⟨_, (hR _).2 ⟨li ((hR a).1 i).1 ((hR b).1 j).1, fun c k => by
      rw [← ((hR a).1 i).2 _ (li ((hR b).1 j).1 k), sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc b, trace_mul_comm b, mul_assoc]⟩, by simp [LieRing.of_associative_ring_bracket]⟩⟩ (by
    rintro _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩
    exact (congrArg _ (map_mul toLinAlgEquiv' a b).symm).trans ((trace_toLin'_eq _).trans (((hR a).1 i).2 b ((hR b).1 j).1)))
  have cm := eq_zero_of_irreducible_of_stable_of_kills_vector G ir {c | ∃ a ∈ R, ∃ b ∈ R, a * b - b * a = c} (isConjugationStable_of_maps_to sr (by rintro g h _ ⟨a, i, b, j, rfl⟩; exact ⟨_, h a i, _, h b j, by simp⟩)) v v0 (by
    rintro _ ⟨a, i, b, j, rfl⟩
    simpa [sub_mulVec] using hv _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩)
  have sa : IsConjugationStable₂ G (Algebra.adjoin K (R : Set (Matrix m m K))) := isConjugationStable_of_maps_to sr fun g h a i => Algebra.adjoin_induction (p := fun x _ => cj g x ∈ Algebra.adjoin K (R : Set (Matrix m m K))) (fun b j => Algebra.subset_adjoin (h b j))
    (fun c => semilinear_conj_algebraMap g c ▸ algebraMap_mem _ _) (fun x y _ _ u w => map_add (cj g) x y ▸ add_mem u w) (fun x y _ _ u w => map_mul (cj g) x y ▸ mul_mem u w) i
  have c2 : ∀ a ∈ Algebra.adjoin K (R : Set (Matrix m m K)), ∀ b ∈ Algebra.adjoin K (R : Set (Matrix m m K)), Commute a b := fun a i b j =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute j fun b j => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute i fun a i => sub_eq_zero.1 (cm _ ⟨b, j, a, i, rfl⟩)).symm
  have le := Algebra.subset_adjoin (R := K) (s := (R : Set (Matrix m m K)))
  generalize Algebra.adjoin K (R : Set (Matrix m m K)) = A at *
  have := (isSemisimpleRing_and_eq_top_of_finrank ir sa).1
  obtain o | o | o := pj K m r3 G A.toSubmodule rd A.one_mem sa fun a i z => by
    obtain ⟨e, p, q⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {(⟨a, i⟩ : A)})
    obtain ⟨c, w⟩ := Ideal.mem_span_singleton'.1 (q.ge (Ideal.mem_span_singleton_self e))
    obtain rfl : e = 0 := Subtype.ext (toLinAlgEquiv'.map_eq_zero_iff.1 (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero ((p.map A.val).map toLinAlgEquiv') ((trace_toLin'_eq _).trans (w ▸ (trace_mul_comm ..).trans (z _ c.2)))))
    exact congrArg Subtype.val (Ideal.span_singleton_eq_bot.1 (q.trans Ideal.span_singleton_zero))
  · refine pj K m r3 G L rd o1 st fun a i z => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (o.le (le ((hR a).2 ⟨i, z⟩)))
    simpa using z 1 o1
  · obtain ⟨i, j, n⟩ := exists_pair_ne m
    simpa [n, n.symm] using congrFun (congrFun (c2 (single i j 1) (o.ge trivial) (single j i 1) (o.ge trivial)).eq i) i
  exact .inr (.inr o)
end ProPGrothendieck.BigImage₂
