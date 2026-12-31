import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module Submodule
section
variable {C F : Type} [Field C] [AddCommGroup F] [Module C F] (R : Subalgebra C (End C F))
def isStableSubmodule (S : Submodule C F) : Prop := ∀ a ∈ R, ∀ c ∈ S, a c ∈ S
def isTwoSidedIdealIn (J : Submodule C (End C F)) : Prop := (∀ j ∈ J, j ∈ R) ∧ ∀ a ∈ R, ∀ j ∈ J, a * j ∈ J ∧ j * a ∈ J
def stepAnnihilator (S' S : Submodule C F) : Submodule C (End C F) := R.toSubmodule ⊓ ⨅ c ∈ S, S'.comap (LinearMap.applyₗ c)
def isSimpleStep (B Z S' S : Submodule C F) : Prop := B ≤ S' ∧ S ≤ Z ∧ isStableSubmodule R S' ∧ isStableSubmodule R S ∧ S' < S ∧ ∀ T, isStableSubmodule R T → S' < T → T ≤ S → T = S
variable {R} {B Z S' S T' T : Submodule C F} {J : Submodule C (End C F)}
theorem mem_stepAnnihilator {a} : a ∈ stepAnnihilator R S' S ↔ a ∈ R ∧ ∀ c ∈ S, a c ∈ S' := by simp [stepAnnihilator]
theorem stepAnnihilator_isTwoSidedIdeal (h : isSimpleStep R B Z S' S) : isTwoSidedIdealIn R (stepAnnihilator R S' S) := ⟨fun _ m => (mem_stepAnnihilator.1 m).1, fun a m _ n => ⟨mem_stepAnnihilator.2 ⟨mul_mem m (mem_stepAnnihilator.1 n).1, fun c o => h.2.2.1 a m _ ((mem_stepAnnihilator.1 n).2 c o)⟩,
  mem_stepAnnihilator.2 ⟨mul_mem (mem_stepAnnihilator.1 n).1 m, fun c o => (mem_stepAnnihilator.1 n).2 _ (h.2.2.2.1 a m c o)⟩⟩⟩
theorem one_notMem_stepAnnihilator (h : isSimpleStep R B Z S' S) : 1 ∉ stepAnnihilator R S' S := fun m => h.2.2.2.2.1.not_ge (mem_stepAnnihilator.1 m).2
variable [FiniteDimensional C Z]
theorem exists_one_sub_mem_stepAnnihilator (h : isSimpleStep R B Z S' S) (i : isTwoSidedIdealIn R J) (n : ¬ J ≤ stepAnnihilator R S' S) : ∃ j ∈ J, 1 - j ∈ stepAnnihilator R S' S := by
  obtain ⟨-, z, s', s, l, m⟩ := h
  have m : ∀ T, isStableSubmodule R T → S' ≤ T → T ≤ S → T = S' ∨ T = S := fun T a b c => b.eq_or_lt.imp Eq.symm (m T a · c)
  have t2 := (m (S ⊓ ⨅ j ∈ J, S'.comap j) (fun a u c o => by
    simp only [mem_inf, mem_iInf, mem_comap] at o ⊢
    exact ⟨s a u c o.1, fun j v => o.2 _ (i.2 a u j v).2⟩) (le_inf l.le (le_iInf₂ fun j v => s' j (i.1 j v))) inf_le_left).resolve_right fun e =>
      n fun j v => mem_stepAnnihilator.2 ⟨i.1 j v, fun c o => (iInf₂_le j v : _ ≤ S'.comap j) (e.ge o).2⟩
  have k : ∀ L : List F, (∀ v ∈ L, v ∈ S) → ∃ j ∈ J, ∀ v ∈ L, v - j v ∈ S' := fun L => by
    induction L with
    | nil => exact fun _ => ⟨0, zero_mem _, by simp⟩
    | cons v L ih =>
      intro o
      rw [List.forall_mem_cons] at o
      obtain ⟨j, u, e⟩ := ih o.2
      have w := sub_mem o.1 (s j (i.1 j u) v o.1)
      have q : ∀ r, r ∈ J ⊓ ⨅ x ∈ L, S'.comap (LinearMap.applyₗ x) ↔ r ∈ J ∧ ∀ x ∈ L, r x ∈ S' := by simp
      obtain t | t := m (S' ⊔ (J ⊓ ⨅ x ∈ L, S'.comap (LinearMap.applyₗ x)).map (LinearMap.applyₗ v)) (fun a b c o => by
        obtain ⟨x, y, _, ⟨r, d, rfl⟩, rfl⟩ := mem_sup.1 o
        rw [map_add]
        exact add_mem_sup (s' a b x y) ⟨a * r, (q _).2 ⟨(i.2 a b r d.1).1, fun x y => s' a b _ (((q _).1 d).2 x y)⟩, rfl⟩) le_sup_left (sup_le l.le (by rintro _ ⟨r, d, rfl⟩; exact s r (i.1 r d.1) v o.1))
      · refine ⟨j, u, List.forall_mem_cons.2 ⟨t2.le ⟨w, ?_⟩, e⟩⟩
        simp only [SetLike.mem_coe, mem_iInf, mem_comap]
        exact fun r d => t.le (mem_sup_right ⟨r * (1 - j), (q _).2 ⟨(i.2 _ (sub_mem (one_mem _) (i.1 j u)) r d).2, fun x y => s' r (i.1 r d) _ (e x y)⟩, rfl⟩)
      obtain ⟨x, y, _, ⟨r, d, rfl⟩, f⟩ := mem_sup.1 (t.ge w)
      refine ⟨j + r, add_mem u d.1, List.forall_mem_cons.2 ⟨?_, fun x y => ?_⟩⟩
      · rwa [LinearMap.add_apply, ← sub_sub, ← f, LinearMap.applyₗ_apply_apply, add_sub_cancel_right]
      · rw [LinearMap.add_apply, ← sub_sub]; exact sub_mem (e x y) (((q _).1 d).2 x y)
  have := finiteDimensional_of_le z
  obtain ⟨E, rfl⟩ := Module.Finite.iff_fg.1 this
  obtain ⟨j, u, e⟩ := k E.toList fun v o => subset_span (Finset.mem_toList.1 o)
  exact ⟨j, u, mem_stepAnnihilator.2 ⟨sub_mem (one_mem _) (i.1 j u), (span_le.2 fun v o => e v (Finset.mem_toList.2 o) : _ ≤ comap (1 - j) S')⟩⟩
theorem stepAnnihilator_comaximal_of_ne (h : isSimpleStep R B Z S' S) (k : isSimpleStep R B Z T' T) (n : stepAnnihilator R T' T ≠ stepAnnihilator R S' S) : ∃ j ∈ stepAnnihilator R T' T, 1 - j ∈ stepAnnihilator R S' S := exists_one_sub_mem_stepAnnihilator h (stepAnnihilator_isTwoSidedIdeal k) fun o => by
  obtain ⟨j, a, b⟩ := exists_one_sub_mem_stepAnnihilator k (stepAnnihilator_isTwoSidedIdeal h) fun u => n (o.antisymm u)
  exact one_notMem_stepAnnihilator h (by simpa using add_mem a (o b))
theorem exists_stepAnnihilators_comaximal_series (b : isStableSubmodule R B) (S : Submodule C F) (s : isStableSubmodule R S) (l : B ≤ S) (z : S ≤ Z) : ∃ E : Set (Submodule C (End C F)), E.Finite ∧ (∀ m ∈ E, ∃ T' T, isSimpleStep R B Z T' T ∧ m = stepAnnihilator R T' T) ∧
    ∀ J, isTwoSidedIdealIn R J → (∀ m ∈ E, ∃ j ∈ J, 1 - j ∈ m) → ∃ j ∈ J, 1 - j ∈ stepAnnihilator R B S := by
  induction r : finrank C S using Nat.strong_induction_on generalizing S with | _ r ih
  subst r
  obtain rfl | l := l.eq_or_lt
  · exact ⟨∅, by simp, by simp, fun J _ _ => ⟨0, zero_mem _, mem_stepAnnihilator.2 (by simp)⟩⟩
  have := finiteDimensional_of_le z
  obtain ⟨T, ⟨t1, t2, t3⟩, m⟩ := (measure fun T : Submodule C F => finrank C S - finrank C T).wf.has_min {T | isStableSubmodule R T ∧ B ≤ T ∧ T < S} ⟨B, b, le_rfl, l⟩
  obtain ⟨E, e1, e2, e3⟩ := ih _ (finrank_lt_finrank_of_lt t3) T t1 t2 (t3.le.trans z) rfl
  refine ⟨insert (stepAnnihilator R T S) E, e1.insert _, Set.forall_mem_insert.2 ⟨⟨T, S, ⟨t2, z, t1, s, t3, fun U u1 u2 u3 => u3.eq_or_lt.resolve_right fun o => m U ⟨u1, t2.trans u2.le, o⟩ ?_⟩, rfl⟩, e2⟩, fun J i h => ?_⟩
  · have := finiteDimensional_of_le u3
    exact Nat.sub_lt_sub_left (finrank_lt_finrank_of_lt t3) (finrank_lt_finrank_of_lt u2)
  obtain ⟨j, j1, j2⟩ := h _ (.inl rfl)
  obtain ⟨k, k1, k2⟩ := e3 J i fun m o => h m (.inr o)
  refine ⟨j + k * (1 - j), add_mem j1 (i.2 _ (mem_stepAnnihilator.1 j2).1 k k1).2, ?_⟩
  rw [← sub_sub, ← one_sub_mul]
  exact mem_stepAnnihilator.2 ⟨mul_mem (mem_stepAnnihilator.1 k2).1 (mem_stepAnnihilator.1 j2).1, fun c o => (mem_stepAnnihilator.1 k2).2 _ ((mem_stepAnnihilator.1 j2).2 c o)⟩
theorem finite_stepAnnihilators (b : isStableSubmodule R B) (z : isStableSubmodule R Z) (l : B ≤ Z) : {m | ∃ T' T, isSimpleStep R B Z T' T ∧ m = stepAnnihilator R T' T}.Finite := by
  obtain ⟨E, e1, e2, e3⟩ := exists_stepAnnihilators_comaximal_series (Z := Z) b Z z l le_rfl
  refine e1.subset ?_
  rintro _ ⟨S', S, h, rfl⟩
  by_contra n
  obtain ⟨j, j1, j2⟩ := e3 _ (stepAnnihilator_isTwoSidedIdeal h) fun m o => by
    obtain ⟨T', T, k, rfl⟩ := e2 m o
    exact stepAnnihilator_comaximal_of_ne k h fun u => n (u ▸ o)
  exact one_notMem_stepAnnihilator h (by simpa using add_mem j1 (mem_stepAnnihilator.2 ⟨(mem_stepAnnihilator.1 j2).1, fun c o => h.1 ((mem_stepAnnihilator.1 j2).2 c (h.2.1 o))⟩))
theorem form_eq_zero_of_vanishes_on_blocks {M : Submodule C F} (b : isStableSubmodule R B) (s : isStableSubmodule R M) (z : isStableSubmodule R Z) (l : B ≤ M) (l' : M ≤ Z) (τ : End C F →ₗ[C] C) (h1 : ∀ u ∈ stepAnnihilator R M Z, ∀ v ∈ stepAnnihilator R M Z, τ (u * v) = 0)
    (h2 : ∀ S' S, isSimpleStep R M Z S' S → ∀ a ∈ R, ∀ a' ∈ R, (∀ T' T, isSimpleStep R B Z T' T → stepAnnihilator R T' T ≠ stepAnnihilator R S' S → a ∈ stepAnnihilator R T' T ∧ a' ∈ stepAnnihilator R T' T) → τ (a * a') = 0) {x} (m : x ∈ R) : τ x = 0 := by
  obtain ⟨E, -, e2, e3⟩ := exists_stepAnnihilators_comaximal_series (Z := Z) s Z z l' le_rfl
  let J := R.toSubmodule ⊓ ⨅ x ∈ R, ⨅ y ∈ R, LinearMap.ker (τ ∘ₗ LinearMap.mulLeftRight C (x, y))
  have q : ∀ j, j ∈ J ↔ j ∈ R ∧ ∀ x ∈ R, ∀ y ∈ R, τ (x * j * y) = 0 := by simp [J]
  obtain ⟨j, j1, j2⟩ := e3 J ⟨fun j o => o.1, fun a u j o => ⟨(q _).2 ⟨mul_mem u o.1, fun x v y w => mul_assoc x a j ▸ ((q _).1 o).2 _ (mul_mem v u) y w⟩,
      (q _).2 ⟨mul_mem o.1 u, fun x v y w => by simpa only [mul_assoc] using ((q _).1 o).2 x v _ (mul_mem u w)⟩⟩⟩ fun m o => by
    obtain ⟨S', S, h, rfl⟩ := e2 m o
    have h' : isSimpleStep R B Z S' S := ⟨l.trans h.1, h.2⟩
    have : ∀ G : Set (Submodule C (End C F)), G.Finite → (∀ m ∈ G, isTwoSidedIdealIn R m ∧ ∃ j ∈ m, 1 - j ∈ stepAnnihilator R S' S) → ∃ j ∈ R, (∀ m ∈ G, j ∈ m) ∧ 1 - j ∈ stepAnnihilator R S' S := fun G f => by
      induction G, f using Set.Finite.induction_on with
      | empty => exact fun _ => ⟨1, one_mem _, by simp⟩
      | insert _ _ i =>
        intro k
        obtain ⟨j, j1, j2, j3⟩ := i fun m o => k m (.inr o)
        obtain ⟨u, r, r1, r2⟩ := k _ (.inl rfl)
        refine ⟨j * r, mul_mem j1 (u.1 r r1), Set.forall_mem_insert.2 ⟨(u.2 j j1 r r1).1, fun m o => ((k m (.inr o)).1.2 r (u.1 r r1) j (j2 m o)).2⟩, ?_⟩
        simpa [mul_sub] using add_mem j3 ((stepAnnihilator_isTwoSidedIdeal h).2 j j1 _ r2).1
    obtain ⟨j, j1, j2, j3⟩ := this _ ((finite_stepAnnihilators b z (l.trans l')).sdiff (t := {stepAnnihilator R S' S})) (by
      rintro _ ⟨⟨T', T, k, rfl⟩, n⟩
      exact ⟨stepAnnihilator_isTwoSidedIdeal k, stepAnnihilator_comaximal_of_ne h' k n⟩)
    refine ⟨j * j, (q _).2 ⟨mul_mem j1 j1, fun x v y w => ?_⟩, by simpa [mul_sub] using add_mem j3 ((stepAnnihilator_isTwoSidedIdeal h).2 j j1 _ j3).1⟩
    rw [← mul_assoc, mul_assoc]
    exact h2 S' S h _ (mul_mem v j1) _ (mul_mem j1 w) fun T' T k n => ⟨((stepAnnihilator_isTwoSidedIdeal k).2 x v j (j2 _ ⟨⟨T', T, k, rfl⟩, n⟩)).1, ((stepAnnihilator_isTwoSidedIdeal k).2 y w j (j2 _ ⟨⟨T', T, k, rfl⟩, n⟩)).2⟩
  have r := (mem_stepAnnihilator.1 j2).1
  have e := h1 _ j2 ((1 - j) * x) (mem_stepAnnihilator.2 ⟨mul_mem r m, fun c o => (mem_stepAnnihilator.1 j2).2 _ (z x m c o)⟩)
  have e' := ((q j).1 j1).2 1 (one_mem _)
  simp only [one_mul] at e'
  rwa [sub_mul, one_mul, map_sub, e' _ (mul_mem r m), sub_mul, one_mul, map_sub, e' x m, sub_zero, sub_zero] at e
end
open DualNumber TrivSqZeroExt in
theorem snd_trace_dualNumber_eq_trace {C V M : Type} [Field C] [AddCommGroup V] [Module C V] [FiniteDimensional C V] [AddCommGroup M] [Module C M] [Module C[ε] M] [IsScalarTower C C[ε] M] (s : V →ₗ[C] M)
    (i : ∀ v w, s v + (ε : C[ε]) • s w = 0 → v = 0 ∧ w = 0) (o : ∀ m, ∃ v w, s v + (ε : C[ε]) • s w = m) (A : End C[ε] M) (a a' : End C V) (h : ∀ v, A (s v) = s (a v) + (ε : C[ε]) • s (a' v)) :
    (LinearMap.trace _ _ A).snd = LinearMap.trace _ _ a' := by
  classical
  let b := finBasis C V
  have e : ∀ d : _ → C[ε], Fintype.linearCombination C[ε] (s ∘ b) d = s (b.equivFun.symm (fst ∘ d)) + (ε : C[ε]) • s (b.equivFun.symm (snd ∘ d)) := fun d => by
    simp only [Fintype.linearCombination_apply, Basis.equivFun_symm_apply, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib, Function.comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← algebraMap_smul C[ε] (fst (d j)), ← algebraMap_smul C[ε] (snd (d j)), smul_smul, ← add_smul]
    congr 1
    ext <;> simp [algebraMap_eq_inl]
  have e' : ∀ v w, Fintype.linearCombination C[ε] (s ∘ b) (fun j => (b.repr v j, b.repr w j)) = s v + (ε : C[ε]) • s w := fun v w => by
    refine (e _).trans ?_; congr 3 <;> exact b.equivFun.symm_apply_apply _
  let E := LinearEquiv.ofBijective (Fintype.linearCombination C[ε] (s ∘ b)) ⟨(injective_iff_map_eq_zero _).2 fun d z => by
    have := i _ _ ((e d).symm.trans z)
    simp only [map_eq_zero_iff _ b.equivFun.symm.injective] at this
    exact funext fun j => TrivSqZeroExt.ext (congrFun this.1 j) (congrFun this.2 j), fun m => let ⟨v, w, q⟩ := o m; ⟨_, (e' v w).trans q⟩⟩
  rw [LinearMap.trace_eq_matrix_trace _ (Basis.ofEquivFun E.symm), LinearMap.trace_eq_matrix_trace _ b, Matrix.trace, Matrix.trace, snd_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : E (Pi.single j 1) = s (b j) := (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Basis.ofEquivFun_repr_apply, Basis.coe_ofEquivFun, LinearEquiv.symm_symm, this, h]
  exact congrArg (fun d => snd (d j)) (E.symm_apply_eq.2 (e' _ _).symm)
end ProPGrothendieck.VirtuallySolubleAction
