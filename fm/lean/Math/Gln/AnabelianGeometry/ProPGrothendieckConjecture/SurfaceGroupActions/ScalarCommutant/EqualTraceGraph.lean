import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FirstOrderBlockStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.Orthogonality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.GradedSubalgebras
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.SymmetricProduct

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

theorem snd_surjective_and_graph_of_trace_eq {K n : Type} [Field K] [Fintype n] [DecidableEq n] (B : Subalgebra K (Matrix n n K × Matrix n n K))
    (h : B.map (AlgHom.fst K _ _) = ⊤) (t : ∀ b ∈ B, b.1.trace = b.2.trace) :
    (∀ y, ∃ b ∈ B, b.2 = y) ∧ ∀ b ∈ B, b.1 = 0 → b.2 = 0 := by
  have s : ∀ x, ∃ b ∈ B, b.1 = x := fun x => (h ▸ Algebra.mem_top : x ∈ B.map (AlgHom.fst K _ _))
  let f : B →ₗ[K] Matrix n n K := LinearMap.fst K _ _ ∘ₗ B.val.toLinearMap
  let g : B →ₗ[K] Matrix n n K := LinearMap.snd K _ _ ∘ₗ B.val.toLinearMap
  have fs : Function.Surjective f := fun x => let ⟨b, m, e⟩ := s x; ⟨⟨b, m⟩, e⟩
  have gi : Function.Injective g := (injective_iff_map_eq_zero g).2 fun b e => by
    have e : b.1.2 = 0 := e
    refine Subtype.ext (Prod.ext (Matrix.ext fun i j => ?_) e)
    obtain ⟨c, m, q⟩ := s (single j i 1)
    have := t _ (B.mul_mem b.2 m)
    simpa [q, e, trace_mul_single] using this
  have d : Module.finrank K B = Module.finrank K (Matrix n n K) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective gi) (LinearMap.finrank_le_finrank_of_surjective fs)
  refine ⟨fun y => ?_, fun b m e => ?_⟩
  · obtain ⟨b, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).1 gi y
    exact ⟨b.1, b.2, e⟩
  · have := (injective_iff_map_eq_zero f).1 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).2 fs) ⟨b, m⟩ e
    exact congrArg (fun x : B => x.1.2) this

theorem trace_fst_eq_trace_snd_of_mem_adjoin {K n W : Type} [Field K] [Fintype n] [DecidableEq n] (P : W → Prop) (s A : W → Matrix n n K)
    (t : ∀ l : List W, (∀ w ∈ l, P w) → (l.map A).prod.trace = (l.map s).prod.trace) :
    ∀ b ∈ Algebra.adjoin K ((fun w => (s w, A w)) '' {w | P w}), b.1.trace = b.2.trace := by
  intro b m
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at m
  induction m using Submodule.span_induction with
  | mem x m =>
    have : ∃ l : List W, (∀ w ∈ l, P w) ∧ x = ((l.map s).prod, (l.map A).prod) := by
      induction m using Submonoid.closure_induction with
      | mem x m => obtain ⟨w, a, rfl⟩ := m; exact ⟨[w], by simpa using a, by simp⟩
      | one => exact ⟨[], by simp, rfl⟩
      | mul x y _ _ a b =>
        obtain ⟨l, a, rfl⟩ := a
        obtain ⟨k, b, rfl⟩ := b
        exact ⟨l ++ k, fun w m => (List.mem_append.1 m).elim (a w) (b w), by simp⟩
    obtain ⟨l, a, rfl⟩ := this
    exact (t l a).symm
  | zero => rfl
  | add x y _ _ a b => simp [a, b]
  | smul c x _ a => simp [a]

theorem equalTraceGraph_holds : NoModuleWithStandardTraces := by
  intro p _ g o W σ A hg r c t
  have lf : ∀ M ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ_[p], ∃ w, σ w = M := fun M m => by
    have : M ∈ Set.range σ := by rw [r]; exact m
    exact this
  have sp : ∀ w, σ w ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ_[p] := fun w => by
    have : σ w ∈ Set.range σ := ⟨w, rfl⟩
    rw [r] at this
    exact this
  obtain ⟨on, gr⟩ := snd_surjective_and_graph_of_trace_eq _ (SurfaceGroupOuterActions.A.eq_top_of_transvection_matrices_mem (F := ℚ_[p]) o _ fun v hv => by
    obtain ⟨w, e⟩ := lf _ (SurfaceGroupOuterActions.A.tv_mem_sp v)
    refine ⟨_, Algebra.subset_adjoin ⟨w, ?_, rfl⟩, ?_⟩
    · show SurfaceGroupOuterActions.A.IsSupportedOffHandle o (σ w)
      rw [e]
      exact SurfaceGroupOuterActions.A.su_tv (s := (· ≠ o)) hv
    · show (bc (σ w)).submatrix _ _ = _
      rw [e]; rfl) (trace_fst_eq_trace_snd_of_mem_adjoin (fun w => SurfaceGroupOuterActions.A.IsSupportedOffHandle o (σ w)) _ A t)
  have k0 : ∀ w, σ w = 0 → A w = 0 := fun w e =>
    gr _ (Algebra.subset_adjoin ⟨w, fun i k n => absurd (by rw [e]; rfl) n, rfl⟩) (by ext i j; simp [e])
  have cen : ∀ Z, (∀ w, SurfaceGroupOuterActions.A.IsSupportedOffHandle o (σ w) → Z * A w = A w * Z) → ∀ y, Z * y = y * Z := fun Z h y => by
    obtain ⟨b, m, rfl⟩ := on y
    induction m using Algebra.adjoin_induction with
    | mem x m => obtain ⟨w, a, rfl⟩ := m; exact h w a
    | algebraMap s => exact (Algebra.commutes s Z).symm
    | add x y _ _ a b => simp [mul_add, add_mul, a, b]
    | mul x y _ _ a b => rw [Prod.snd_mul, ← mul_assoc, a, mul_assoc, b, mul_assoc]
  obtain ⟨z, z0⟩ := lf 0 (zero_mem _)
  let N : Submodule ℚ_[p] (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ_[p]) :=
    { carrier := {M | ∃ w, σ w = M ∧ ∀ y, A w * y = y * A w}
      zero_mem' := ⟨z, z0, by simp [k0 z z0]⟩
      add_mem' := by
        rintro _ _ ⟨w, rfl, a⟩ ⟨v, rfl, b⟩
        obtain ⟨u, x, y⟩ := (c w v 1).1
        exact ⟨u, by simp [x], by simp [y, mul_add, add_mul, a, b]⟩
      smul_mem' := by
        rintro s _ ⟨v, rfl, b⟩
        obtain ⟨u, x, y⟩ := (c z v s).1
        exact ⟨u, by simp [x, z0], by simp [y, k0 z z0, b]⟩ }
  have su : SurfaceGroupOuterActions.A.IsSupportedOnHandles (· = o) (SurfaceGroupOuterActions.A.tv (Pi.single (.inl o) (1 : ℚ_[p]))) := SurfaceGroupOuterActions.A.su_tv (SurfaceGroupOuterActions.A.supportedOnHandles_single (by rfl) 1)
  have all := SurfaceGroupOuterActions.A.symplectic_mem_of_ne_zero_mem_lie_stable (s := fun _ => True) (fun v => (SurfaceGroupOuterActions.A.infinitesimalTransvection_sq_zero_and_symplectic (fun _ => True) v).1) (fun M m => (SurfaceGroupOuterActions.A.mem_span_transvection_and_mem_span_lie _ M m).1) N (by
      rintro M m _ ⟨w, rfl, a⟩
      obtain ⟨v, rfl⟩ := lf M m.1
      obtain ⟨u, x, y⟩ := (c v w 0).2
      exact ⟨u, x, by simp [y, Ring.lie_def, a]⟩) (SurfaceGroupOuterActions.A.tv (Pi.single (.inl o) 1)) (by
      obtain ⟨w, e⟩ := lf _ (SurfaceGroupOuterActions.A.tv_mem_sp (Pi.single (.inl o) 1))
      refine ⟨w, e, cen _ fun v a => ?_⟩
      obtain ⟨u, x, y⟩ := (c w v 0).2
      rw [← sub_eq_zero, ← Ring.lie_def, ← y]
      refine k0 u ?_
      rw [x, e, Ring.lie_def]
      ext i j
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_self, Matrix.zero_apply]
      · intro k _
        by_contra n
        exact (a _ _ (left_ne_zero_of_mul n)).2 (su _ _ (right_ne_zero_of_mul n)).1
      · intro k _
        by_contra n
        exact (a _ _ (right_ne_zero_of_mul n)).1 (su _ _ (left_ne_zero_of_mul n)).2)
    (SurfaceGroupOuterActions.A.ss_tv fun _ _ => trivial) (fun e => by
      have := congrFun (congrFun e (.inl o)) (.inr o)
      rw [SurfaceGroupOuterActions.A.tv, vecMulVec_apply, SurfaceGroupOuterActions.A.J_mulVec_inr] at this
      simp at this)
  have cm : ∀ Z y : Matrix {i : Fin g ⊕ Fin g // i.elim id id ≠ o} {i : Fin g ⊕ Fin g // i.elim id id ≠ o} ℂ_[p], Z * y = y * Z := fun Z => cen Z fun w _ => by
    obtain ⟨v, e, a⟩ := all (σ w) ⟨sp w, fun _ _ _ => ⟨trivial, trivial⟩⟩
    obtain ⟨u, x, y⟩ := (c w v (-1)).1
    rw [k0 u (by simp [x, e]), neg_one_smul, ← sub_eq_add_neg, eq_comm, sub_eq_zero] at y
    rw [y, a]
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
  obtain ⟨q, n⟩ := exists_ne o
  have := congrFun (congrFun (cm (single ⟨.inl q, n⟩ ⟨.inl q, n⟩ 1) (single ⟨.inl q, n⟩ ⟨.inr q, n⟩ 1)) ⟨.inl q, n⟩) ⟨.inr q, n⟩
  rw [single_mul_single_same, single_mul_single_of_ne _ _ _ _ (fun e => Sum.inr_ne_inl (congrArg Subtype.val e)), single_apply_same, one_mul] at this
  exact one_ne_zero this
end ProPGrothendieck.SurfaceGroupOuterActions.K
