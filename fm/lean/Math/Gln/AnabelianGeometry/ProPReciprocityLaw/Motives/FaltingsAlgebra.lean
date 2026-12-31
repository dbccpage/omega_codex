import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.Semisimple
open Matrix Module Polynomial

variable {F K n : Type} [Field F] [Field K] [Fintype n] [DecidableEq n]

variable (F) in
theorem exists_separabilityIdempotent [CharZero F] (A : Type) [Ring A] [Algebra F A]
    [FiniteDimensional F A] [IsSemisimpleRing A] :
    ∃ (m : ℕ) (a b : Fin m → A), ∑ i, a i * b i = 1 ∧ ∀ x : A, ∃ c : Fin m → Fin m → F,
      (∀ i, x * a i = ∑ j, c j i • a j) ∧ ∀ j, b j * x = ∑ i, c j i • b i := by
  let t : A →ₗ[F] F := LinearMap.trace F A ∘ₗ (Algebra.lmul F A).toLinearMap
  have ht (x : A) : t x = LinearMap.trace F A (Algebra.lmul F A x) := rfl
  have comm (x y : A) : t (x * y) = t (y * x) := by
    rw [ht, ht, map_mul (Algebra.lmul F A), map_mul (Algebra.lmul F A), LinearMap.trace_mul_comm]
  have sep (x : A) (hx : ∀ y, t (x * y) = 0) : x = 0 := by
    obtain ⟨e, he, h⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (h ▸ Ideal.mem_span_singleton_self e)
    have := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (he.map (Algebra.lmul F A))
      (by rw [← ht, ← hy, comm, hx])
    obtain rfl : e = 0 := by simpa using LinearMap.congr_fun this 1
    simpa using h
  let B : LinearMap.BilinForm F A := (LinearMap.mul F A).compr₂ t
  have hB : B.Nondegenerate := ⟨sep, fun x hx => sep x fun y => (comm x y).trans (hx y)⟩
  let a := Module.finBasis F A
  let b := B.dualBasis hB a
  have hb (x i) : b.repr x i = t (x * a i) := B.dualBasis_repr_apply hB a x i
  have ha (x j) : a.repr x j = t (b j * x) := by
    refine LinearMap.congr_fun (a.ext (f₁ := a.coord j) (f₂ := B (b j)) fun i => ?_) x
    simp [b, Finsupp.single_apply, B.apply_dualBasis_left]
  refine ⟨_, a, b, sub_eq_zero.1 (sep _ fun x => ?_), fun x =>
    ⟨fun j i => t (b j * x * a i), fun i => ?_, fun j => ?_⟩⟩
  · rw [sub_mul, one_mul, map_sub, sub_eq_zero, ht x, LinearMap.trace_eq_matrix_trace F a,
      Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, LinearMap.toMatrix_apply, ha, mul_assoc, comm, mul_assoc]
    rfl
  · simp only [mul_assoc, ← ha, a.sum_repr]
  · simp only [← hb, b.sum_repr]

def HasProjectors (Γ D : Set (Matrix n n F)) : Prop :=
  ∀ W : Submodule F (n → F), (∀ γ ∈ Γ, ∀ x ∈ W, γ *ᵥ x ∈ W) →
    ∃ e ∈ D, (∀ x, e *ᵥ x ∈ W) ∧ ∀ x ∈ W, e *ᵥ x = x

omit [DecidableEq n] in
theorem HasProjectors.mono {Γ D D' : Set (Matrix n n F)} (h : HasProjectors Γ D) (hD : D ⊆ D') :
    HasProjectors Γ D' := fun W hW => (h W hW).imp fun _ he => ⟨hD he.1, he.2⟩

theorem HasProjectors.isSemisimpleRing {Γ : Set (Matrix n n F)} (h : HasProjectors Γ Γ.centralizer) :
    IsSemisimpleRing (Algebra.adjoin F Γ) := by
  have : IsSemisimpleModule (Algebra.adjoin F Γ) (n → F) := by
    refine (isSemisimpleModule_iff _ _).2 ⟨fun W => ?_⟩
    obtain ⟨e, he, h₁, h₂⟩ := h (W.restrictScalars F) fun γ hγ x hx =>
      W.smul_mem ⟨γ, Algebra.subset_adjoin hγ⟩ hx
    let f : (n → F) →ₗ[Algebra.adjoin F Γ] W :=
      { toFun x := ⟨e *ᵥ x, h₁ x⟩
        map_add' x y := Subtype.ext (mulVec_add e x y)
        map_smul' a x := Subtype.ext <| show e *ᵥ a.1 *ᵥ x = a.1 *ᵥ e *ᵥ x by
          rw [mulVec_mulVec, mulVec_mulVec, Algebra.adjoin_le_centralizer_centralizer F Γ a.2 e he] }
    exact ⟨_, LinearMap.isCompl_of_proj (f := f) fun x => Subtype.ext (h₂ x x.2)⟩
  exact IsSemisimpleModule.of_injective (LinearMap.pi fun i : ULift.{0} n =>
    LinearMap.toSpanSingleton (Algebra.adjoin F Γ) (n → F) (Pi.single i.down 1)) fun a b hab =>
      Subtype.ext (ext_of_mulVec_single fun i => congrFun hab ⟨i⟩)

variable (K) in
theorem HasProjectors.baseChange [CharZero F] [Algebra F K] {Γ : Set (Matrix n n F)}
    (h : HasProjectors Γ Γ.centralizer) :
    HasProjectors ((Algebra.ofId F K).mapMatrix '' Γ)
      (Submodule.span K ((Algebra.ofId F K).mapMatrix '' Γ.centralizer)) := by
  intro W hW
  have := h.isSemisimpleRing
  obtain ⟨m, a, b, h₁, h₂⟩ := exists_separabilityIdempotent F (Algebra.adjoin F Γ)
  set f : Matrix n n F →ₐ[F] Matrix n n K := (Algebra.ofId F K).mapMatrix with hf
  have stable (γ) (hγ : γ ∈ Algebra.adjoin F Γ) : ∀ x ∈ W, f γ *ᵥ x ∈ W := by
    induction hγ using Algebra.adjoin_induction with
    | mem γ hγ => exact hW _ ⟨γ, hγ, rfl⟩
    | algebraMap c =>
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_mulVec, one_mulVec]
      exact fun x => W.smul_of_tower_mem c
    | add γ δ _ _ hγ hδ =>
      simp only [map_add, add_mulVec]
      exact fun x hx => add_mem (hγ x hx) (hδ x hx)
    | mul γ δ _ _ hγ hδ =>
      simp only [map_mul, ← mulVec_mulVec]
      exact fun x hx => hγ _ (hδ x hx)
  have central (P : Matrix n n F) : ∑ i, (a i).1 * P * b i ∈ Γ.centralizer := fun γ hγ => by
    obtain ⟨c, ha, hb⟩ := h₂ ⟨γ, Algebra.subset_adjoin hγ⟩
    replace ha (i) : γ * a i = ∑ j, c j i • (a j).1 := by simpa using congrArg Subtype.val (ha i)
    replace hb (j) : b j * γ = ∑ i, c j i • (b i).1 := by simpa using congrArg Subtype.val (hb j)
    simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc γ, ha, mul_assoc _ _ γ, hb, smul_mul_assoc,
      mul_smul_comm]
    exact Finset.sum_comm
  have mem (P : Matrix n n K) :
      ∑ i, f (a i) * P * f (b i) ∈ Submodule.span K (f '' Γ.centralizer) := by
    induction P using Matrix.induction_on' with
    | h_zero => simp
    | h_add P Q hP hQ => simpa only [mul_add, add_mul, Finset.sum_add_distrib] using add_mem hP hQ
    | h_std_basis i j c =>
      rw [show single i j c = c • f (single i j 1) by simp [hf]]
      simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, ← map_mul, ← map_sum]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, central _, rfl⟩)
  obtain ⟨P, hP⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  refine ⟨_, mem (LinearMap.toMatrix' (W.subtype ∘ₗ P)), fun x => ?_, fun x hx => ?_⟩ <;>
    simp only [sum_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  · exact sum_mem fun i _ => stable _ (a i).2 _ (P _).2
  · have fix (i) : (W.subtype ∘ₗ P) (f (b i) *ᵥ x) = f (b i) *ᵥ x :=
      congrArg Subtype.val (LinearMap.congr_fun hP ⟨_, stable _ (b i).2 x hx⟩)
    replace h₁ : ∑ i, (a i).1 * b i = 1 := by simpa using congrArg Subtype.val h₁
    simp only [fix, mulVec_mulVec, ← sum_mulVec, ← map_mul, ← map_sum, h₁, map_one, one_mulVec]

theorem exists_mem_span_int [CharZero K] {E : Set (Matrix n n K)} {e : Matrix n n K}
    (he : e ∈ Submodule.span K E) {d m : ℕ} {v : n → K}
    (h : aeval e (derivative^[d] e.charpoly ^ m) *ᵥ v ≠ 0) :
    ∃ x ∈ Submodule.span ℤ E, aeval x (derivative^[d] x.charpoly ^ m) *ᵥ v ≠ 0 := by
  obtain ⟨r, c, φ, rfl⟩ := Submodule.mem_span_set'.1 he
  let Y : Matrix n n (MvPolynomial (Fin r) K) := of fun i j => ∑ k, .X k * .C ((φ k).1 i j)
  have key (c : Fin r → K) (i) :
      MvPolynomial.eval c ((aeval Y (derivative^[d] Y.charpoly ^ m) *ᵥ (MvPolynomial.C ∘ v)) i) =
        (aeval (∑ k, c k • (φ k).1) (derivative^[d] (∑ k, c k • (φ k).1).charpoly ^ m) *ᵥ v) i := by
    have : Y.map (MvPolynomial.eval c) = ∑ k, c k • (φ k).1 := by ext; simp [Y, Matrix.sum_apply]
    rw [RingHom.map_mulVec, ← this, charpoly_map, iterate_derivative_map, ← Polynomial.map_pow]
    congr 1
    · exact map_aeval_eq_aeval_map (φ := MvPolynomial.eval c)
        (ψ := (MvPolynomial.eval c).mapMatrix (m := n))
        (RingHom.ext fun _ => by simp [algebraMap_eq_diagonal]) _ Y
    · ext; simp
  contrapose! h
  ext i
  rw [← key, MvPolynomial.funext_set (p := (_ *ᵥ _) i) (q := 0) (fun _ => Set.range (Int.cast : ℤ → K))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun c hc => ?_]
  · simp
  choose z hz using fun k => hc k trivial
  rw [key, h _ (sum_mem fun k _ => ?_), map_zero, Pi.zero_apply]
  rw [← hz, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (φ k).2)

theorem aeval_pow_eq_zero [IsAlgClosed K] {H : Type} [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] (T : End K H) {P : K[X]} (h : ∀ c, T.HasEigenvalue c → P.IsRoot c) :
    aeval T (P ^ finrank K H) = 0 := by
  refine aeval_eq_zero_of_dvd_aeval_eq_zero ?_ T.aeval_self_charpoly
  have := Multiset.prod_dvd_prod_of_dvd (S := T.charpoly.roots) (X - C ·) (fun _ => P) fun c hc =>
    dvd_iff_isRoot.2 (h c ((End.hasEigenvalue_iff_isRoot_charpoly T c).2 (isRoot_of_mem_roots hc)))
  rwa [← (IsAlgClosed.splits _).eq_prod_roots_of_monic T.charpoly_monic, Multiset.map_const',
    Multiset.prod_replicate, IsAlgClosed.card_roots_eq_natDegree, T.charpoly_natDegree] at this

theorem rootMultiplicity_projector {e : Matrix n n K} (he : ∀ x, e *ᵥ e *ᵥ x = e *ᵥ x) :
    e.charpoly.rootMultiplicity 1 = finrank K (LinearMap.range e.mulVecLin) := by
  suffices End.maxGenEigenspace e.mulVecLin 1 = LinearMap.range e.mulVecLin by
    rw [← this, LinearMap.finrank_maxGenEigenspace_eq, charpoly_mulVecLin]
  ext x
  rw [End.mem_maxGenEigenspace, one_smul]
  refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨y, hy⟩ => ⟨1, by simp [← hy, he, -mulVec_mulVec]⟩⟩
  induction k generalizing x with
  | zero => exact ⟨0, by simpa using hk.symm⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih _ ⟨k, hk⟩ hk
    exact ⟨x - y, by rw [map_sub, hy]; exact sub_sub_cancel _ _⟩

section eigenspace
variable {G V : Type} [AddCommGroup V] [Module K V] (γ : G → Matrix n n K) (R : G → End K V)

def intertwiners : Submodule K (V →ₗ[K] n → K) where
  carrier := {f | ∀ σ v, f (R σ v) = γ σ *ᵥ f v}
  zero_mem' := by simp
  add_mem' hf hg σ v := by simp [hf σ v, hg σ v, mulVec_add]
  smul_mem' c f hf σ v := by simp [hf σ v, mulVec_smul]

variable {γ R} {E : Set (Matrix n n K)}

omit [DecidableEq n] in
theorem injective_of_ne_zero (hR : Submodule.span K (Set.range R) = ⊤) {f : V →ₗ[K] n → K}
    (hf : f ∈ intertwiners γ R) (h0 : f ≠ 0) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun v hv => by_contra fun h => h0 (LinearMap.ext fun w => ?_)
  obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one K h
  have : f ∘ₗ LinearMap.applyₗ v = 0 := LinearMap.ext_on_range hR fun σ => by simp [hf σ v, hv]
  simpa [hl] using LinearMap.congr_fun this (l.smulRight w)

theorem mulVec_comm_of_mem_span (hE : ∀ x ∈ E, ∀ σ, Commute x (γ σ)) {x : Matrix n n K}
    (hx : x ∈ Submodule.span K E) (σ : G) (y : n → K) : x *ᵥ γ σ *ᵥ y = γ σ *ᵥ x *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, Commute.span_left (fun x hx => hE x hx σ) x hx]

theorem exists_summand (hE : ∀ x ∈ E, ∀ σ, Commute x (γ σ))
    (h : HasProjectors (Set.range γ) (Submodule.span K E)) {W : Submodule K (n → K)}
    {π : (n → K) →ₗ[K] V} (hπ : W.map π = ⊤)
    (hW : ∀ σ, ∀ x ∈ W, γ σ *ᵥ x ∈ W ∧ π (γ σ *ᵥ x) = R σ (π x)) :
    ∃ i ∈ intertwiners γ R, Function.Injective i := by
  obtain ⟨e, he, h₁, h₂⟩ := h (W ⊓ LinearMap.ker π) <| Set.forall_mem_range.2 fun σ x hx =>
    ⟨(hW σ x hx.1).1, (hW σ x hx.1).2.trans (by rw [hx.2, map_zero])⟩
  obtain ⟨s, hs⟩ := (π.domRestrict W).exists_rightInverse_of_surjective (by simpa using hπ)
  replace hs (v) : π (s v) = v := LinearMap.congr_fun hs v
  refine ⟨(1 - e.mulVecLin) ∘ₗ W.subtype ∘ₗ s, fun σ v => ?_,
    Function.LeftInverse.injective (g := π) fun v => ?_⟩
  · have := h₂ (s (R σ v) - γ σ *ᵥ s v)
      ⟨sub_mem (s _).2 (hW σ _ (s v).2).1, by simp [(hW σ _ (s v).2).2, hs]⟩
    rw [mulVec_sub, mulVec_comm_of_mem_span hE he] at this
    change s (R σ v) - e *ᵥ s (R σ v) = γ σ *ᵥ (s v - e *ᵥ s v)
    rw [mulVec_sub]
    linear_combination -this
  · simp [hs, show π _ = 0 from (h₁ (s v)).2]

theorem exists_eigenspace [CharZero K] [IsAlgClosed K] [Nontrivial V]
    (hR : Submodule.span K (Set.range R) = ⊤) (hE : ∀ x ∈ E, ∀ σ, Commute x (γ σ))
    (h : HasProjectors (Set.range γ) (Submodule.span K E)) {i : V →ₗ[K] n → K}
    (hi : i ∈ intertwiners γ R) (inj : Function.Injective i) :
    ∃ x ∈ Submodule.span ℤ E, ∃ c : K, ∃ f ∈ intertwiners γ R, Function.Injective f ∧
      LinearMap.range f = End.eigenspace x.mulVecLin c := by
  have := FiniteDimensional.of_injective i inj
  obtain ⟨e, he, h₁, h₂⟩ := h (LinearMap.range i) <|
    Set.forall_mem_range.2 fun σ _ ⟨v, hv⟩ => ⟨R σ v, hv ▸ hi σ v⟩
  have rank : e.charpoly.rootMultiplicity 1 = finrank K V := by
    rw [rootMultiplicity_projector fun x => h₂ _ (h₁ x), ← LinearMap.finrank_range_of_inj inj,
      show LinearMap.range e.mulVecLin = LinearMap.range i from
        le_antisymm (fun _ ⟨x, hx⟩ => hx ▸ h₁ x) fun x hx => ⟨x, h₂ x hx⟩]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨x, hx, hv⟩ := exists_mem_span_int he (d := finrank K V) (m := finrank K (intertwiners γ R))
      (v := i v) <| by
    rw [← toLinAlgEquiv'_apply, ← aeval_algHom_apply, End.aeval_apply_of_mem_apply_eq_smul (μ := 1)
      (by simpa using h₂ _ ⟨v, rfl⟩), eval_pow, ← rank, eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (pow_ne_zero _ (smul_ne_zero (Nat.factorial_ne_zero _)
      (eval_divByMonic_pow_rootMultiplicity_ne_zero _ e.charpoly_monic.ne_zero)))
      ((map_ne_zero_iff i inj).2 hv)
  let T : End K (intertwiners γ R) := (LinearMap.llcomp K V _ _ x.mulVecLin).restrict fun f hf σ v =>
    (congrArg (x *ᵥ ·) (hf σ v)).trans
      (mulVec_comm_of_mem_span hE (Submodule.span_subset_span ℤ K E hx) σ _)
  have hT (P : K[X]) (f : intertwiners γ R) : (aeval T P f).1 v = aeval x P *ᵥ f.1 v := by
    induction P using Polynomial.induction_on generalizing f with
    | C c => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
    | add P Q hP hQ => simp [hP, hQ, add_mulVec]
    | monomial k c ih =>
      rw [pow_succ, ← mul_assoc, map_mul (aeval T), map_mul (aeval x), End.mul_apply, ih, aeval_X,
        aeval_X, ← mulVec_mulVec]
      rfl
  obtain ⟨c, hc, simple⟩ : ∃ c, T.HasEigenvalue c ∧ ¬(derivative^[finrank K V] x.charpoly).IsRoot c := by
    contrapose! hv
    rw [← hT _ ⟨i, hi⟩, aeval_pow_eq_zero T hv]
    rfl
  obtain ⟨f, hf⟩ := hc.exists_hasEigenvector
  have inj := injective_of_ne_zero hR f.2 (by simpa using hf.2)
  refine ⟨x, hx, c, f, f.2, inj, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact End.mem_eigenspace_iff.2 (congrArg (·.1 w) hf.apply_eq_smul)
  · refine (LinearMap.finrank_eigenspace_le _ c).trans ?_
    rw [LinearMap.finrank_range_of_inj inj, charpoly_mulVecLin]
    exact not_lt.1 (mt isRoot_iterate_derivative_of_lt_rootMultiplicity simple)

end eigenspace
end MainClauses.AnabelianReciprocity.ProP.Motives.Semisimple
