import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.ApproximateDegrees

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.T
open MvPolynomial Filter
variable {R ι : Type} [CommRing R]

def NewtonCondition (I : Ideal (MP ι R)) : Prop := ∃ N : ι → MP ι R, (∀ i, N i - X i ∈ I) ∧ ∀ f ∈ I, aeval N f ∈ I ^ 2

theorem newton_ker_of_smooth {S : Type} [CommRing S] (φ : R →+* S) (h : φ.Smooth) (s : ι → S) (hs : Function.Surjective (eval₂Hom φ s)) :
    NewtonCondition (RingHom.ker (eval₂Hom φ s)) := by
  letI := φ.toAlgebra
  obtain ⟨σ, e⟩ := (Algebra.FormallySmooth.iff_split_surjection (aeval s : MP ι R →ₐ[R] S) hs).1 h.formallySmooth
  choose N hN using fun i => Ideal.Quotient.mk_surjective (σ (s i))
  refine ⟨N, fun i => ?_, fun f hf => ?_⟩
  · have := AlgHom.congr_fun e (s i)
    rw [AlgHom.comp_apply, ← hN] at this
    rw [RingHom.mem_ker, map_sub, eval₂Hom_X']
    exact sub_eq_zero.2 this
  · have := AlgHom.congr_fun (algHom_ext (f := (Ideal.Quotient.mkₐ R _).comp (aeval N)) (g := σ.comp (aeval s)) fun i => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, aeval_X]; exact hN i) f
    rw [AlgHom.comp_apply, AlgHom.comp_apply, show aeval s f = 0 from hf, map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this

def standardEtaleIdeal (A : Polynomial R) (d : R) : Ideal (MP Bool R) := Ideal.span {Polynomial.aeval (X true) A, X false * C d - 1}
theorem newton_standardEtaleIdeal {A u w : Polynomial R} {d : R} (h : u * A + w * A.derivative = Polynomial.C d) : NewtonCondition (standardEtaleIdeal A d) := by
  have h1 : Polynomial.aeval (X true) A ∈ standardEtaleIdeal A d := Ideal.subset_span (by simp)
  have h2 : X false * C d - 1 ∈ standardEtaleIdeal A d := Ideal.subset_span (by simp)
  have h3 := congrArg (Polynomial.aeval (X true : MP Bool R)) h
  simp only [map_add, map_mul, Polynomial.aeval_C, algebraMap_eq] at h3
  refine ⟨fun b => X b + cond b (-(Polynomial.aeval (X true) w * X false) * Polynomial.aeval (X true) A) (-X false * (X false * C d - 1)), ?_, ?_⟩
  · rintro (_ | _) <;> rw [add_sub_cancel_left]
    exacts [Ideal.mul_mem_left _ _ h2, Ideal.mul_mem_left _ _ h1]
  · refine fun f hf => Ideal.mem_comap.1 (Ideal.span_le.2 ?_ hf)
    rw [pow_two]
    rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_comap]
    · rw [← Polynomial.aeval_algHom_apply, aeval_X, cond_true]
      obtain ⟨k, hk⟩ := (A.map (algebraMap R (MP Bool R))).binomExpansion (X true) (-(Polynomial.aeval (X true) w * X false) * Polynomial.aeval (X true) A)
      simp only [Polynomial.derivative_map, Polynomial.eval_map_algebraMap] at hk
      rw [hk]
      convert sub_mem (Ideal.mul_mem_left _ (X false * Polynomial.aeval (X true) u + k * (Polynomial.aeval (X true) w * X false) ^ 2)
        (Ideal.mul_mem_mul h1 h1)) (Ideal.mul_mem_mul h1 h2) using 1
      rw [← h3]
      ring
    · convert neg_mem (Ideal.mul_mem_mul h2 h2) using 1
      simp only [map_sub, map_mul, map_one, aeval_X, aeval_C, algebraMap_eq, cond_false]
      ring

theorem mp_top (V : Subring (MP ι R)) (h1 : ∀ r, C r ∈ V) (h2 : ∀ i, X i ∈ V) (f) : f ∈ V :=
  MvPolynomial.induction_on f h1 (fun _ _ => add_mem) fun _ i a => mul_mem a (h2 i)

variable {q : ℕ} [Fact q.Prime] {E : Type} [NormedCommRing E] [IsUltrametricDist E] [NormedAlgebra ℚ_[q] E]
def frS {S : Type} [CommRing S] (f f' : S →+* E) (h1 : ‖(1 : E)‖ = 1) (h2 : q ≠ 2) : Subring S where
  carrier := {x | ‖f x‖ ≤ 1 ∧ ‖f' x‖ ≤ 1 ∧ ‖f x - f' x ^ q‖ ≤ qi q}
  zero_mem' := by simp [(Fact.out : q.Prime).ne_zero]
  one_mem' := by simp [h1]
  add_mem' {x y} a b := by
    simp only [Set.mem_setOf_eq, map_add]
    refine ⟨ultrametric_norm_add_le₁₁ a.1 b.1, ultrametric_norm_add_le₁₁ a.2.1 b.2.1, ?_⟩
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : q.Prime) (⟨_, a.2.1⟩ : ub h1) ⟨_, b.2.1⟩
    have e := congrArg Subtype.val hr
    push_cast at e
    convert ultrametric_norm_sub_le₁₀ (ultrametric_norm_add_le₁₁ a.2.2 b.2.2) ((norm_prime_pow_mul_le 1 (nml (nml a.2.1 b.2.1) r.2)).trans_eq (pow_one _)) using 2
    rw [e]
    ring
  neg_mem' a := by simpa [((Fact.out : q.Prime).odd_of_ne_two h2).neg_pow, neg_add_eq_sub, norm_sub_rev] using a
  mul_mem' a b := by
    simp only [Set.mem_setOf_eq, map_mul, mul_pow]
    exact ⟨nml a.1 b.1, nml a.2.1 b.2.1, norm_mul_sub_mul_le_of_norm_le_one a.2.2 b.2.2 (pow_mem (S := ub h1) a.2.1 _) b.1⟩
omit [NormedAlgebra ℚ_[q] E] in
theorem pow_cg (h1 : ‖(1 : E)‖ = 1) {x y : E} {r} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (c : ‖x - y‖ ≤ r) (k : ℕ) : ‖x ^ k - y ^ k‖ ≤ r := by
  induction k with
  | zero => simpa using (norm_nonneg _).trans c
  | succ k ih => rw [pow_succ, pow_succ]; exact norm_mul_sub_mul_le_of_norm_le_one ih c (pow_mem (S := ub h1) b _) a
theorem fr_int (h1 : ‖(1 : E)‖ = 1) (h2 : q ≠ 2) {x : E} {k : ℤ} (h : ‖x - k‖ ≤ qi q) : ‖x‖ ≤ 1 ∧ ‖x - x ^ q‖ ≤ qi q := by
  have a := intCast_mem (frS (RingHom.id E) (RingHom.id E) h1 h2) k
  have b : ‖x‖ ≤ 1 := by simpa using ultrametric_norm_add_le₁₁ (h.trans qi1.le) a.1
  exact ⟨b, ntr (ntr h a.2.2) (pow_cg h1 a.1 b (by rwa [norm_sub_rev]) q)⟩

theorem newton_exists_root_of_bounded_degree [Finite ι] {I : Ideal (MP ι R)} (hI : NewtonCondition I) {Γ U : Set R} (hR : ∀ r, r ∈ Subring.closure (U ∪ Γ)) (m : ℕ) : ∃ K,
    ∀ (q : ℕ) [Fact q.Prime] (E : Type) [NormedCommRing E] [IsUltrametricDist E] [NormedAlgebra ℚ_[q] E] [CompleteSpace E] (W : Lev E) (V : Subring E)
      (τ π : R →+* E) (y : ι → E) (D : ℕ) (h2 : q ≠ 2), qi q ^ m ≤ W.ε → IsClosed (V : Set E) → V ≤ ub W.h1 → (∀ r, τ r ∈ V ∧ r ∈ frS τ π W.h1 h2) →
      (∀ r ∈ Γ, τ r ∈ W.S D) → (∀ r ∈ U, τ r ∈ W.S 0) → (∀ i, y i ∈ V ∧ y i ^ q ∈ W.S D) → (∀ f ∈ I, eval₂Hom π y f = 0) →
      ∃ x : ι → E, (∀ i, x i ∈ V ∧ x i ∈ W.S (K * D)) ∧ (∀ f ∈ I, eval₂Hom τ x f = 0) ∧ ∀ f, f ∈ frS (eval₂Hom τ x) (eval₂Hom π y) W.h1 h2 := by
  obtain ⟨N, N1, N2⟩ := hI
  obtain ⟨c, hc⟩ := bound (fun i c => N i ∈ GeneratorDegreeSubgroup (C '' Γ ∪ Set.range X) (C '' U) c) (fun _ _ _ a b => GeneratorDegreeSubgroup.up b a) fun i => GeneratorDegreeSubgroup.ex (mp_top _
    (fun r => (Subring.closure_le (t := Subring.comap C (Subring.closure (C '' U ∪ (C '' Γ ∪ Set.range (X : ι → MP ι R)))))).2 (by
      rintro x (a | a)
      exacts [Subring.mem_comap.2 (Subring.subset_closure (.inl ⟨x, a, rfl⟩)),
        Subring.mem_comap.2 (Subring.subset_closure (.inr (.inl ⟨x, a, rfl⟩)))]) (hR r))
    (fun i => Subring.subset_closure (.inr (.inr ⟨i, rfl⟩))) _)
  refine ⟨(c + 1) ^ m, fun q _ E _ _ _ _ W V τ π y D h2 hm Vc V1 hτ hΓ hU hy h0 => ?_⟩
  obtain ⟨it, i0, i1⟩ : ∃ it : ℕ → ι → E, (∀ i, it 0 i = y i ^ q) ∧ ∀ k i, it (k + 1) i = eval₂Hom τ (it k) (N i) :=
    ⟨fun k => Nat.rec (fun i => y i ^ q) (fun _ x i => eval₂Hom τ x (N i)) k, fun _ => rfl, fun _ _ => rfl⟩
  have fr : ∀ x : ι → E, (∀ i, x i ∈ V) → (∀ i, ‖x i - it 0 i‖ ≤ qi q) → ∀ f, f ∈ frS (eval₂Hom τ x) (eval₂Hom π y) W.h1 h2 :=
    fun x a b => mp_top _ (fun r => by simpa [frS] using (hτ r).2) fun i => by simpa [frS, ← i0] using ⟨V1 (a i), V1 (hy i).1, b i⟩
  have a1 : ∀ k i, it k i ∈ V ∧ it k i ∈ W.S ((c + 1) ^ k * D) := by
    intro k
    induction k with
    | zero => exact fun i => i0 i ▸ ⟨pow_mem (hy i).1 _, by simpa using (hy i).2⟩
    | succ k ih =>
      intro i
      rw [i1, pow_succ', mul_assoc]
      refine ⟨mp_top (V.comap _) (fun r => by simpa using (hτ r).1) (fun i => by simpa using (ih i).1) _, Lev.map _ ?_ ?_ (GeneratorDegreeSubgroup.up (hc i) (by omega))⟩
      · rintro _ (⟨r, a, rfl⟩ | ⟨i, rfl⟩)
        · simpa using Lev.up (hΓ r a) (Nat.le_mul_of_pos_left _ (by positivity))
        · simpa using (ih i).2
      · rintro _ ⟨r, a, rfl⟩
        simpa using hU r a
  have a2 : ∀ k, ∀ f ∈ I, ‖eval₂Hom τ (it k) f‖ ≤ qi q ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro f hf
      have := (fr _ (fun i => (a1 0 i).1) (by simp) f).2.2
      rwa [h0 f hf, zero_pow (Fact.out : q.Prime).ne_zero, sub_zero, ← pow_one (qi q)] at this
    | succ k ih =>
      intro f hf
      rw [show eval₂Hom τ (it (k + 1)) = (eval₂Hom τ (it k)).comp (aeval N).toRingHom from ringHom_ext (by simp) (by simp [i1])]
      refine Submodule.mul_induction_on (C := fun z => ‖eval₂Hom τ (it k) z‖ ≤ _) (pow_two I ▸ N2 f hf) (fun a b c d => ?_) fun a b c d => ?_
      · rw [map_mul]
        exact (nmul (ih a b) (ih c d)).trans (by rw [← pow_add]; exact inv_prime_pow_antitone (by omega))
      · rw [map_add]; exact ultrametric_norm_add_le₁₁ c d
  have a3 : ∀ k i, ‖it (k + 1) i - it k i‖ ≤ qi q ^ (k + 1) := fun k i => by simpa [i1] using a2 k _ (N1 i)
  choose x hx using fun i => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun k => it k i) (qi q) (qi q) qi1 fun k => by
    rw [dist_comm, dist_eq_norm, ← pow_succ']; exact a3 k i)
  have a4 : ∀ k i, ‖x i - it k i‖ ≤ qi q ^ (k + 1) := fun k i => le_of_tendsto ((hx i).sub_const _).norm ((eventually_ge_atTop k).mono fun l hl => by
    induction l, hl using Nat.le_induction with
    | base => simp
    | succ l hl ih => exact ntr ((a3 l i).trans (inv_prime_pow_antitone (by omega))) ih)
  have a5 : ∀ i, x i ∈ V := fun i => Vc.mem_of_tendsto (hx i) (.of_forall fun k => (a1 k i).1)
  refine ⟨x, fun i => ⟨a5 i, Lev.near (a1 m i).2 ((a4 m i).trans ((inv_prime_pow_antitone (by omega)).trans hm))⟩, fun f hf => zero_of (q := q) fun k => ?_,
    fr x a5 fun i => (a4 0 i).trans_eq (pow_one _)⟩
  have := mp_top (eqs (eval₂Hom τ x) (eval₂Hom τ (it k)) (qp0 (q := q) (k + 1)) W.h1) (fun r => by simpa [eqs] using (hτ r).2.1)
    (fun i => by simpa [eqs] using And.intro (show ‖x i‖ ≤ 1 from V1 (a5 i)) (And.intro (show ‖it k i‖ ≤ 1 from V1 (a1 k i).1) (a4 k i))) f
  simpa using (ultrametric_norm_add_le₁₁ this.2.2 (a2 k f hf)).trans (inv_prime_pow_antitone k.le_succ)

end MumfordTateTateForms.LG.LevelRing.T
