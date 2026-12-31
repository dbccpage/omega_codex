import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

def isPolynomialAlongLines {C V : Type} [Field C] [AddCommGroup V] [Module C V] (φ : V → C) : Prop :=
  ∀ x v, ∃ p : Polynomial C, ∀ t : C, φ (x + t • v) = p.eval t

section
variable {C V W : Type} [Field C] [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W]

theorem isPolynomialAlongLines_const (c : C) : isPolynomialAlongLines (fun _ : V => c) := fun _ _ => ⟨Polynomial.C c, fun _ => by simp⟩
theorem isPolynomialAlongLines_add {φ ψ : V → C} (h : isPolynomialAlongLines φ) (h' : isPolynomialAlongLines ψ) : isPolynomialAlongLines fun x => φ x + ψ x := fun x v => by
  obtain ⟨p, hp⟩ := h x v
  obtain ⟨q, hq⟩ := h' x v
  exact ⟨p + q, fun t => by simp [hp, hq]⟩
theorem isPolynomialAlongLines_sub {φ ψ : V → C} (h : isPolynomialAlongLines φ) (h' : isPolynomialAlongLines ψ) : isPolynomialAlongLines fun x => φ x - ψ x := fun x v => by
  obtain ⟨p, hp⟩ := h x v
  obtain ⟨q, hq⟩ := h' x v
  exact ⟨p - q, fun t => by simp [hp, hq]⟩
theorem isPolynomialAlongLines_mul {φ ψ : V → C} (h : isPolynomialAlongLines φ) (h' : isPolynomialAlongLines ψ) : isPolynomialAlongLines fun x => φ x * ψ x := fun x v => by
  obtain ⟨p, hp⟩ := h x v
  obtain ⟨q, hq⟩ := h' x v
  exact ⟨p * q, fun t => by simp [hp, hq]⟩
theorem isPolynomialAlongLines_prod {I : Type} [Fintype I] {φ : I → V → C} (h : ∀ i, isPolynomialAlongLines (φ i)) : isPolynomialAlongLines fun x => ∏ i, φ i x := fun x v => by
  choose p hp using fun i => h i x v
  exact ⟨∏ i, p i, fun t => by simp [hp, Polynomial.eval_prod]⟩
theorem isPolynomialAlongLines_sum {I : Type} [Fintype I] {φ : I → V → C} (h : ∀ i, isPolynomialAlongLines (φ i)) : isPolynomialAlongLines fun x => ∑ i, φ i x := fun x v => by
  choose p hp using fun i => h i x v
  exact ⟨∑ i, p i, fun t => by simp [hp, Polynomial.eval_finsetSum]⟩
theorem isPolynomialAlongLines_comp {φ : W → C} (h : isPolynomialAlongLines φ) (g : V → W) (hg : ∀ x v, ∃ w, ∀ t : C, g (x + t • v) = g x + t • w) :
    isPolynomialAlongLines fun x => φ (g x) := fun x v => by
  obtain ⟨w, hw⟩ := hg x v
  obtain ⟨p, hp⟩ := h (g x) w
  exact ⟨p, fun t => by simp only [hw, hp]⟩
theorem eq_zero_on_line_of_infinite_zeros {φ : V → C} (h : isPolynomialAlongLines φ) (x v : V) (hi : {t : C | φ (x + t • v) = 0}.Infinite) (t : C) :
    φ (x + t • v) = 0 := by
  obtain ⟨p, hp⟩ := h x v
  have : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p (by simpa only [hp, Polynomial.IsRoot] using hi)
  rw [hp, this, Polynomial.eval_zero]
theorem isPolynomialAlongLines_coord {J : Type} (i : J) : isPolynomialAlongLines fun x : J → C => x i := fun x v =>
  ⟨Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i), fun t => by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]⟩
theorem isPolynomialAlongLines_linear {J : Type} [Fintype J] (e : J → C) : isPolynomialAlongLines fun x : J → C => ∑ i, e i * x i :=
  isPolynomialAlongLines_sum fun i => isPolynomialAlongLines_mul (isPolynomialAlongLines_const _) (isPolynomialAlongLines_coord i)
theorem isPolynomialAlongLines_eval {J : Type} (P : MvPolynomial J C) : isPolynomialAlongLines fun x : J → C => MvPolynomial.eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using isPolynomialAlongLines_const a
  | add p q hp hq => simpa using isPolynomialAlongLines_add hp hq
  | mul_X p i hp => simpa using isPolynomialAlongLines_mul hp (isPolynomialAlongLines_coord i)
theorem isPolynomialAlongLines_e2_left {J : Type} (F : MvPolynomial (J ⊕ J) C) (b : J → C) : isPolynomialAlongLines fun a => e2 F a b :=
  isPolynomialAlongLines_comp (isPolynomialAlongLines_eval F) (fun a => Sum.elim a b) fun x v => ⟨Sum.elim v 0, fun t => by funext s; cases s <;> simp⟩
theorem isPolynomialAlongLines_e2_right {J : Type} (F : MvPolynomial (J ⊕ J) C) (a : J → C) : isPolynomialAlongLines fun b => e2 F a b :=
  isPolynomialAlongLines_comp (isPolynomialAlongLines_eval F) (fun b => Sum.elim a b) fun x v => ⟨Sum.elim 0 v, fun t => by funext s; cases s <;> simp⟩
end

section
variable {C₀ C : Type} [Field C₀] [Infinite C₀] [Field C] (j : C₀ →+* C)

theorem eq_zero_on_line_of_eventually_cofinite {J : Type} {φ : (J → C) → C} (h : isPolynomialAlongLines φ) (x : J → C) (b : J → C₀)
    (H : ∀ᶠ t : C₀ in cofinite, φ (x + j ∘ (t • b)) = 0) (t : C) : φ (x + t • (j ∘ b)) = 0 := by
  apply eq_zero_on_line_of_infinite_zeros h
  have h1 : {t : C₀ | φ (x + j ∘ (t • b)) = 0}.Infinite := Set.infinite_of_finite_compl H
  refine (h1.image j.injective.injOn).mono ?_
  rintro _ ⟨s, hs, rfl⟩
  have : j s • (j ∘ b) = j ∘ (s • b) := by funext l; simp
  simp only [Set.mem_ofPred_eq, this]
  exact hs

theorem eq_zero_on_subspace_of_rational_points {I J : Type} [Fintype J] (L : I → J → C₀) {φ : (J → C) → C} (h : isPolynomialAlongLines φ)
    (H : ∀ a : J → C₀, (∀ i, ∑ l, L i l * a l = 0) → φ (j ∘ a) = 0) (x : J → C) (hx : ∀ i, ∑ l, j (L i l) * x l = 0) :
    φ x = 0 := by
  let _ : Algebra C₀ C := j.toAlgebra
  let b := Module.Basis.ofVectorSpace C₀ C
  let u := fun s (l : J) => b.repr (x l) s
  have hu : ∀ s i, ∑ l, L i l * u s l = 0 := by
    intro s i
    have h1 := congrArg (fun c => b.repr c s) (hx i)
    have h2 : ∀ l, j (L i l) * x l = L i l • x l := fun l => rfl
    simpa [h2, Finsupp.finsetSum_apply] using h1
  have key : ∀ (S : Finset _) (a : J → C₀), (∀ i, ∑ l, L i l * a l = 0) → φ (∑ s ∈ S, b s • (j ∘ u s) + j ∘ a) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using H
    | insert s S hs ih =>
      intro a ha
      rw [Finset.sum_insert hs, add_assoc, add_comm]
      refine eq_zero_on_line_of_eventually_cofinite j h _ _ (Eventually.of_forall fun t => ?_) _
      have : j ∘ a + j ∘ (t • u s) = j ∘ (a + t • u s) := by funext l; simp
      rw [add_assoc, this]
      apply ih
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, ha, mul_left_comm _ t,
        ← Finset.mul_sum, hu, mul_zero, add_zero]
  have := key (Finset.univ.biUnion fun l => (b.repr (x l)).support) 0 (by simp)
  convert this
  funext l
  have h3 := b.linearCombination_repr (x l)
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
    (Finset.subset_biUnion_of_mem (fun l => (b.repr (x l)).support) (Finset.mem_univ l)) _ (by simp)] at h3
  rw [← h3]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Function.comp, Pi.zero_apply, map_zero, add_zero, smul_eq_mul]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

theorem eq_zero_of_rational_points {J : Type} [Fintype J] {φ : (J → C) → C} (h : isPolynomialAlongLines φ) (H : ∀ a : J → C₀, φ (j ∘ a) = 0) (x : J → C) :
    φ x = 0 :=
  eq_zero_on_subspace_of_rational_points j (I := Empty) (fun _ _ => 0) h (fun a _ => H a) x (by simp)

omit [Infinite C₀] in
theorem sy_add_smul_right {h : ℕ} (n a b : Ix h → C₀) (t : C₀) : sy n (a + t • b) = sy n a + t * sy n b := by
  simp only [sy, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Infinite C₀] in
theorem eventually_cofinite_add_mul_ne_zero (p q : C₀) (H : p ≠ 0 ∨ q ≠ 0) : ∀ᶠ t : C₀ in cofinite, p + t * q ≠ 0 := by
  by_cases hq : q = 0
  · exact Eventually.of_forall fun t => by simpa [hq] using H
  · filter_upwards [eventually_cofinite_ne (-p / q)] with t ht h
    apply ht
    field_simp
    linear_combination h

theorem exists_sy_ne_zero_on_finset {h : ℕ} (N : Finset (Ix h → C₀)) (h0 : 0 ∉ N) : ∃ b, ∀ n ∈ N, sy n b ≠ 0 := by
  induction N using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert m N _ ih =>
    obtain ⟨a, ha⟩ := ih fun h => h0 (Finset.mem_insert_of_mem h)
    obtain ⟨b, hb⟩ : ∃ b, sy m b ≠ 0 := by
      have : m ≠ 0 := fun h => h0 (h ▸ Finset.mem_insert_self _ _)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp this
      refine ⟨Pi.single i.swap 1, ?_⟩
      cases i <;> simpa [sy, Pi.single_apply] using hi
    have : ∀ᶠ t : C₀ in cofinite, ∀ n ∈ insert m N, sy n (a + t • b) ≠ 0 := by
      rw [eventually_all_finset]
      intro n hn
      simp only [sy_add_smul_right]
      apply eventually_cofinite_add_mul_ne_zero
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact Or.inr hb
      · exact Or.inl (ha n hn)
    obtain ⟨t, ht⟩ := this.exists
    exact ⟨_, ht⟩

theorem eq_zero_of_vanishing_on_generic_set {h : ℕ} {S : Set (Ix h → C₀)} (hS : VectorSetCondition S) {φ : (Ix h → C) → C} (hφ : isPolynomialAlongLines φ)
    (H : ∀ a ∈ S, φ (j ∘ a) = 0) (x : Ix h → C) : φ x = 0 := by
  obtain ⟨N, h0, hN⟩ := hS
  obtain ⟨b, hb⟩ := exists_sy_ne_zero_on_finset N h0
  obtain ⟨N', h0', hN'⟩ := hN b hb
  obtain ⟨b', hb'⟩ := exists_sy_ne_zero_on_finset N' h0'
  have e : ∀ (a b : Ix h → C₀) (t : C₀), j ∘ a + j ∘ (t • b) = j ∘ (a + t • b) := fun a b t => by funext l; simp
  have h1 : ∀ a, (∀ n ∈ N', sy n a ≠ 0) → φ (j ∘ a) = 0 := by
    intro a ha
    have := eq_zero_on_line_of_eventually_cofinite j hφ (j ∘ a) b ((hN' a ha).mono fun t ht => by rw [e]; exact H _ ht) 0
    simpa using this
  refine eq_zero_of_rational_points j hφ (fun a => ?_) x
  have h2 : ∀ᶠ t : C₀ in cofinite, ∀ n ∈ N', sy n (a + t • b') ≠ 0 := by
    rw [eventually_all_finset]
    intro n hn
    simp only [sy_add_smul_right]
    exact eventually_cofinite_add_mul_ne_zero _ _ (Or.inr (hb' n hn))
  have := eq_zero_on_line_of_eventually_cofinite j hφ (j ∘ a) b' (h2.mono fun t ht => by rw [e]; exact h1 _ ht) 0
  simpa using this
end

end ProPGrothendieck.NodalCurveReduction
