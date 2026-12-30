import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
variable {C : Type} [NormedField C]

theorem isRationallyApproximableOn_mono_congr {f g : C → C} {A B : Set C} (h : IsRationallyApproximableOn f B) (hs : A ⊆ B) (e : ∀ t ∈ A, g t = f t) : IsRationallyApproximableOn g A := by
  intro ε hε
  obtain ⟨r, h1, h2⟩ := h ε hε
  exact ⟨r, fun t ht => h1 t (hs ht), fun t ht => by rw [e t ht]; exact h2 t (hs ht)⟩

theorem an_const_fun (k : C) (A : Set C) : IsBoundedApproximableOn (fun _ => k) A :=
  ⟨⟨‖k‖, fun _ _ => le_rfl⟩, fun ε hε => ⟨RatFunc.C k, fun t _ => by simp, fun t _ => by simp [ev, hε.le]⟩⟩

theorem exists_ratFunc_eval_eq_div (p q : C[X]) : ∃ r : RatFunc C, ∀ t, q.eval t ≠ 0 → r.denom.eval t ≠ 0 ∧ ev r t = p.eval t / q.eval t := by
  refine ⟨algebraMap _ _ p / algebraMap _ _ q, fun t ht => ?_⟩
  have hq : q ≠ 0 := by rintro rfl; simp at ht
  set r : RatFunc C := algebraMap _ _ p / algebraMap _ _ q with hr
  have h1 : r.denom.eval t ≠ 0 := fun h => ht (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)
  have h2 : r.num * q = p * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).2 hr
  refine ⟨h1, ?_⟩
  have h3 := congrArg (eval t) h2
  simp only [eval_mul] at h3
  show r.num.eval t / r.denom.eval t = _
  rw [div_eq_div_iff h1 ht, h3]

theorem isRationallyApproximableOn_comp_inv {f : C → C} {A : Set C} (h : IsRationallyApproximableOn f A) : IsRationallyApproximableOn (fun t => f t⁻¹) {t | t ≠ 0 ∧ t⁻¹ ∈ A} := by
  intro ε hε
  obtain ⟨r, h1, h2⟩ := h ε hε
  have key : ∀ (N : ℕ) (p : C[X]) (t : C), t ≠ 0 → p.natDegree ≤ N → (reflect N p).eval t * t⁻¹ ^ N = p.eval t⁻¹ := by
    intro N p t ht hp
    letI : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
    have := eval₂_reflect_mul_pow (RingHom.id C) t⁻¹ N p hp
    simpa [eval₂_id] using this
  set N := max r.num.natDegree r.denom.natDegree
  obtain ⟨s, hs⟩ := exists_ratFunc_eval_eq_div (reflect N r.num) (reflect N r.denom)
  have h3 : ∀ t ∈ {t : C | t ≠ 0 ∧ t⁻¹ ∈ A}, (reflect N r.denom).eval t ≠ 0 := by
    intro t ht h
    have := key N r.denom t ht.1 (le_max_right _ _)
    rw [h, zero_mul] at this
    exact h1 _ ht.2 this.symm
  refine ⟨s, fun t ht => (hs t (h3 t ht)).1, fun t ht => ?_⟩
  have : ev s t = ev r t⁻¹ := by
    rw [(hs t (h3 t ht)).2]
    show _ = r.num.eval t⁻¹ / r.denom.eval t⁻¹
    rw [← key N r.denom t ht.1 (le_max_right _ _), ← key N r.num t ht.1 (le_max_left _ _),
      mul_div_mul_right _ _ (pow_ne_zero _ (inv_ne_zero ht.1))]
  rw [this]; exact h2 _ ht.2

def nowhereOrCofinitelyOn {ι : Type} (S : Set C) (T : C → Prop) (v : ι → C → C) (A : Set C) : Prop :=
  (∀ t ∈ A ∩ S, ¬ T t) ∨ ∃ Z : Finset C, (∀ t ∈ A ∩ (S \ Z), T t) ∧ ∀ i, IsRationallyApproximableOn (v i) (A ∩ (S \ Z))

theorem gluesAlongCircles_nowhereOrCofinitelyOn [∀ x : C, NeBot (𝓝[≠] x)] {ι : Type} {S : Set C} (hS : Dense S) (T : C → Prop) (v : ι → C → C)
    (hc : ∀ (a c : C) F, c ≠ 0 → (DiscLessResidueDiscs a c F).Nonempty ∧ IsOpen (DiscLessResidueDiscs a c F))
    (hg : ∀ (S : Set C) c ε, Dense S → GluesAlongCircles fun A => Gd c ε (A ∩ S)) : GluesAlongCircles (nowhereOrCofinitelyOn S T v) := by
  refine ⟨Or.inl (by simp), ?_, ?_⟩
  · rintro A B hs (h | ⟨Z, h1, h2⟩)
    · exact Or.inl fun t ht => h t ⟨hs ht.1, ht.2⟩
    · exact Or.inr ⟨Z, fun t ht => h1 t ⟨hs ht.1, ht.2⟩, fun i => isRationallyApproximableOn_mono_congr (h2 i) (Set.inter_subset_inter_left _ hs) fun _ _ => rfl⟩
  · intro A B a c F h0 hA hB hd hs
    have hp : ∀ Z : Finset C, ∃ t ∈ DiscLessResidueDiscs a c F, t ∈ S \ Z := fun Z => by
      obtain ⟨t, h1, h2⟩ := (hS.sdiff_finset Z).inter_open_nonempty _ (hc a c F h0).2 (hc a c F h0).1
      exact ⟨t, h1, h2⟩
    rcases hA with hA | ⟨Z, h1, h2⟩ <;> rcases hB with hB | ⟨Z', h3, h4⟩
    · refine Or.inl ?_
      rintro t ⟨ht | ht, h⟩
      · exact hA t ⟨ht, h⟩
      · exact hB t ⟨ht.1, h⟩
    · obtain ⟨t, h5, h6⟩ := hp Z'
      exact absurd (h3 t ⟨(hs h5).2, h6⟩) (hA t ⟨(hs h5).1, h6.1⟩)
    · obtain ⟨t, h5, h6⟩ := hp Z
      exact absurd (h1 t ⟨(hs h5).1, h6⟩) (hB t ⟨(hs h5).2, h6.1⟩)
    · have e1 : S \ (Z ∪ Z' : Finset C) ⊆ S \ Z := Set.sdiff_subset_sdiff_right (by simp)
      have e2 : S \ (Z ∪ Z' : Finset C) ⊆ S \ Z' := Set.sdiff_subset_sdiff_right (by simp)
      refine Or.inr ⟨Z ∪ Z', ?_, fun i ε hε => ?_⟩
      · rintro t ⟨ht | ht, h⟩
        · exact h1 t ⟨ht, e1 h⟩
        · exact h3 t ⟨ht.1, e2 h⟩
      · exact (hg _ (v i) ε (hS.sdiff_finset (Z ∪ Z'))).2.2 A B a c F h0
          (isRationallyApproximableOn_mono_congr (h2 i) (Set.inter_subset_inter_right _ e1) (fun _ _ => rfl) ε hε)
          (isRationallyApproximableOn_mono_congr (h4 i) (Set.inter_subset_inter_right _ e2) (fun _ _ => rfl) ε hε) hd hs

theorem nowhereOrCofinitelyOn_compl_ball_of_inv {ι : Type} {S : Set C} {T : C → Prop} {v : ι → C → C} {c : C} (hc : c ≠ 0)
    (h : nowhereOrCofinitelyOn {t | t⁻¹ ∈ S} (fun t => T t⁻¹) (fun i t => v i t⁻¹) (closedBall 0 ‖c⁻¹‖)) : nowhereOrCofinitelyOn S T v (ball 0 ‖c‖)ᶜ := by
  have h0 : ∀ t ∈ (ball (0 : C) ‖c‖)ᶜ, t ≠ 0 ∧ t⁻¹ ∈ closedBall (0 : C) ‖c⁻¹‖ := by
    intro t ht
    have h1 : ‖c‖ ≤ ‖t‖ := by simpa using ht
    have h2 : 0 < ‖c‖ := norm_pos_iff.2 hc
    refine ⟨norm_pos_iff.1 (h2.trans_le h1), ?_⟩
    simpa using inv_anti₀ h2 h1
  rcases h with h | ⟨Z, h1, h2⟩
  · refine Or.inl fun t ht => ?_
    simpa using h t⁻¹ ⟨(h0 t ht.1).2, by simpa using ht.2⟩
  · have h3 : ∀ t ∈ (ball (0 : C) ‖c‖)ᶜ ∩ (S \ (Z.image fun z => z⁻¹ : Finset C)), t⁻¹ ∈ closedBall (0 : C) ‖c⁻¹‖ ∩ ({t | t⁻¹ ∈ S} \ Z) := by
      intro t ht
      refine ⟨(h0 t ht.1).2, by simpa using ht.2.1, fun hz => ht.2.2 ?_⟩
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hz, inv_inv t⟩)
    refine Or.inr ⟨Z.image fun z => z⁻¹, fun t ht => by simpa using h1 _ (h3 t ht), fun i => ?_⟩
    exact isRationallyApproximableOn_mono_congr (isRationallyApproximableOn_comp_inv (h2 i)) (fun t ht => ⟨(h0 t ht.1).1, h3 t ht⟩) fun t _ => by simp

theorem dense_inv [∀ x : C, NeBot (𝓝[≠] x)] {S : Set C} (hS : Dense S) : Dense {t : C | t⁻¹ ∈ S} := by
  have h : ({0}ᶜ : Set C) ⊆ closure {t : C | t⁻¹ ∈ S} := by
    intro u hu
    have := mem_closure_image (continuousAt_inv₀ (inv_ne_zero hu)) (hS u⁻¹)
    rw [inv_inv] at this
    refine closure_mono ?_ this
    rintro _ ⟨t, ht, rfl⟩
    simpa using ht
  exact ((dense_compl_singleton (0 : C)).mono h).of_closure

section
variable {A : Set C} (hm : ∀ a b, IsBoundedApproximableOn a A → IsBoundedApproximableOn b A → IsBoundedApproximableOn (a + b) A ∧ IsBoundedApproximableOn (a * b) A)
include hm
theorem an_finset_sum {κ : Type} (s : Finset κ) (f : κ → C → C) (h : ∀ i, IsBoundedApproximableOn (f i) A) : IsBoundedApproximableOn (fun t => ∑ i ∈ s, f i t) A := by
  induction s using Finset.induction_on with
  | empty => simpa using an_const_fun 0 A
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hm _ _ (h a) ih).1
theorem an_finset_prod {κ : Type} (s : Finset κ) (f : κ → C → C) (h : ∀ i, IsBoundedApproximableOn (f i) A) : IsBoundedApproximableOn (fun t => ∏ i ∈ s, f i t) A := by
  induction s using Finset.induction_on with
  | empty => simpa using an_const_fun 1 A
  | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (hm _ _ (h a) ih).2
theorem an_matrix_det {n : Type} [Fintype n] (B : C → Matrix n n C) (h : ∀ i j, IsBoundedApproximableOn (fun t => B t i j) A) : IsBoundedApproximableOn (fun t => (B t).det) A := by
  simp only [Matrix.det_apply']
  exact an_finset_sum hm _ _ fun σ => (hm _ _ (an_const_fun _ A) (an_finset_prod hm _ _ fun i => h _ _)).2
end

theorem nowhereOrCofinitelyOn_of_isKernelOfAnalyticMatrix {n ι κ : Type} [Fintype n] [Fintype ι] [Fintype κ] {S W : Set C} (J : C → Submodule C (n → C)) (P : Matrix κ n C) (e : ι → κ → C)
    (v : ι → C → n → C) (hm : ∀ a b, IsBoundedApproximableOn a (W ∩ S) → IsBoundedApproximableOn b (W ∩ S) → IsBoundedApproximableOn (a + b) (W ∩ S) ∧ IsBoundedApproximableOn (a * b) (W ∩ S))
    (hid : ∀ a b, IsBoundedApproximableOn a (W ∩ S) → IsBoundedApproximableOn b (W ∩ S) → (∃ t ∈ W ∩ S, b t ≠ 0) →
      ∃ Z : Finset C, (∀ t ∈ W ∩ (S \ Z), b t ≠ 0) ∧ IsRationallyApproximableOn (a / b) (W ∩ (S \ Z)))
    (hv : ∀ t ∈ S, (∀ x ∈ J t, P.mulVec x = 0 → x = 0) → ∀ a, v a t ∈ J t ∧ P.mulVec (v a t) = e a) (hJ : IsKernelOfAnalyticMatrix J (W ∩ S)) :
    nowhereOrCofinitelyOn S (fun t => ∀ x ∈ J t, P.mulVec x = 0 → x = 0) (fun (q : ι × n) t => v q.1 t q.2) W := by
  obtain ⟨m, N, hN, hk⟩ := hJ
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨t1, ht1, h1⟩ : ∃ t ∈ W ∩ S, ∀ x ∈ J t, P.mulVec x = 0 → x = 0 := by
    by_contra h'
    exact h fun t ht hh => h' ⟨t, ht, hh⟩
  obtain ⟨g, hg⟩ := (Matrix.toLin' (Matrix.fromRows (N t1) P)).exists_leftInverse_of_injective (by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [Matrix.toLin'_apply, Matrix.fromRows_mulVec] at hx
    exact h1 x ((hk t1 ht1 x).2 (funext fun i => congrFun hx (Sum.inl i))) (funext fun i => congrFun hx (Sum.inr i)))
  set L := LinearMap.toMatrix' g with hL
  set B : C → Matrix n n C := fun t => L * Matrix.fromRows (N t) P with hB
  have hB1 : B t1 = 1 := by
    have := congrArg LinearMap.toMatrix' hg
    simpa [LinearMap.toMatrix'_comp] using this
  have hA : ∀ i j, IsBoundedApproximableOn (fun t => B t i j) (W ∩ S) := by
    intro i j
    simp only [hB, Matrix.mul_apply]
    refine an_finset_sum hm _ _ fun k => (hm _ _ (an_const_fun _ _) ?_).2
    rcases k with k | k
    · exact hN k j
    · exact an_const_fun _ _
  have hb := an_matrix_det hm B hA
  have hne : ∃ t ∈ W ∩ S, (B t).det ≠ 0 := ⟨t1, ht1, by simp [hB1]⟩
  have hBx : ∀ t ∈ W ∩ S, ∀ x ∈ J t, (B t).mulVec x = L.mulVec (Sum.elim 0 (P.mulVec x)) := by
    intro t ht x hx
    rw [hB, ← Matrix.mulVec_mulVec, Matrix.fromRows_mulVec, (hk t ht x).1 hx]
  have hT : ∀ t ∈ W ∩ S, (B t).det ≠ 0 → ∀ x ∈ J t, P.mulVec x = 0 → x = 0 := by
    intro t ht hd x hx h0
    refine Matrix.eq_zero_of_mulVec_eq_zero hd ?_
    rw [hBx t ht x hx, h0]; simp
  obtain ⟨Z0, hZ0, -⟩ := hid _ _ hb hb hne
  have hq : ∀ q : ι × n, IsBoundedApproximableOn (fun t => ((B t).updateCol q.2 (L.mulVec (Sum.elim 0 (e q.1)))).det) (W ∩ S) := by
    intro q
    refine an_matrix_det hm _ fun i j => ?_
    simp only [Matrix.updateCol_apply]
    split_ifs
    · exact an_const_fun _ _
    · exact hA i j
  choose Z hZ hZ' using fun q => hid _ _ (hq q) hb hne
  have e0 : ∀ t ∈ W ∩ (S \ (Z0 ∪ Finset.univ.biUnion Z : Finset C)), (B t).det ≠ 0 := fun t ht =>
    hZ0 t ⟨ht.1, ht.2.1, fun hz => ht.2.2 (by simp [Finset.mem_coe.1 hz])⟩
  refine ⟨Z0 ∪ Finset.univ.biUnion Z, fun t ht => hT t ⟨ht.1, ht.2.1⟩ (e0 t ht), fun q => ?_⟩
  refine isRationallyApproximableOn_mono_congr (hZ' q) (fun t ht => ⟨ht.1, ht.2.1, fun hz => ht.2.2 ?_⟩) fun t ht => ?_
  · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨q, Finset.mem_univ _, hz⟩))
  · obtain ⟨h2, h3⟩ := hv t ht.2.1 (hT t ⟨ht.1, ht.2.1⟩ (e0 t ht)) q.1
    have h4 := hBx t ⟨ht.1, ht.2.1⟩ _ h2
    rw [h3] at h4
    simp only [Pi.div_apply]
    rw [eq_div_iff (e0 t ht), ← Matrix.cramer_apply, ← h4, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [mul_comm]
end ProPGrothendieck.SurfaceActionLimitTower.A
