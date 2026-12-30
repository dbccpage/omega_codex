import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Derivations

open MvPolynomial

noncomputable section

section Frac

variable {F : Type*} [Field F]

theorem coeff_add_mem_subfield {S : Subfield F} {P Q : Polynomial F} (hP : ∀ i, P.coeff i ∈ S)
    (hQ : ∀ i, Q.coeff i ∈ S) : ∀ i, (P + Q).coeff i ∈ S := fun i => by
  rw [Polynomial.coeff_add]; exact add_mem (hP i) (hQ i)

theorem coeff_mul_mem_subfield₃ {S : Subfield F} {P Q : Polynomial F} (hP : ∀ i, P.coeff i ∈ S)
    (hQ : ∀ i, Q.coeff i ∈ S) : ∀ i, (P * Q).coeff i ∈ S := fun i => by
  rw [Polynomial.coeff_mul]; exact sum_mem fun x _ => mul_mem (hP _) (hQ _)

theorem coeff_neg_mem_subfield {S : Subfield F} {P : Polynomial F} (hP : ∀ i, P.coeff i ∈ S) :
    ∀ i, (-P).coeff i ∈ S := fun i => by
  rw [Polynomial.coeff_neg]; exact neg_mem (hP i)

theorem coeff_C_mem_subfield {S : Subfield F} {c : F} (hc : c ∈ S) : ∀ i, (Polynomial.C c).coeff i ∈ S :=
  fun i => by
    rw [Polynomial.coeff_C]; split_ifs
    · exact hc
    · exact zero_mem _

theorem coeff_X_mem_subfield₂ (S : Subfield F) : ∀ i, (Polynomial.X : Polynomial F).coeff i ∈ S := fun i => by
  rw [Polynomial.coeff_X]; split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem coeff_one_mem_subfield (S : Subfield F) : ∀ i, (1 : Polynomial F).coeff i ∈ S := fun i => by
  rw [Polynomial.coeff_one]; split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem eval_mem_subfield_of_coeff_mem (S : Subfield F) {P : Polynomial F} (hP : ∀ i, P.coeff i ∈ S) {θ : F}
    (hθ : θ ∈ S) : P.eval θ ∈ S := by
  rw [Polynomial.eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hθ i)

def polyQuotientSubfield (S : Subfield F) (θ : F) : Subfield F where
  carrier := {x | ∃ P Q : Polynomial F, (∀ i, P.coeff i ∈ S) ∧ (∀ i, Q.coeff i ∈ S) ∧
    Q.eval θ ≠ 0 ∧ x * Q.eval θ = P.eval θ}
  mul_mem' := by
    rintro x y ⟨P, Q, hP, hQ, hQ0, hx⟩ ⟨P', Q', hP', hQ', hQ0', hy⟩
    refine ⟨P * P', Q * Q', coeff_mul_mem_subfield₃ hP hP', coeff_mul_mem_subfield₃ hQ hQ', ?_, ?_⟩
    · rw [Polynomial.eval_mul]; exact mul_ne_zero hQ0 hQ0'
    · rw [Polynomial.eval_mul, Polynomial.eval_mul, ← hx, ← hy]; ring
  one_mem' := ⟨1, 1, coeff_one_mem_subfield S, coeff_one_mem_subfield S, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨P, Q, hP, hQ, hQ0, hx⟩ ⟨P', Q', hP', hQ', hQ0', hy⟩
    refine ⟨P * Q' + P' * Q, Q * Q', coeff_add_mem_subfield (coeff_mul_mem_subfield₃ hP hQ') (coeff_mul_mem_subfield₃ hP' hQ),
      coeff_mul_mem_subfield₃ hQ hQ', ?_, ?_⟩
    · rw [Polynomial.eval_mul]; exact mul_ne_zero hQ0 hQ0'
    · simp only [Polynomial.eval_mul, Polynomial.eval_add]; rw [← hx, ← hy]; ring
  zero_mem' := ⟨0, 1, fun i => by rw [Polynomial.coeff_zero]; exact zero_mem _, coeff_one_mem_subfield S,
    by simp, by simp⟩
  neg_mem' := by
    rintro x ⟨P, Q, hP, hQ, hQ0, hx⟩
    exact ⟨-P, Q, coeff_neg_mem_subfield hP, hQ, hQ0, by rw [Polynomial.eval_neg, ← hx]; ring⟩
  inv_mem' := by
    rintro x ⟨P, Q, hP, hQ, hQ0, hx⟩
    by_cases h0 : x = 0
    · subst h0
      exact ⟨0, 1, fun i => by rw [Polynomial.coeff_zero]; exact zero_mem _, coeff_one_mem_subfield S,
        by simp, by simp⟩
    · refine ⟨Q, P, hQ, hP, ?_, ?_⟩
      · rw [← hx]; exact mul_ne_zero h0 hQ0
      · rw [← hx, inv_mul_cancel_left₀ h0]

theorem mem_polyQuotientSubfield_iff (S : Subfield F) (θ x : F) : x ∈ polyQuotientSubfield S θ ↔
    ∃ P Q : Polynomial F, (∀ i, P.coeff i ∈ S) ∧ (∀ i, Q.coeff i ∈ S) ∧
      Q.eval θ ≠ 0 ∧ x * Q.eval θ = P.eval θ := Iff.rfl

theorem le_fs (S : Subfield F) (θ : F) {x : F} (hx : x ∈ S) : x ∈ polyQuotientSubfield S θ :=
  (mem_polyQuotientSubfield_iff S θ x).2 ⟨Polynomial.C x, 1, coeff_C_mem_subfield hx, coeff_one_mem_subfield S, by simp, by simp⟩

theorem th_mem_fs (S : Subfield F) (θ : F) : θ ∈ polyQuotientSubfield S θ :=
  (mem_polyQuotientSubfield_iff S θ θ).2 ⟨Polynomial.X, 1, coeff_X_mem_subfield₂ S, coeff_one_mem_subfield S, by simp, by simp⟩

end Frac

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}

def omitVarsClosureSubfield (J : Set (Fin (d + 1))) : Subfield (GaussCompletion K d) :=
  ((omitVarsSubfield K d J).map (toGaussCompletion K d)).topologicalClosure

theorem mem_ESub (J : Set (Fin (d + 1))) (x : GaussCompletion K d) :
    x ∈ omitVarsClosureSubfield J ↔ x ∈ omitVarsClosure K d J := by
  rfl

theorem omitVarsClosure_isClosed (J : Set (Fin (d + 1))) : IsClosed (omitVarsClosure K d J) := by
  exact isClosed_closure

theorem omitVarsClosure_anti {J J' : Set (Fin (d + 1))} (h : J ⊆ J') : omitVarsClosure K d J' ⊆ omitVarsClosure K d J := by
  refine closure_mono (Set.image_mono fun x hx => ?_)
  exact Subfield.closure_mono (Set.union_subset_union_right _
    (Set.image_mono (Set.compl_subset_compl.mpr h))) hx

theorem add_mem_omitVarsClosure {J : Set (Fin (d + 1))} {x y : GaussCompletion K d} (hx : x ∈ omitVarsClosure K d J)
    (hy : y ∈ omitVarsClosure K d J) : x + y ∈ omitVarsClosure K d J :=
  (mem_ESub J _).1 (add_mem ((mem_ESub J _).2 hx) ((mem_ESub J _).2 hy))

theorem mul_mem_omitVarsClosure {J : Set (Fin (d + 1))} {x y : GaussCompletion K d} (hx : x ∈ omitVarsClosure K d J)
    (hy : y ∈ omitVarsClosure K d J) : x * y ∈ omitVarsClosure K d J :=
  (mem_ESub J _).1 (mul_mem ((mem_ESub J _).2 hx) ((mem_ESub J _).2 hy))

theorem neg_mem_omitVarsClosure {J : Set (Fin (d + 1))} {x : GaussCompletion K d} (hx : x ∈ omitVarsClosure K d J) :
    -x ∈ omitVarsClosure K d J :=
  (mem_ESub J _).1 (neg_mem ((mem_ESub J _).2 hx))

theorem inv_mem_omitVarsClosure {J : Set (Fin (d + 1))} {x : GaussCompletion K d} (hx : x ∈ omitVarsClosure K d J) :
    x⁻¹ ∈ omitVarsClosure K d J :=
  (mem_ESub J _).1 (inv_mem ((mem_ESub J _).2 hx))

theorem zero_mem_omitVarsClosure (J : Set (Fin (d + 1))) : (0 : GaussCompletion K d) ∈ omitVarsClosure K d J :=
  (mem_ESub J _).1 (zero_mem _)

theorem one_mem_omitVarsClosure (J : Set (Fin (d + 1))) : (1 : GaussCompletion K d) ∈ omitVarsClosure K d J :=
  (mem_ESub J _).1 (one_mem _)

theorem ι_mem_E {J : Set (Fin (d + 1))} {f : MvRationalFunctionField K d} (hf : f ∈ omitVarsSubfield K d J) :
    toGaussCompletion K d f ∈ omitVarsClosure K d J :=
  subset_closure ⟨f, hf, rfl⟩

theorem subfield_eq_top_of_constants_and_vars (S : Subfield (MvRationalFunctionField K d))
    (hc : ∀ c : K, algebraMap K (MvRationalFunctionField K d) c ∈ S)
    (hX : ∀ l, algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) (X l) ∈ S)
    (f : MvRationalFunctionField K d) : f ∈ S := by
  have hp : ∀ p : MvPolynomial (Fin (d + 1)) K, algebraMap _ (MvRationalFunctionField K d) p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h := hc c
      rwa [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d),
        MvPolynomial.algebraMap_eq] at h
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p l hp => rw [map_mul]; exact mul_mem hp (hX l)
  obtain ⟨a, b, hb, h⟩ := exists_mul_algebraMap_eq_of_fractionRing f
  rw [eq_div_of_mul_eq (algebraMap_fractionRing_mvPolynomial_ne_zero hb) h]
  exact div_mem (hp a) (hp b)

theorem omitVarsSubfield_induction (J : Set (Fin (d + 1))) (p : MvRationalFunctionField K d → Prop)
    (hc : ∀ c : K, p (algebraMap K _ c))
    (hX : ∀ l ∉ J, p (algebraMap (MvPolynomial (Fin (d + 1)) K) _ (X l)))
    (one : p 1)
    (add : ∀ x y, x ∈ omitVarsSubfield K d J → y ∈ omitVarsSubfield K d J → p x → p y → p (x + y))
    (neg : ∀ x, x ∈ omitVarsSubfield K d J → p x → p (-x))
    (inv : ∀ x, x ∈ omitVarsSubfield K d J → p x → p x⁻¹)
    (mul : ∀ x y, x ∈ omitVarsSubfield K d J → y ∈ omitVarsSubfield K d J → p x → p y → p (x * y))
    (f : MvRationalFunctionField K d) (hf : f ∈ omitVarsSubfield K d J) : p f :=
  Subfield.closure_induction (p := fun x _ => p x)
    (s := Set.range (algebraMap K (MvRationalFunctionField K d)) ∪
      (fun l => algebraMap _ (MvRationalFunctionField K d) (X l : MvPolynomial (Fin (d + 1)) K)) '' Jᶜ)
    (fun x hx => by
      rcases hx with ⟨c, rfl⟩ | ⟨l, hl, rfl⟩
      · exact hc c
      · exact hX l hl)
    one (fun x y hx hy => add x y hx hy) (fun x hx => neg x hx) (fun x hx => inv x hx)
    (fun x y hx hy => mul x y hx hy) hf

theorem omitVarsClosure_empty : omitVarsClosure K d ∅ = Set.univ := by
  have hs : ∀ f : MvRationalFunctionField K d, f ∈ omitVarsSubfield K d ∅ := subfield_eq_top_of_constants_and_vars _
    (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩))
    (fun l => Subfield.subset_closure (Or.inr ⟨l, by simp, rfl⟩))
  have h : toGaussCompletion K d '' (omitVarsSubfield K d ∅ : Set (MvRationalFunctionField K d)) = Set.range (toGaussCompletion K d) := by
    ext y
    constructor
    · rintro ⟨f, -, rfl⟩; exact ⟨f, rfl⟩
    · rintro ⟨f, rfl⟩; exact ⟨f, hs f, rfl⟩
  unfold omitVarsClosure
  rw [h, denseRange_ι.closure_range]

theorem gaussCompletionConst_mem_E (J : Set (Fin (d + 1))) (c : K) : gaussCompletionConst K d c ∈ omitVarsClosure K d J := by
  exact ι_mem_E (Subfield.subset_closure (Or.inl ⟨c, rfl⟩))

theorem gaussCompletionVar_mem_E (J : Set (Fin (d + 1))) (l : Fin (d + 1)) (hl : l ∉ J) :
    gaussCompletionVar K d l ∈ omitVarsClosure K d J := by
  exact ι_mem_E (Subfield.subset_closure (Or.inr ⟨l, hl, rfl⟩))

theorem completed_partialDeriv_one (j : Fin (d + 1)) : gaussCompletionPderiv K d j 1 = 0 :=
  (completedPartialDerivation (K := K) j).map_one_eq_zero

theorem gaussCompletionPderiv_neg (j : Fin (d + 1)) (x : GaussCompletion K d) : gaussCompletionPderiv K d j (-x) = -gaussCompletionPderiv K d j x :=
  (completedPartialDerivation (K := K) j).map_neg x

theorem gaussCompletionPderiv_inv (j : Fin (d + 1)) (x : GaussCompletion K d) :
    gaussCompletionPderiv K d j x⁻¹ = -(x⁻¹ ^ 2 * gaussCompletionPderiv K d j x) := by
  show completedPartialDerivation (K := K) j x⁻¹ = -(x⁻¹ ^ 2 * completedPartialDerivation (K := K) j x)
  rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]

theorem gaussCompletionPderiv_mem_E (J : Set (Fin (d + 1))) (l : Fin (d + 1)) (x : GaussCompletion K d)
    (hx : x ∈ omitVarsClosure K d J) : gaussCompletionPderiv K d l x ∈ omitVarsClosure K d J := by
  have hcl : IsClosed {y : GaussCompletion K d | gaussCompletionPderiv K d l y ∈ omitVarsClosure K d J} :=
    (omitVarsClosure_isClosed J).preimage (gaussCompletionPderiv_continuous l)
  have hsub : toGaussCompletion K d '' (omitVarsSubfield K d J : Set (MvRationalFunctionField K d)) ⊆
      {y | gaussCompletionPderiv K d l y ∈ omitVarsClosure K d J} := by
    rintro _ ⟨f, hf, rfl⟩
    refine omitVarsSubfield_induction J (fun f => gaussCompletionPderiv K d l (toGaussCompletion K d f) ∈ omitVarsClosure K d J)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ f hf
    · intro c
      show gaussCompletionPderiv K d l (gaussCompletionConst K d c) ∈ omitVarsClosure K d J
      rw [gaussCompletionPderiv_κ]; exact zero_mem_omitVarsClosure J
    · intro i _
      show gaussCompletionPderiv K d l (gaussCompletionVar K d i) ∈ omitVarsClosure K d J
      rw [gaussCompletionPderiv_th]; split_ifs
      · exact one_mem_omitVarsClosure J
      · exact zero_mem_omitVarsClosure J
    · show gaussCompletionPderiv K d l (toGaussCompletion K d 1) ∈ omitVarsClosure K d J
      rw [map_one, completed_partialDeriv_one]; exact zero_mem_omitVarsClosure J
    · intro x y _ _ hx hy
      show gaussCompletionPderiv K d l (toGaussCompletion K d (x + y)) ∈ omitVarsClosure K d J
      rw [map_add, gaussCompletionPderiv_add]; exact add_mem_omitVarsClosure hx hy
    · intro x _ hx
      show gaussCompletionPderiv K d l (toGaussCompletion K d (-x)) ∈ omitVarsClosure K d J
      rw [map_neg, gaussCompletionPderiv_neg]; exact neg_mem_omitVarsClosure hx
    · intro x hxs hx
      show gaussCompletionPderiv K d l (toGaussCompletion K d x⁻¹) ∈ omitVarsClosure K d J
      rw [map_inv₀, gaussCompletionPderiv_inv]
      have hi : (toGaussCompletion K d x)⁻¹ ∈ omitVarsClosure K d J := inv_mem_omitVarsClosure (ι_mem_E hxs)
      have h2 : (toGaussCompletion K d x)⁻¹ ^ 2 ∈ omitVarsClosure K d J := by
        rw [pow_two]; exact mul_mem_omitVarsClosure hi hi
      exact neg_mem_omitVarsClosure (mul_mem_omitVarsClosure h2 hx)
    · intro x y hxs hys hx hy
      show gaussCompletionPderiv K d l (toGaussCompletion K d (x * y)) ∈ omitVarsClosure K d J
      rw [map_mul, gaussCompletionPderiv_mul]
      exact add_mem_omitVarsClosure (mul_mem_omitVarsClosure (ι_mem_E hxs) hy) (mul_mem_omitVarsClosure (ι_mem_E hys) hx)
  exact closure_minimal hsub hcl hx

theorem gaussCompletionPderiv_eq_zero_of_mem_E (J : Set (Fin (d + 1))) (j : Fin (d + 1)) (hj : j ∈ J)
    (x : GaussCompletion K d) (hx : x ∈ omitVarsClosure K d J) : gaussCompletionPderiv K d j x = 0 := by
  have hcl : IsClosed {y : GaussCompletion K d | gaussCompletionPderiv K d j y = 0} :=
    isClosed_eq (gaussCompletionPderiv_continuous j) continuous_const
  have hsub : toGaussCompletion K d '' (omitVarsSubfield K d J : Set (MvRationalFunctionField K d)) ⊆
      {y | gaussCompletionPderiv K d j y = 0} := by
    rintro _ ⟨f, hf, rfl⟩
    refine omitVarsSubfield_induction J (fun f => gaussCompletionPderiv K d j (toGaussCompletion K d f) = 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ f hf
    · intro c
      show gaussCompletionPderiv K d j (gaussCompletionConst K d c) = 0
      exact gaussCompletionPderiv_κ j c
    · intro i hi
      show gaussCompletionPderiv K d j (gaussCompletionVar K d i) = 0
      rw [gaussCompletionPderiv_th, if_neg]
      rintro rfl
      exact hi hj
    · show gaussCompletionPderiv K d j (toGaussCompletion K d 1) = 0
      rw [map_one, completed_partialDeriv_one]
    · intro x y _ _ hx hy
      show gaussCompletionPderiv K d j (toGaussCompletion K d (x + y)) = 0
      rw [map_add, gaussCompletionPderiv_add, hx, hy, add_zero]
    · intro x _ hx
      show gaussCompletionPderiv K d j (toGaussCompletion K d (-x)) = 0
      rw [map_neg, gaussCompletionPderiv_neg, hx, neg_zero]
    · intro x _ hx
      show gaussCompletionPderiv K d j (toGaussCompletion K d x⁻¹) = 0
      rw [map_inv₀, gaussCompletionPderiv_inv, hx, mul_zero, neg_zero]
    · intro x y _ _ hx hy
      show gaussCompletionPderiv K d j (toGaussCompletion K d (x * y)) = 0
      rw [map_mul, gaussCompletionPderiv_mul, hx, hy, mul_zero, mul_zero, add_zero]
  exact closure_minimal hsub hcl hx

def adjoinOmittedVarField (a : Fin (d + 1)) : Subfield (GaussCompletion K d) :=
  Subfield.closure (omitVarsClosure K d {a} ∪ {gaussCompletionVar K d a})

theorem rationalFunction_mem_adjoinOmittedVarField (a : Fin (d + 1)) (r : MvRationalFunctionField K d) : toGaussCompletion K d r ∈ adjoinOmittedVarField a := by
  have hE : ∀ y, y ∈ omitVarsClosure K d {a} → y ∈ adjoinOmittedVarField (K := K) a :=
    fun y hy => Subfield.subset_closure (Or.inl hy)
  have hth : gaussCompletionVar K d a ∈ adjoinOmittedVarField (K := K) a := Subfield.subset_closure (Or.inr rfl)
  refine subfield_eq_top_of_constants_and_vars ((adjoinOmittedVarField a).comap (toGaussCompletion K d)) (fun c => hE _ (gaussCompletionConst_mem_E {a} c))
    (fun l => ?_) r
  by_cases hl : l = a
  · subst hl; exact hth
  · exact hE _ (gaussCompletionVar_mem_E {a} l hl)

theorem mem_adjoinOmittedVarField_iff (a : Fin (d + 1)) (x : GaussCompletion K d) :
    x ∈ adjoinOmittedVarField a ↔ ∃ P Q : Polynomial (GaussCompletion K d),
      (∀ i, P.coeff i ∈ omitVarsClosure K d {a}) ∧ (∀ i, Q.coeff i ∈ omitVarsClosure K d {a}) ∧
      Q.eval (gaussCompletionVar K d a) ≠ 0 ∧ x * Q.eval (gaussCompletionVar K d a) = P.eval (gaussCompletionVar K d a) := by
  constructor
  · intro hx
    have hle : adjoinOmittedVarField (K := K) a ≤ polyQuotientSubfield (omitVarsClosureSubfield {a}) (gaussCompletionVar K d a) := by
      refine Subfield.closure_le.mpr (Set.union_subset (fun y hy => ?_) ?_)
      · exact le_fs _ _ ((mem_ESub {a} y).2 hy)
      · exact Set.singleton_subset_iff.mpr (th_mem_fs _ _)
    obtain ⟨P, Q, hP, hQ, hQ0, h⟩ := (mem_polyQuotientSubfield_iff _ _ x).1 (hle hx)
    exact ⟨P, Q, fun i => (mem_ESub {a} _).1 (hP i), fun i => (mem_ESub {a} _).1 (hQ i),
      hQ0, h⟩
  · rintro ⟨P, Q, hP, hQ, hQ0, h⟩
    have hE : ∀ y, y ∈ omitVarsClosure K d {a} → y ∈ adjoinOmittedVarField (K := K) a :=
      fun y hy => Subfield.subset_closure (Or.inl hy)
    have hth : gaussCompletionVar K d a ∈ adjoinOmittedVarField (K := K) a := Subfield.subset_closure (Or.inr rfl)
    rw [eq_div_of_mul_eq hQ0 h]
    exact div_mem (eval_mem_subfield_of_coeff_mem _ (fun i => hE _ (hP i)) hth)
      (eval_mem_subfield_of_coeff_mem _ (fun i => hE _ (hQ i)) hth)

end
