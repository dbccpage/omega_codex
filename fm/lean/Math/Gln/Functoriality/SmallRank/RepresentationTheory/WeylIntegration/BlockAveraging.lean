import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.GradedRingOfWords
section
open Filter Topology MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace BlockWeylAveraging
variable {r : ℕ} {n : Fin r → ℕ}

abbrev X (n : Fin r → ℕ) := ∀ i, Fin (n i) → Circle
abbrev μ : Measure UnitAddCircle := AddCircle.haarAddCircle

def ac (t : UnitAddCircle) : Circle := AddCircle.toCircle t

lemma continuous_ac : Continuous ac := AddCircle.continuous_toCircle

lemma ac_add (a b : UnitAddCircle) : ac (a + b) = ac a * ac b := AddCircle.toCircle_add a b

lemma ac_surj : Function.Surjective ac := fun c =>
  ⟨(AddCircle.homeomorphCircle one_ne_zero).symm c, by
    have := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).apply_symm_apply c
    rwa [AddCircle.homeomorphCircle_apply] at this⟩

def act (i : Fin r) (s : Perm (Fin (n i))) (t : UnitAddCircle) (x : X n) : X n :=
  Function.update x i fun j => ac t * x i (s j)

lemma continuous_act (i : Fin r) (s : Perm (Fin (n i))) :
    Continuous fun p : X n × UnitAddCircle => act i s p.2 p.1 := by
  unfold act
  refine Continuous.update continuous_fst i (continuous_pi fun j => ?_)
  exact (continuous_ac.comp continuous_snd).mul
    ((continuous_apply (s j)).comp ((continuous_apply i).comp continuous_fst))

def BlockAverage₂ (i : Fin r) (Ψ : X n → ℂ) (x : X n) : ℂ :=
  ((n i).factorial : ℂ)⁻¹ * ∑ s : Perm (Fin (n i)), ∫ t, Ψ (act i s t x) ∂μ

lemma int_act {Ψ : X n → ℂ} (h : Continuous Ψ) (i : Fin r) (s : Perm (Fin (n i))) (x : X n) :
    Integrable (fun t => Ψ (act i s t x)) μ := by
  have c : Continuous fun t => Ψ (act i s t x) :=
    h.comp ((continuous_act i s).comp (Continuous.prodMk_right x))
  exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma blockAverage_add {Ψ Ψ' : X n → ℂ} (h : Continuous Ψ) (h' : Continuous Ψ') (i : Fin r) (x : X n) :
    BlockAverage₂ i (fun y => Ψ y + Ψ' y) x = BlockAverage₂ i Ψ x + BlockAverage₂ i Ψ' x := by
  unfold BlockAverage₂
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun s _ => integral_add (int_act h i s x) (int_act h' i s x)

lemma blockAverage_const_mul (c : ℂ) (Ψ : X n → ℂ) (i : Fin r) (x : X n) :
    BlockAverage₂ i (fun y => c * Ψ y) x = c * BlockAverage₂ i Ψ x := by
  unfold BlockAverage₂
  simp only [integral_const_mul, ← Finset.mul_sum]
  ring

lemma continuous_blockAverage {Ψ : X n → ℂ} (h : Continuous Ψ) (i : Fin r) : Continuous (BlockAverage₂ i Ψ) := by
  unfold BlockAverage₂
  refine continuous_const.mul (continuous_finsetSum _ fun s _ => ?_)
  have := continuous_parametric_integral_of_continuous (μ := μ) (s := Set.univ)
    (f := fun x t => Ψ (act i s t x)) (h.comp (continuous_act i s)) isCompact_univ
  simpa using this

lemma fac_ne (m : ℕ) : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero

lemma blockAverage_eq_self_of_isClassM {Φ : X n → ℂ} (h : IsProductClassFunction Φ) (i : Fin r) (x : X n) : BlockAverage₂ i Φ x = Φ x := by
  have e : ∀ s t, Φ (act i s t x) = Φ x := by
    intro s t
    have h1 := h.2.2 (Function.update (fun _ => 1) i (ac t))
      (fun k => x k ∘ (Function.update (fun k => (1 : Perm (Fin (n k)))) i s k))
    have h2 := h.2.1 (Function.update (fun k => (1 : Perm (Fin (n k)))) i s) x
    rw [← h2, ← h1]
    congr 1
    funext k j
    by_cases hk : k = i
    · subst hk
      simp [act]
    · simp [act, Function.update_of_ne hk]
  unfold BlockAverage₂
  simp only [e]
  simp only [integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (fac_ne _), one_mul]

lemma norm_blockAverage_le {Ψ : X n → ℂ} {B : ℝ} (h : ∀ y, ‖Ψ y‖ ≤ B) (i : Fin r) (x : X n) :
    ‖BlockAverage₂ i Ψ x‖ ≤ B := by
  unfold BlockAverage₂
  have h1 : ∀ s : Perm (Fin (n i)), ‖∫ t, Ψ (act i s t x) ∂μ‖ ≤ B := by
    intro s
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun t => Ψ (act i s t x)) (C := B)
      (ae_of_all _ fun t => h _)
    simpa using this
  have h2 : ‖∑ s : Perm (Fin (n i)), ∫ t, Ψ (act i s t x) ∂μ‖ ≤ ((n i).factorial : ℝ) * B := by
    calc _ ≤ ∑ s : Perm (Fin (n i)), ‖∫ t, Ψ (act i s t x) ∂μ‖ := norm_sum_le _ _
      _ ≤ ∑ _s : Perm (Fin (n i)), B := Finset.sum_le_sum fun s _ => h1 s
      _ = _ := by simp [Fintype.card_perm]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have p : (0 : ℝ) < (n i).factorial := by exact_mod_cast (n i).factorial_pos
  rw [inv_mul_le_iff₀ p]
  exact h2

def BlockAverage {m : ℕ} (f : (Fin m → Circle) → ℂ) (y : Fin m → Circle) : ℂ :=
  (m.factorial : ℂ)⁻¹ * ∑ s : Perm (Fin m), ∫ t, f (fun j => ac t * y (s j)) ∂μ

lemma continuous_blockAverage₂ {m : ℕ} {f : (Fin m → Circle) → ℂ} (h : Continuous f) : Continuous (BlockAverage f) := by
  unfold BlockAverage
  refine continuous_const.mul (continuous_finsetSum _ fun s _ => ?_)
  have c : Continuous (Function.uncurry fun (y : Fin m → Circle) t => f (fun j => ac t * y (s j))) :=
    h.comp (continuous_pi fun j => (continuous_ac.comp continuous_snd).mul
      ((continuous_apply (s j)).comp continuous_fst))
  have := continuous_parametric_integral_of_continuous (μ := μ) (s := Set.univ) c isCompact_univ
  simpa using this

lemma isClass_average {m : ℕ} {f : (Fin m → Circle) → ℂ} (h : Continuous f) : IsClass (BlockAverage f) := by
  refine ⟨continuous_blockAverage₂ h, fun u x => ?_, fun c x => ?_⟩
  · unfold BlockAverage
    congr 1
    exact (Equiv.sum_comp (Equiv.mulLeft u) fun s : Perm (Fin m) =>
      ∫ t, f (fun j => ac t * x (s j)) ∂μ)
  · obtain ⟨a, rfl⟩ := ac_surj c
    unfold BlockAverage
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    have := integral_add_left_eq_self (μ := μ) (fun t => f (fun j => ac t * x (s j))) a
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [ac_add]
    congr 1
    funext j
    rw [mul_left_comm, mul_assoc]

lemma prod_split (i : Fin r) (f : ∀ k, (Fin (n k) → Circle) → ℂ) (x : X n) (y : Fin (n i) → Circle) :
    ∏ k, f k (Function.update x i y k) = (∏ k ∈ Finset.univ.erase i, f k (x k)) * f i y := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

lemma prod_update_apply₂ (i : Fin r) (f : ∀ k, (Fin (n k) → Circle) → ℂ) (g : (Fin (n i) → Circle) → ℂ) (x : X n) :
    ∏ k, (Function.update f i g) k (x k) = (∏ k ∈ Finset.univ.erase i, f k (x k)) * g (x i) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

lemma blockAverage_prod (i : Fin r) (f : ∀ k, (Fin (n k) → Circle) → ℂ) (x : X n) :
    BlockAverage₂ i (fun x => ∏ k, f k (x k)) x = ∏ k, (Function.update f i (BlockAverage (f i))) k (x k) := by
  rw [prod_update_apply₂]
  unfold BlockAverage₂ BlockAverage act
  simp only [prod_split, integral_const_mul, ← Finset.mul_sum]
  ring

end BlockWeylAveraging
end SchurFunctorLifts
end
end
section
open Filter Topology MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace BlockWeylAveraging
variable {r : ℕ} {n : Fin r → ℕ}

def ProductFunctionMonoid (n : Fin r → ℕ) : Submonoid C(X n, ℂ) where
  carrier := {g | ∃ f : ∀ i, C(Fin (n i) → Circle, ℂ), ∀ x, g x = ∏ i, f i (x i)}
  one_mem' := ⟨fun _ => 1, fun x => by simp⟩
  mul_mem' := by
    rintro a b ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨fun i => f i * g i, fun x => by simp [hf, hg, Finset.prod_mul_distrib]⟩

def ProductFunctionAlgebra (n : Fin r → ℕ) : StarSubalgebra ℂ C(X n, ℂ) :=
  { Algebra.adjoin ℂ (ProductFunctionMonoid n : Set C(X n, ℂ)) with
    star_mem' := by
      intro a ha
      refine Algebra.adjoin_induction (p := fun a _ => star a ∈ Algebra.adjoin ℂ (ProductFunctionMonoid n : Set C(X n, ℂ)))
        ?_ ?_ ?_ ?_ ha
      · rintro g ⟨f, hf⟩
        refine Algebra.subset_adjoin ⟨fun i => star (f i), fun x => ?_⟩
        simp [hf]
      · intro c
        rw [← algebraMap_star_comm]
        exact Subalgebra.algebraMap_mem _ _
      · intro a b _ _ h1 h2
        rw [star_add]
        exact add_mem h1 h2
      · intro a b _ _ h1 h2
        rw [star_mul']
        exact mul_mem h1 h2 }

lemma sep : (ProductFunctionAlgebra n).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
  let co : C(Fin (n i) → Circle, ℂ) := ⟨fun y => (y j : ℂ), WeylCriterionOneBlock.cc.comp (continuous_apply j)⟩
  let g : C(X n, ℂ) := ⟨fun x => (x i j : ℂ),
    WeylCriterionOneBlock.cc.comp ((continuous_apply j).comp (continuous_apply i))⟩
  have hg : g ∈ ProductFunctionMonoid n := by
    refine ⟨Function.update (fun _ => 1) i co, fun x => ?_⟩
    rw [Finset.prod_eq_single i]
    · simp [g, co]
    · intro k _ hk
      simp [Function.update_of_ne hk]
    · simp
  refine ⟨g, ⟨g, Algebra.subset_adjoin hg, rfl⟩, ?_⟩
  intro h
  exact hj (Circle.ext h)

def P (n : Fin r → ℕ) (s : Finset (Fin r)) : Set (X n → ℂ) :=
  {Ψ | ∃ f : ∀ i, (Fin (n i) → Circle) → ℂ, (∀ i, Continuous (f i)) ∧ (∀ i ∈ s, IsClass (f i)) ∧
    Ψ = fun x => ∏ i, f i (x i)}

def S (n : Fin r → ℕ) (s : Finset (Fin r)) : Submodule ℂ (X n → ℂ) := Submodule.span ℂ (P n s)

lemma cont_prod {f : ∀ i, (Fin (n i) → Circle) → ℂ} (h : ∀ i, Continuous (f i)) :
    Continuous fun x : X n => ∏ i, f i (x i) :=
  continuous_finsetProd _ fun i _ => (h i).comp (continuous_apply i)

lemma mem_S0 (g : C(X n, ℂ)) (h : g ∈ Algebra.adjoin ℂ (ProductFunctionMonoid n : Set C(X n, ℂ))) : ⇑g ∈ S n ∅ := by
  have h' : g ∈ Submodule.span ℂ ((ProductFunctionMonoid n : Submonoid _) : Set C(X n, ℂ)) := by
    have := Algebra.adjoin_eq_span (R := ℂ) (s := (ProductFunctionMonoid n : Set C(X n, ℂ)))
    rw [Submonoid.closure_eq] at this
    rw [← this]
    exact h
  clear h
  induction h' using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f, hf⟩ := ha
    exact Submodule.subset_span ⟨fun i => f i, fun i => (f i).continuous, by simp, funext hf⟩
  | zero => exact zero_mem _
  | add a b _ _ h1 h2 => exact add_mem h1 h2
  | smul c a _ h1 => exact Submodule.smul_mem _ c h1

lemma stoneWeierstrass_sums_of_products (Ψ : C(X n, ℂ)) {ε : ℝ} (hε : 0 < ε) : ∃ g ∈ S n ∅, ∀ x, ‖Ψ x - g x‖ ≤ ε := by
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (ProductFunctionAlgebra n) sep
  have m : Ψ ∈ closure ((ProductFunctionAlgebra n : StarSubalgebra ℂ C(X n, ℂ)) : Set C(X n, ℂ)) := by
    have : Ψ ∈ (ProductFunctionAlgebra n).topologicalClosure := by rw [h]; trivial
    exact this
  obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 m ε hε
  refine ⟨⇑b, mem_S0 b hb, fun x => ?_⟩
  have := ContinuousMap.dist_apply_le_dist (f := Ψ) (g := b) x
  rw [dist_eq_norm] at this
  exact this.trans hd.le

lemma S_cont {s : Finset (Fin r)} {Ψ : X n → ℂ} (h : Ψ ∈ S n s) : Continuous Ψ := by
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f, cf, _, rfl⟩ := ha
    exact cont_prod cf
  | zero => exact continuous_const
  | add a b _ _ h1 h2 => exact h1.add h2
  | smul c a _ h1 => exact continuous_const.mul h1

lemma blockAverage_mem_S_insert {s : Finset (Fin r)} (i : Fin r) {Ψ : X n → ℂ} (h : Ψ ∈ S n s) : BlockAverage₂ i Ψ ∈ S n (insert i s) := by
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f, cf, hf, rfl⟩ := ha
    refine Submodule.subset_span ⟨Function.update f i (BlockAverage (f i)), fun k => ?_, fun k hk => ?_,
      funext fun x => blockAverage_prod i f x⟩
    · by_cases e : k = i
      · subst e
        simpa using continuous_blockAverage₂ (cf k)
      · simpa [Function.update_of_ne e] using cf k
    · by_cases e : k = i
      · subst e
        simpa using isClass_average (cf k)
      · rw [Function.update_of_ne e]
        exact hf k ((Finset.mem_insert.1 hk).resolve_left e)
  | zero =>
    have : BlockAverage₂ i (0 : X n → ℂ) = 0 := by
      funext x
      simp [BlockAverage₂]
    rw [this]
    exact zero_mem _
  | add a b ha hb h1 h2 =>
    have : BlockAverage₂ i (a + b) = BlockAverage₂ i a + BlockAverage₂ i b := funext fun x => blockAverage_add (S_cont ha) (S_cont hb) i x
    rw [this]
    exact add_mem h1 h2
  | smul c a _ h1 =>
    have : BlockAverage₂ i (c • a) = c • BlockAverage₂ i a := funext fun x => blockAverage_const_mul c a i x
    rw [this]
    exact Submodule.smul_mem _ c h1

theorem approx (s : Finset (Fin r)) {Φ : X n → ℂ} (hΦ : IsProductClassFunction Φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ ∈ S n s, ∀ x, ‖Φ x - Ψ x‖ ≤ ε := by
  induction s using Finset.induction_on with
  | empty => exact stoneWeierstrass_sums_of_products ⟨Φ, hΦ.1⟩ hε
  | insert a s _ ih =>
    obtain ⟨Ψ, hm, hb⟩ := ih
    refine ⟨BlockAverage₂ a Ψ, blockAverage_mem_S_insert a hm, fun x => ?_⟩
    have c : Continuous fun y => Φ y - Ψ y := hΦ.1.sub (S_cont hm)
    have e := blockAverage_add c (S_cont hm) a x
    simp only [sub_add_cancel] at e
    have e' : BlockAverage₂ a Φ x = Φ x := blockAverage_eq_self_of_isClassM hΦ a x
    rw [e'] at e
    rw [e, add_sub_cancel_right]
    exact norm_blockAverage_le hb a x

end BlockWeylAveraging
end SchurFunctorLifts
end
end
