import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix FreeAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {K I : Type} [CommRing K] (δ : I → FreeAlgebra K I)
def ndL : FreeAlgebra K I →ₐ[K] DualNumber (FreeAlgebra K I) :=
  FreeAlgebra.lift K (A := DualNumber (FreeAlgebra K I)) fun k => TrivSqZeroExt.inl (ι K k) + TrivSqZeroExt.inr (δ k)
theorem fst_trivSqZeroExt_lift_eq_self (t : FreeAlgebra K I) : TrivSqZeroExt.fst (ndL δ t) = t := by
  induction t using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; simp [Algebra.algebraMap_eq_smul_one]
  | grade1 x => simp [ndL]
  | mul a b ha hb => rw [map_mul, TrivSqZeroExt.fst_mul, ha, hb]
  | add a b ha hb => rw [map_add, TrivSqZeroExt.fst_add, ha, hb]
def generatorDerivation : FreeAlgebra K I →ₗ[K] FreeAlgebra K I where
  toFun t := TrivSqZeroExt.snd (ndL δ t)
  map_add' a b := by simp only [map_add, TrivSqZeroExt.snd_add]
  map_smul' c a := by simp only [map_smul, TrivSqZeroExt.snd_smul, RingHom.id_apply]
theorem generatorDerivation_eq_snd (t : FreeAlgebra K I) : generatorDerivation δ t = TrivSqZeroExt.snd (ndL δ t) := rfl
theorem generatorDerivation_generator (k : I) : generatorDerivation δ (ι K k) = δ k := by simp [generatorDerivation_eq_snd, ndL]
theorem generatorDerivation_one : generatorDerivation δ 1 = 0 := by simp [generatorDerivation_eq_snd]
theorem generatorDerivation_mul (a b : FreeAlgebra K I) : generatorDerivation δ (a * b) = a * generatorDerivation δ b + generatorDerivation δ a * b := by
  simp only [generatorDerivation_eq_snd, map_mul, DualNumber.snd_mul, fst_trivSqZeroExt_lift_eq_self]
theorem generatorDerivation_mul_of_eigen {a b : FreeAlgebra K I} {x y : K} (ha : generatorDerivation δ a = x • a) (hb : generatorDerivation δ b = y • b) : generatorDerivation δ (a * b) = (x + y) • (a * b) := by
  rw [generatorDerivation_mul, ha, hb, mul_smul_comm, smul_mul_assoc, add_smul, add_comm]
theorem eig_lie {a b : FreeAlgebra K I} {x y : K} (ha : generatorDerivation δ a = x • a) (hb : generatorDerivation δ b = y • b) : generatorDerivation δ ⁅a, b⁆ = (x + y) • ⁅a, b⁆ := by
  rw [Ring.lie_def, map_sub, generatorDerivation_mul_of_eigen δ ha hb, generatorDerivation_mul_of_eigen δ hb ha, add_comm y, smul_sub]
theorem eig_ad {a b : FreeAlgebra K I} (ha : generatorDerivation δ a = a) (hb : generatorDerivation δ b = 0) (n : ℕ) : generatorDerivation δ ((fun t => ⁅a, t⁆)^[n] b) = (n : K) • (fun t => ⁅a, t⁆)^[n] b := by
  induction n with
  | zero => simpa using hb
  | succ n ih => rw [Function.iterate_succ_apply', eig_lie δ (x := 1) (by simpa using ha) ih, add_comm, Nat.cast_succ]
end
theorem exists_mem_span_weight_sub_mem {K V J : Type} [Field K] [AddCommGroup V] [Module K V] (W : V →ₗ[K] V) (N : Submodule K V) (hN : ∀ x ∈ N, W x ∈ N) (e : J → V) (wt : J → K)
    (he : ∀ j, W (e j) = wt j • e j) (w : K) (s : Finset K) : ∀ x ∈ Submodule.span K (e '' {j | wt j = w ∨ wt j ∈ s}), W x - w • x ∈ N →
      ∃ y ∈ Submodule.span K (e '' {j | wt j = w}), x - y ∈ N := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x hx _; exact ⟨x, by simpa using hx, by simp⟩
  | insert u s _ ih =>
    intro x hx h
    by_cases hu : u = w
    · refine ih x (Submodule.span_mono (Set.image_mono fun j hj => ?_) hx) h
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, hu] at hj ⊢; tauto
    have h0 : w - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
    have h1 : W x - u • x ∈ Submodule.span K (e '' {j | wt j = w ∨ wt j ∈ s}) := by
      clear h
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, hj, rfl⟩ := hx
        rw [he, ← sub_smul]
        by_cases hj' : wt j = u
        · simp [hj']
        · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_, rfl⟩)
          simp only [Set.mem_ofPred_eq, Finset.mem_insert] at hj ⊢; tauto
      | zero => simp
      | add a b _ _ ha hb => convert Submodule.add_mem _ ha hb using 1; rw [map_add]; module
      | smul c a _ ha => convert Submodule.smul_mem _ c ha using 1; rw [map_smul]; module
    obtain ⟨y, hy, h2⟩ := ih _ h1 (by
      convert N.sub_mem (hN _ h) (N.smul_mem u h) using 1
      simp only [map_sub, map_smul]; module)
    refine ⟨(w - u)⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩
    convert N.smul_mem (w - u)⁻¹ (N.sub_mem h2 h) using 1
    have : W x - u • x - y - (W x - w • x) = (w - u) • x - y := by module
    rw [this, smul_sub, smul_smul, inv_mul_cancel₀ h0, one_smul]
section
variable {K I : Type} [Field K] [DecidableEq I] (a b : I)
def ndc (i : I) : K := if i = a then 1 else if i = b then -1 else 0
def lengthSubWeight (l : List I) : ℕ := (l.map fun i => if i = a then 0 else if i = b then 2 else 1).sum
theorem generatorDerivation_word (l : List I) : generatorDerivation (fun i => ndc (K := K) a b i • ι K i) (l.map (ι K)).prod = ((l.length : K) - lengthSubWeight a b l) • (l.map (ι K)).prod := by
  induction l with
  | nil => simp [generatorDerivation_one, lengthSubWeight]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, generatorDerivation_mul_of_eigen _ (generatorDerivation_generator _ x) ih]
    congr 1
    simp only [ndc, lengthSubWeight, List.map_cons, List.sum_cons, List.length_cons]
    split_ifs <;> push_cast <;> ring
theorem list_prod_map_eq_pow_mul_cases {A : Type} [Monoid A] (y : I → A) (l : List I) : (lengthSubWeight a b l = 0 → (l.map y).prod = y a ^ l.length) ∧
    (lengthSubWeight a b l = 1 → ∃ i j u, u ≠ a ∧ u ≠ b ∧ (l.map y).prod = y a ^ i * y u * y a ^ j) ∧
    (lengthSubWeight a b l = 2 → (∃ i j, i + j + 1 = l.length ∧ (l.map y).prod = y a ^ i * y b * y a ^ j) ∨
      ∃ i j k u v, (u ≠ a ∧ u ≠ b) ∧ (v ≠ a ∧ v ≠ b) ∧ (l.map y).prod = y a ^ i * y u * y a ^ j * y v * y a ^ k) := by
  induction l with
  | nil => simp [lengthSubWeight]
  | cons x l ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e : lengthSubWeight a b (x :: l) = (if x = a then 0 else if x = b then 2 else 1) + lengthSubWeight a b l := by simp [lengthSubWeight]
    rw [e, List.map_cons, List.prod_cons, List.length_cons]
    split_ifs with ha hb
    · subst ha
      rw [zero_add]
      refine ⟨fun h => by rw [h0 h, pow_succ'], fun h => ?_, fun h => ?_⟩
      · obtain ⟨i, j, u, p1, p2, p3⟩ := h1 h
        exact ⟨i + 1, j, u, p1, p2, by simp only [p3, pow_succ', mul_assoc]⟩
      · rcases h2 h with ⟨i, j, p1, p3⟩ | ⟨i, j, k, u, v, p1, p2, p3⟩
        · exact Or.inl ⟨i + 1, j, by omega, by simp only [p3, pow_succ', mul_assoc]⟩
        · exact Or.inr ⟨i + 1, j, k, u, v, p1, p2, by simp only [p3, pow_succ', mul_assoc]⟩
    · subst hb
      exact ⟨by omega, by omega, fun h => Or.inl ⟨0, l.length, by omega, by rw [h0 (by omega)]; simp⟩⟩
    · refine ⟨by omega, fun h => ⟨0, l.length, x, ha, hb, by rw [h0 (by omega)]; simp⟩, fun h => ?_⟩
      obtain ⟨i, j, u, p1, p2, p3⟩ := h1 (by omega)
      exact Or.inr ⟨0, i, j, x, u, ⟨ha, hb⟩, ⟨p1, p2⟩, by simp [p3, mul_assoc]⟩
omit [DecidableEq I] in
theorem span_range_pow_eq_span_words (n : ℕ) : Submodule.span K (Set.range (ι K : I → FreeAlgebra K I)) ^ n = Submodule.span K (Set.range fun f : Fin n → I => ((List.ofFn f).map (ι K)).prod) := by
  rw [Submodule.span_pow]
  congr 1
  ext t
  rw [Set.mem_pow]
  constructor
  · rintro ⟨f, rfl⟩
    choose g hg using fun i => (f i).2
    exact ⟨g, by simp only [List.map_ofFn, Function.comp_def, hg]⟩
  · rintro ⟨f, rfl⟩
    exact ⟨fun i => ⟨_, f i, rfl⟩, by simp only [List.map_ofFn, Function.comp_def]⟩
omit [DecidableEq I] in
theorem lie_mem_submodule_pow_add {S : Submodule K (FreeAlgebra K I)} {i j : ℕ} {x y : FreeAlgebra K I} (hx : x ∈ S ^ i) (hy : y ∈ S ^ j) : ⁅x, y⁆ ∈ S ^ (i + j) := by
  rw [Ring.lie_def]
  refine sub_mem ?_ ?_
  · rw [pow_add]; exact Submodule.mul_mem_mul hx hy
  · rw [add_comm, pow_add]; exact Submodule.mul_mem_mul hy hx
omit [DecidableEq I] in
theorem iterate_lie_mem_submodule_pow_succ {S : Submodule K (FreeAlgebra K I)} {x y : FreeAlgebra K I} (hx : x ∈ S) (hy : y ∈ S) (n : ℕ) : (fun t => ⁅x, t⁆)^[n] y ∈ S ^ (n + 1) := by
  induction n with
  | zero => simpa using hy
  | succ n ih => rw [Function.iterate_succ_apply', add_comm (n + 1)]; exact lie_mem_submodule_pow_add (by simpa using hx) ih
omit [DecidableEq I] in
theorem exists_lie_eq_iterate_lie_sub (U : Submodule K (FreeAlgebra K I)) (x u v : FreeAlgebra K I) (m : ℕ) (h : ∀ i j, i + j + 1 = m → ⁅(fun t => ⁅x, t⁆)^[i] u, (fun t => ⁅x, t⁆)^[j] v⁆ ∈ U) :
    ∀ i j, i + j = m → ∃ D ∈ U, ⁅x, D⁆ = ⁅(fun t => ⁅x, t⁆)^[i] u, (fun t => ⁅x, t⁆)^[j] v⁆ - (-1 : K) ^ i • ⁅u, (fun t => ⁅x, t⁆)^[m] v⁆ := by
  intro i
  induction i with
  | zero => intro j hj; obtain rfl : j = m := by omega
            exact ⟨0, U.zero_mem, by simp⟩
  | succ i ih =>
    intro j hj
    obtain ⟨D, hD, e⟩ := ih (j + 1) (by omega)
    refine ⟨_ - D, U.sub_mem (h i j (by omega)) hD, ?_⟩
    rw [lie_sub, e, leibniz_lie, Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
    module
end
end ProPGrothendieck.SurfaceGroupOuterActions.A
