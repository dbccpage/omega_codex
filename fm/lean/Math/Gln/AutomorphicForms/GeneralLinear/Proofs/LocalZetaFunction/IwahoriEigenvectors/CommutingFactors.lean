import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TruncatedZetaOperators

open Polynomial

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector

theorem kill {R : Type} [Ring R] (z : R) (L : List R) (hc : ∀ a ∈ L, Commute z a) (a : R) (ha : a ∈ L) (h : z * a = 0) : z * L.prod = 0 := by
  induction L with
  | nil => simp at ha
  | cons b t ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rw [← mul_assoc, h, zero_mul]
    · rw [← mul_assoc, (hc b (by simp)).eq, mul_assoc, ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) ha', mul_zero]

variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem aeval_res (T : Module.End ℂ W) (V : Submodule ℂ W) (h : ∀ x ∈ V, T x ∈ V) (p : ℂ[X]) (x : V) :
    aeval T p (x : W) = ((aeval (T.restrict h) p x : V) : W) := by
  induction p using Polynomial.induction_on' generalizing x with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, Submodule.coe_smul]
    congr 1
    induction n generalizing x with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl

theorem prod_res {n : ℕ} (A : Fin n → Module.End ℂ W) (V : Submodule ℂ W) (A' : Fin n → Module.End ℂ V) (h : ∀ i (x : V), A i (x : W) = ((A' i x : V) : W))
    (L : List (Fin n)) (x : V) : (L.map A).prod (x : W) = (((L.map A').prod x : V) : W) := by
  induction L generalizing x with
  | nil => simp
  | cons b t ih => simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]; rw [ih, h]

theorem prod_eig {n : ℕ} (A : Fin n → Module.End ℂ W) (p : Fin n → ℂ) (x : W) (h : ∀ i, A i x = p i • x) (L : List (Fin n)) :
    (L.map A).prod x = (L.map p).prod • x := by
  induction L with
  | nil => simp
  | cons b t ih => simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]; rw [ih, map_smul, h, smul_smul, mul_comm]

theorem pure (hjev : GeneralLinearForms.LocalZetaFunction.CommutingJointEigenvector) {n : ℕ} (T : Fin n → Module.End ℂ W) (V : Submodule ℂ W) [FiniteDimensional ℂ V] (hi : ∀ i, ∀ x ∈ V, T i x ∈ V)
    (hc : ∀ i j, ∀ x ∈ V, T i (T j x) = T j (T i x)) (c : Fin n → ℂ) :
    (∃ x ∈ V, x ≠ 0 ∧ ∀ i, T i x = c i • x) ∨
    ∃ r : Fin n → ℂ[X], (∀ i, (r i).eval (c i) ≠ 0) ∧ ∀ x ∈ V, ((List.finRange n).map fun i => aeval (T i) (r i)).prod x = 0 := by
  let T' : Fin n → Module.End ℂ V := fun i => (T i).restrict (hi i)
  have hc' : ∀ i j, Commute (T' i) (T' j) := fun i j => by
    ext x; exact hc i j x x.2
  have hr : ∀ i, ∃ q : ℂ[X], (T' i).charpoly = (X - C (c i)) ^ (rootMultiplicity (c i) (T' i).charpoly) * q ∧ ¬ (X - C (c i)) ∣ q := fun i =>
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (LinearMap.charpoly_monic _).ne_zero _
  choose r hr1 hr2 using hr
  let e : Fin n → ℕ := fun i => rootMultiplicity (c i) (T' i).charpoly
  let P' : Module.End ℂ V := ((List.finRange n).map fun i => aeval (T' i) (r i)).prod
  have hcp : ∀ i j (p p' : ℂ[X]), Commute (aeval (T' i) p) (aeval (T' j) p') := fun i j p p' => by
    have h1 : Commute (T' i) (aeval (T' j) p') := by
      induction p' using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add]; exact ha.add_right hb
      | monomial m a => rw [aeval_monomial]; exact (Algebra.commute_algebraMap_right _ _).mul_right ((hc' i j).pow_right _)
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact ha.add_left hb
    | monomial m a => rw [aeval_monomial]; exact (Algebra.commute_algebraMap_left _ _).mul_left (h1.pow_left _)
  have hk : ∀ i, aeval (T' i) ((X - C (c i)) ^ e i) * P' = 0 := fun i => by
    refine kill _ _ ?_ (aeval (T' i) (r i)) (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩) ?_
    · intro a ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact hcp _ _ _ _
    · rw [← map_mul, ← hr1 i]; exact LinearMap.aeval_self_charpoly _
  have hev : ∀ i, (r i).eval (c i) ≠ 0 := fun i h => hr2 i (dvd_iff_isRoot.2 h)
  by_cases hP : P' = 0
  · right
    refine ⟨r, hev, fun x hx => ?_⟩
    have := prod_res (fun i => aeval (T i) (r i)) V (fun i => aeval (T' i) (r i)) (fun i y => aeval_res _ _ _ _ y) (List.finRange n) ⟨x, hx⟩
    rw [this]; show ((P' ⟨x, hx⟩ : V) : W) = 0; rw [hP]; rfl
  · left
    let V2 : Submodule ℂ V := LinearMap.range P'
    have hcP : ∀ i, Commute (T' i) P' := fun i => by
      refine Commute.list_prod_right _ _ fun a ha => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      have := hcp i j X (r j); rwa [aeval_X] at this
    have hi2 : ∀ i, ∀ x ∈ V2, T' i x ∈ V2 := fun i x hx => by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨T' i y, (LinearMap.congr_fun (hcP i).eq y).symm⟩
    have : Nontrivial V2 := by
      obtain ⟨y, hy⟩ : ∃ y, P' y ≠ 0 := by
        by_contra h; push Not at h; exact hP (LinearMap.ext h)
      exact ⟨⟨⟨P' y, y, rfl⟩, 0, fun h => hy (congrArg Subtype.val h)⟩⟩
    obtain ⟨x, hx, c', hc'x⟩ := hjev V2 (Fin n) (fun i => (T' i).restrict (hi2 i)) (fun a b => by ext x; exact congrArg Subtype.val (LinearMap.congr_fun (hc' a b).eq x.1))
    have hx1 : (x : V) ≠ 0 := fun h => hx (Subtype.ext h)
    have hT : ∀ i, T' i (x : V) = c' i • (x : V) := fun i => congrArg Subtype.val (hc'x i)
    have hcc : ∀ i, c' i = c i := fun i => by
      obtain ⟨y, hy⟩ := x.2
      have h1 : aeval (T' i) ((X - C (c i)) ^ e i) (x : V) = 0 := by
        rw [← hy]; exact LinearMap.congr_fun (hk i) y
      have h2 := Module.End.aeval_apply_of_hasEigenvector (f := T' i) (μ := c' i) (x := (x : V)) (p := (X - C (c i)) ^ e i) ⟨Module.End.mem_eigenspace_iff.2 (hT i), hx1⟩
      rw [h1] at h2
      have h3 := (smul_eq_zero.1 h2.symm).resolve_right hx1
      simp only [eval_pow, eval_sub, eval_X, eval_C] at h3
      exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h3)
    refine ⟨((x : V) : W), (x : V).2, fun h => hx1 (Subtype.ext h), fun i => ?_⟩
    rw [← hcc i]; exact congrArg Subtype.val (hT i)

end GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector
