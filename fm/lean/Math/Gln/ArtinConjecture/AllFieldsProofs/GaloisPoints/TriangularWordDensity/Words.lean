import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YThin1
open ArtinAllFields.Gal Matrix
variable {n : ℕ} {A : Type} [CommRing A] {up : Bool}

theorem not_out_self (i : Fin (n + 1)) : ¬ Out up i i := by cases up <;> simp [Out]

theorem one_mem_tri : (1 : Mat n A) ∈ tri n A up := fun i k h => one_apply_ne fun e => by subst e; exact not_out_self i h

theorem mul_mem_tri {x y : Mat n A} (hx : x ∈ tri n A up) (hy : y ∈ tri n A up) : x * y ∈ tri n A up := fun i k h => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases a : Out up i m; · simp [hx _ _ a]
  by_cases b : Out up m k; · simp [hy _ _ b]
  exfalso
  cases up <;> simp [Out] at * <;> omega

theorem prod_mem_tri (l : List (Mat n A)) (h : ∀ x ∈ l, x ∈ tri n A up) : l.prod ∈ tri n A up :=
  List.prod_induction (fun x => x ∈ tri n A up) (fun _ _ => mul_mem_tri) one_mem_tri h

theorem diagonal_mulSingle (i : Fin (n + 1)) (u : A) :
    (1 : Mat n A) + single i i (u - 1) = diagonal (Pi.mulSingle i u) := by
  ext a b
  by_cases h : a = b
  · subst h
    by_cases e : a = i
    · subst e; simp
    · simp [Pi.mulSingle, Function.update, e, Ne.symm e]
  · simp [h, single, one_apply_ne h]; rintro rfl rfl; exact absurd rfl h

theorem mem_words (W : Submonoid (Mat n A)) {u w z : A} (huw : u * w = 1)
    (hu : ∀ i, 1 + single i i (u - 1) ∈ W) (hw : ∀ i, 1 + single i i (w - 1) ∈ W)
    (hz : ∀ i k, ¬ Out up i k → i ≠ k → 1 + single i k z ∈ W)
    (M : Mat n A) (ho : M ∈ tri n A up) (hd : ∀ i, ∃ m : ℕ, M i i = u ^ m)
    (hoff : ∀ i k, ¬ Out up i k → i ≠ k → ∃ m : ℕ, M i k = z * u ^ m) : M ∈ W := by
  classical
  let D : Submonoid (Fin (n + 1) → A) := W.comap (diagonalRingHom (Fin (n + 1)) A).toMonoidHom
  have hDu : ∀ i, Pi.mulSingle i u ∈ D := fun i => by
    show diagonal _ ∈ W
    rw [← diagonal_mulSingle]; exact hu i
  have hDw : ∀ i, Pi.mulSingle i w ∈ D := fun i => by
    show diagonal _ ∈ W
    rw [← diagonal_mulSingle]; exact hw i
  have hpu : ∀ (e : Fin (n + 1) → ℕ), diagonal (fun i => u ^ e i) ∈ W := fun e => by
    show (fun i => u ^ e i) ∈ D
    rw [← Finset.univ_prod_mulSingle (fun i => u ^ e i)]
    refine prod_mem fun i _ => ?_
    have := pow_mem (hDu i) (e i)
    rwa [← Pi.mulSingle_pow] at this
  have hpw : ∀ i m, diagonal (Pi.mulSingle i (w ^ m)) ∈ W := fun i m => by
    show Pi.mulSingle i (w ^ m) ∈ D
    rw [Pi.mulSingle_pow]; exact pow_mem (hDw i) m
  have hpv : ∀ i m, diagonal (Pi.mulSingle i (u ^ m)) ∈ W := fun i m => by
    show Pi.mulSingle i (u ^ m) ∈ D
    rw [Pi.mulSingle_pow]; exact pow_mem (hDu i) m
  have conj : ∀ (d d' : Fin (n + 1) → A) i k c, (∀ a, d a * d' a = 1) →
      diagonal d * (1 + single i k c) * diagonal d' = 1 + single i k (d i * c * d' k) := fun d d' i k c h => by
    ext a b
    rw [mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.add_apply, mul_add, add_mul]
    congr 1
    · by_cases e : a = b
      · subst e; simp [h]
      · simp [one_apply_ne e]
    · by_cases e : i = a ∧ k = b
      · obtain ⟨rfl, rfl⟩ := e; simp
      · simp [single, e]
  have inv : ∀ (i : Fin (n + 1)) (m : ℕ) a, Pi.mulSingle (M := fun _ => A) i (u ^ m) a * Pi.mulSingle (M := fun _ => A) i (w ^ m) a = 1 :=
    fun i m a => by by_cases e : a = i <;> simp [Pi.mulSingle, Function.update, e, ← mul_pow, huw]
  have elem : ∀ i k, ¬ Out up i k → i ≠ k → ∀ a b, 1 + single i k (z * u ^ a * w ^ b) ∈ W := fun i k ho hik a b => by
    have h1 := W.mul_mem (W.mul_mem (hpv i a) (hz i k ho hik)) (hpw i a)
    rw [conj _ _ _ _ _ (inv i a)] at h1
    have h2 := W.mul_mem (W.mul_mem (hpv k b) h1) (hpw k b)
    rw [conj _ _ _ _ _ (inv k b)] at h2
    convert h2 using 3
    simp [hik, Ne.symm hik, mul_comm]
  choose e he using hd
  let c : Fin (n + 1) → Fin (n + 1) → A := fun i k => w ^ e i * M i k
  have hc : ∀ i k, ¬ Out up i k → i ≠ k → 1 + single i k (c i k) ∈ W := fun i k ho hik => by
    obtain ⟨m, hm⟩ := hoff i k ho hik
    convert elem i k ho hik m (e i) using 3
    rw [show c i k = w ^ e i * M i k from rfl, hm]; ring
  let key : Fin (n + 1) × Fin (n + 1) → ℕ := fun q => if up then q.1.1 else n - q.1.1
  have hU : ∀ P : Finset (Fin (n + 1) × Fin (n + 1)), (∀ q ∈ P, ¬ Out up q.1 q.2 ∧ q.1 ≠ q.2) →
      1 + ∑ q ∈ P, single q.1 q.2 (c q.1 q.2) ∈ W := by
    intro P
    induction P using Finset.induction_on_max_value key with
    | empty => simp [W.one_mem]
    | @insert q P hq hle ih =>
      intro h
      obtain ⟨ho, hne⟩ := h q (Finset.mem_insert_self _ _)
      have := W.mul_mem (hc _ _ ho hne) (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
      convert this using 1
      rw [Finset.sum_insert hq, add_mul, one_mul, mul_add, mul_one, Finset.mul_sum,
        Finset.sum_eq_zero (s := P) fun (x : Fin (n + 1) × Fin (n + 1)) hx =>
          single_mul_single_of_ne (c q.1 q.2) _ _ _ (show q.2 ≠ x.1 from ?_) (c x.1 x.2)]
      · abel
      have := hle x hx
      intro e
      cases up <;> simp [Out, key, Fin.ext_iff] at * <;> omega
  have hM : M = diagonal (fun i => u ^ e i) *
      (1 + ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) × Fin (n + 1) => ¬ Out up q.1 q.2 ∧ q.1 ≠ q.2),
        single q.1 q.2 (c q.1 q.2)) := by
    ext i k
    rw [diagonal_mul, Matrix.add_apply, Matrix.sum_apply]
    by_cases hik : i = k
    · subst hik
      rw [one_apply_eq, Finset.sum_eq_zero fun q hq => ?_, add_zero, mul_one, he]
      rw [Finset.mem_filter] at hq
      simp only [single, of_apply]
      rw [if_neg]
      rintro ⟨a, b⟩
      exact hq.2.2 (a.trans b.symm)
    · rw [one_apply_ne hik, zero_add, Finset.sum_eq_single (i, k)]
      · rw [single_apply_same, ← mul_assoc, ← mul_pow, huw, one_pow, one_mul]
      · intro q _ hq
        simp only [single, of_apply]
        rw [if_neg]
        rintro ⟨a, b⟩
        exact hq (Prod.ext a b)
      · intro h
        have : Out up i k := by simpa [hik] using h
        simp [c, ho i k this]
  rw [hM]
  exact W.mul_mem (hpu e) (hU _ fun q hq => (Finset.mem_filter.1 hq).2)

theorem card_inside (up : Bool) :
    2 * Fintype.card {q : Fin (n + 1) × Fin (n + 1) // ¬ Out up q.1 q.2} = (n + 1) * (n + 2) := by
  classical
  rw [Fintype.card_subtype]
  let a := Finset.univ.filter fun q : Fin (n + 1) × Fin (n + 1) => ¬ Out up q.1 q.2
  let b := Finset.univ.filter fun q : Fin (n + 1) × Fin (n + 1) => ¬ Out up q.2 q.1
  have h1 : b.card = a.card := Finset.card_equiv (Equiv.prodComm _ _) (by simp [a, b])
  have h2 : a ∪ b = Finset.univ := by
    ext q; cases up <;> simp [a, b, Out] <;> omega
  have h3 : a ∩ b = Finset.univ.image fun i => (i, i) := by
    ext ⟨i, k⟩
    simp only [a, b, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨i, rfl, by cases up <;> simp [Out] at h <;> omega⟩
    · rintro ⟨j, rfl, rfl⟩
      exact ⟨not_out_self _, not_out_self _⟩
  have h4 := Finset.card_union_add_card_inter a b
  rw [h2, h3, Finset.card_image_of_injective _ (fun x y e => congrArg Prod.fst e), h1] at h4
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h4
  show 2 * a.card = _
  linarith

end ArtinAllFieldsProofs.YThin1
