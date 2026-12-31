import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.MatrixOrderSplitting
open Matrix

theorem prod_diag {K : Type} [CommRing K] [IsDomain K] (d : Fin 2) (L : List (Matrix (Fin 2) (Fin 2) K))
    (h : ∀ x ∈ L, x 0 1 = 0 ∧ x 1 0 = 0 ∧ x d d ≠ 0) :
    L.prod 0 1 = 0 ∧ L.prod 1 0 = 0 ∧ L.prod d d ≠ 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha1, ha2, ha3⟩ := h a (by simp)
    obtain ⟨h1, h2, h3⟩ := ih fun x hx => h x (by simp [hx])
    simp only [List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨by simp [ha1, h1], by simp [ha2, h2], ?_⟩
    fin_cases d
    · simpa [ha1, h2] using mul_ne_zero ha3 h3
    · simpa [ha2, h1] using mul_ne_zero ha3 h3

theorem split_corner {K : Type} [Field K] {N : ℕ} (q p : Fin N) (hqp : q < p) (x : Fin N → K)
    (hx : Function.Injective x) (u v s : K)
    (h : (List.ofFn fun l => if l = q then !![u, s; 0, v] else
      !![x p - x l, 0; 0, x q - x l]).prod 0 1 = 0) : s = 0 := by
  set f : Fin N → Matrix (Fin 2) (Fin 2) K := fun l => if l = q then !![u, s; 0, v] else
      !![x p - x l, 0; 0, x q - x l] with hf
  have hlen : q.1 < (List.ofFn f).length := by simp
  have hget : (List.ofFn f)[q.1] = !![u, s; 0, v] := by simp [hf]
  have hs : List.ofFn f = (List.ofFn f).take q.1 ++ !![u, s; 0, v] :: (List.ofFn f).drop (q.1 + 1) := by
    rw [← hget, List.getElem_cons_drop, List.take_append_drop]
  have hP := prod_diag 0 ((List.ofFn f).take q.1) fun z hz => by
    obtain ⟨m, hm, rfl⟩ := List.mem_take_iff_getElem.1 hz
    have hm1 : m < q.1 := by omega
    have hmN : m < N := by have := q.2; omega
    have hne : (⟨m, hmN⟩ : Fin N) ≠ q := Fin.ne_of_val_ne (by simp; omega)
    have hnp : p ≠ (⟨m, hmN⟩ : Fin N) := Fin.ne_of_val_ne (by simp; omega)
    simp [hf, hne, sub_ne_zero, hx.ne hnp]
  have hQ := prod_diag 1 ((List.ofFn f).drop (q.1 + 1)) fun z hz => by
    obtain ⟨m, hm, rfl⟩ := List.mem_drop_iff_getElem.1 hz
    have hmN : q.1 + 1 + m < N := by simp at hm; omega
    have hne : (⟨q.1 + 1 + m, hmN⟩ : Fin N) ≠ q := Fin.ne_of_val_ne (by simp; omega)
    simp [hf, hne, sub_ne_zero, hx.ne hne.symm]
  rw [hs, List.prod_append, List.prod_cons] at h
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
  simpa [hP.1, hQ.1, hP.2.2, hQ.2.2] using h

theorem split_core {R B : Type} [CommRing R] [IsLocalRing R] [Ring B] [Algebra R B] {Γ D : Type} [Group Γ]
    (ρ : Γ →* B) (χ χ' : Γ →* IsLocalRing.ResidueField R) (b : Γ → IsLocalRing.ResidueField R)
    (hb : ∀ z : Γ →₀ R, (z.sum fun g c => c • ρ g) = 0 → (z.sum fun g c => c • b g) = 0)
    (he : ∀ g h, b (g * h) = χ g * b h + b g * χ' h) {N : ℕ} (j : D → Γ) (δ : Fin N → D → R)
    (H : ∀ g : Fin N → D, (List.ofFn fun l => ρ (j (g l)) - algebraMap R B (δ l (g l))).prod = 0)
    (p q : Fin N) (hqp : q < p) (hp : ∀ g, IsLocalRing.residue R (δ p g) = χ (j g))
    (hq : ∀ g, IsLocalRing.residue R (δ q g) = χ' (j g)) (g₀ : D)
    (h₀ : Function.Injective fun l => IsLocalRing.residue R (δ l g₀)) :
    ∃ c, ∀ g, b (j g) = c * (χ (j g) - χ' (j g)) := by
  have hd : χ (j g₀) - χ' (j g₀) ≠ 0 := by
    rw [← hp, ← hq, sub_ne_zero]; exact h₀.ne hqp.ne'
  set c : IsLocalRing.ResidueField R := b (j g₀) / (χ (j g₀) - χ' (j g₀)) with hc
  have hc₀ : b (j g₀) = c * (χ (j g₀) - χ' (j g₀)) := (div_mul_cancel₀ _ hd).symm
  refine ⟨c, fun g => ?_⟩
  have b1 : b 1 = 0 := by simpa using he 1 1
  let M : Γ →* Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField R) :=
    { toFun := fun a => !![χ a, b a; 0, χ' a]
      map_one' := by ext i k; fin_cases i <;> fin_cases k <;> simp [b1]
      map_mul' := fun a a' => by
        ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two, he] }
  let U : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField R) := !![1, c; 0, 1]
  let V : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField R) := !![1, -c; 0, 1]
  have hVU : V * U = 1 := by ext i k; fin_cases i <;> fin_cases k <;> simp [U, V, Matrix.mul_apply]
  have hUV : U * V = 1 := by ext i k; fin_cases i <;> fin_cases k <;> simp [U, V, Matrix.mul_apply]
  let M' : Γ →* Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField R) :=
    { toFun := fun a => U * M a * V
      map_one' := by simp [hUV]
      map_mul' := fun a a' => by
        rw [map_mul]; simp only [mul_assoc]; rw [← mul_assoc V U, hVU, one_mul] }
  have hM' (a : Γ) : M' a = !![χ a, b a - c * (χ a - χ' a); 0, χ' a] := by
    change U * M a * V = _
    ext i k; fin_cases i <;> fin_cases k <;> simp [U, V, M, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  let sl : Fin N → D := fun l => if l = q then g else g₀
  let z : MonoidAlgebra R Γ := (List.ofFn fun l =>
    MonoidAlgebra.of R Γ (j (sl l)) - algebraMap R (MonoidAlgebra R Γ) (δ l (sl l))).prod
  have hz : MonoidAlgebra.lift R B Γ ρ z = 0 := by
    simp only [z, map_list_prod, List.map_ofFn]
    refine (congrArg (fun f : Fin N → B => (List.ofFn f).prod) (funext fun l => ?_)).trans (H sl)
    simp [MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, Algebra.algebraMap_eq_smul_one]
  have hbz := hb z.coeff (by rw [← MonoidAlgebra.lift_apply]; exact hz)
  have hMz : (MonoidAlgebra.lift R _ Γ M z) 0 1 = 0 := by
    rw [MonoidAlgebra.lift_apply, ← hbz]
    simp [Finsupp.sum, Matrix.sum_apply, M]
  set Z := MonoidAlgebra.lift R _ Γ M' z with hZ
  have hconj : ∀ w, MonoidAlgebra.lift R _ Γ M' w = U * MonoidAlgebra.lift R _ Γ M w * V := by
    intro w
    induction w using MonoidAlgebra.induction_on with
    | of a => simp [MonoidAlgebra.of_apply, MonoidAlgebra.lift_single]; rfl
    | add x y hx hy => simp [hx, hy, mul_add, add_mul]
    | smul r x hx => simp [hx]
  have key : ∀ a r, MonoidAlgebra.lift R _ Γ M' (MonoidAlgebra.of R Γ a - algebraMap R _ r) =
      !![χ a - IsLocalRing.residue R r, b a - c * (χ a - χ' a); 0, χ' a - IsLocalRing.residue R r] := by
    intro a r
    rw [map_sub, AlgHom.commutes, MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, one_smul, hM']
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.algebraMap_matrix_apply, IsLocalRing.ResidueField.algebraMap_eq]
  let x : Fin N → IsLocalRing.ResidueField R := fun l => IsLocalRing.residue R (δ l g₀)
  have hdiag : (MonoidAlgebra.lift R _ Γ M z) 0 0 = 0 ∧ (MonoidAlgebra.lift R _ Γ M z) 1 1 = 0 ∧
      (MonoidAlgebra.lift R _ Γ M z) 1 0 = 0 := by
    have dprod : ∀ (L : List (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField R))), (∀ w ∈ L, w 1 0 = 0) →
        L.prod 1 0 = 0 ∧ L.prod 0 0 = (L.map fun w => w 0 0).prod ∧ L.prod 1 1 = (L.map fun w => w 1 1).prod := by
      intro L hL
      induction L with
      | nil => simp
      | cons a L ih =>
        obtain ⟨i1, i2, i3⟩ := ih fun w hw => hL w (by simp [hw])
        simp [Matrix.mul_apply, Fin.sum_univ_two, hL a (by simp), i1, i2, i3]
    have key2 : ∀ a r, MonoidAlgebra.lift R _ Γ M (MonoidAlgebra.of R Γ a - algebraMap R _ r) =
        !![χ a - IsLocalRing.residue R r, b a; 0, χ' a - IsLocalRing.residue R r] := by
      intro a r
      rw [map_sub, AlgHom.commutes, MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, one_smul]
      ext i k
      fin_cases i <;> fin_cases k <;> simp [M, Matrix.algebraMap_matrix_apply, IsLocalRing.ResidueField.algebraMap_eq]
    simp only [z, map_list_prod, List.map_ofFn]
    obtain ⟨d10, d0, d1⟩ := dprod (List.ofFn (⇑(MonoidAlgebra.lift R _ Γ M) ∘ fun l =>
      MonoidAlgebra.of R Γ (j (sl l)) - algebraMap R (MonoidAlgebra R Γ) (δ l (sl l)))) (by
      intro w hw
      obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hw
      simp only [Function.comp_apply, key2]; rfl)
    rw [d0, d1, d10]
    refine ⟨?_, ?_, rfl⟩
    · refine List.prod_eq_zero ?_
      simp only [List.map_ofFn, List.mem_ofFn]
      exact ⟨p, by simp only [Function.comp_apply, key2]; simp [hp]⟩
    · refine List.prod_eq_zero ?_
      simp only [List.map_ofFn, List.mem_ofFn]
      exact ⟨q, by simp only [Function.comp_apply, key2]; simp [hq]⟩
  have hZ0 : Z 0 1 = 0 := by
    rw [hZ, hconj]
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [U, V, hMz, hdiag.1, hdiag.2.1, hdiag.2.2]
  have hs : b (j g) - c * (χ (j g) - χ' (j g)) = 0 := by
    refine split_corner q p hqp x h₀ (χ (j g) - χ' (j g)) 0 _ (Eq.trans ?_ hZ0)
    rw [hZ]
    simp only [z, map_list_prod, List.map_ofFn]
    refine congrArg (fun f : Fin N → Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField R) => (List.ofFn f).prod 0 1) (funext fun l => ?_)
    simp only [Function.comp_apply, key]
    rcases eq_or_ne l q with rfl | hl
    · simp [sl, hq]
    · simp only [sl, if_neg hl, x, hp, hq, hc₀, sub_self]
  exact sub_eq_zero.1 hs

end ArtinAllFieldsProofs.MatrixOrderSplitting
