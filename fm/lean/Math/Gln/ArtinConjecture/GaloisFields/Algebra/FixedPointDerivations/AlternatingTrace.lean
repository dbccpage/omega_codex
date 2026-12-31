import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.DerivationStatements

set_option autoImplicit false

open scoped BigOperators

noncomputable section

namespace ArtinGaloisProofs.F8A_trace

open Matrix

lemma comm_prod {M : Type} [Ring M] : ∀ {j : ℕ} (x : M) (f : Fin j → M),
    x * (List.ofFn f).prod - (List.ofFn f).prod * x =
      ∑ m, (List.ofFn (Function.update f m (x * f m - f m * x))).prod := by
  intro j
  induction j with
  | zero => intro x f; simp
  | succ j ih =>
    intro x f
    rw [Fin.sum_univ_succ]
    have h1 : ∀ (m : Fin j) (y : M), (fun i : Fin j => Function.update f m.succ y i.succ)
        = Function.update (fun i : Fin j => f i.succ) m y := fun m y => by
      funext i
      by_cases h : i = m <;> simp [h]
    have h0 : ∀ (y : M), (fun i : Fin j => Function.update f 0 y i.succ) = fun i => f i.succ :=
      fun y => by funext i; simp [Fin.succ_ne_zero]
    have h2 : ∀ (m : Fin j) (y : M), Function.update f m.succ y 0 = f 0 := fun m y => by
      simp [(Fin.succ_ne_zero m).symm]
    simp only [List.ofFn_succ, List.prod_cons, h0, h1, h2, Function.update_self, ← Finset.mul_sum]
    rw [← ih x fun i => f i.succ]
    noncomm_ring

lemma conj_prod {M : Type} [Monoid M] (G G' : M) (h : G * G' = 1) (h' : G' * G = 1) :
    ∀ {j : ℕ} (f : Fin j → M),
    (List.ofFn fun l => G' * f l * G).prod = G' * (List.ofFn f).prod * G := by
  intro j
  induction j with
  | zero => intro f; simp [h']
  | succ j ih =>
    intro f
    simp only [List.ofFn_succ, List.prod_cons, ih]
    calc _ = G' * f 0 * (G * G') * (List.ofFn fun i => f i.succ).prod * G := by
          simp only [mul_assoc]
      _ = _ := by simp only [h, mul_one, mul_assoc]

variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def S {j : ℕ} (u : Matrix ι ι R) (Y : Fin j → Fin j → Matrix ι ι R) : R :=
  ∑ s : Equiv.Perm (Fin j), ((Equiv.Perm.sign s : ℤ) : R) *
    (u * (List.ofFn fun l => Y l (s l)).prod).trace

lemma S_zero {j : ℕ} (u : Matrix ι ι R) (A : Fin j → Matrix ι ι R)
    (hu : ∀ k, Commute u (A k)) (Y : Fin j → Fin j → Matrix ι ι R) (l0 : Fin j) (θ : Matrix ι ι R)
    (hY : ∀ m, m ≠ l0 → ∀ p q, A p * Y m q - Y m q * A p = A q * Y m p - Y m p * A q)
    (h0 : ∀ k, Y l0 k = A k * θ - θ * A k) : S u Y = 0 := by
  classical
  let f : Equiv.Perm (Fin j) → Fin j → Matrix ι ι R := fun s =>
    Function.update (fun l => Y l (s l)) l0 θ
  let F : Equiv.Perm (Fin j) → Fin j → R := fun s m =>
    (u * (List.ofFn (Function.update (f s) m (A (s l0) * f s m - f s m * A (s l0)))).prod).trace
  have key : ∀ s, (u * (List.ofFn fun l => Y l (s l)).prod).trace
      = - ∑ m ∈ Finset.univ.erase l0, F s m := by
    intro s
    have e : ∑ m, F s m = 0 := by
      simp only [F]
      rw [← Matrix.trace_sum, ← Finset.mul_sum, ← comm_prod, mul_sub, Matrix.trace_sub,
        ← mul_assoc, ← mul_assoc, (hu (s l0)).eq, mul_assoc (A (s l0)), Matrix.trace_mul_comm,
        sub_self]
    have e0 : F s l0 = (u * (List.ofFn fun l => Y l (s l)).prod).trace := by
      simp only [F, f, Function.update_self, Function.update_idem]
      rw [← h0 (s l0), Function.update_eq_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l0), e0] at e
    exact eq_neg_of_add_eq_zero_left e
  simp only [S, key, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib, neg_eq_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm' : m ≠ l0 := (Finset.mem_erase.mp hm).1
  refine Finset.sum_involution (fun s _ => s * Equiv.swap l0 m) (fun s _ => ?_) (fun s _ _ => ?_)
    (fun s _ => Finset.mem_univ _) (fun s _ => ?_)
  · have e : F (s * Equiv.swap l0 m) m = F s m := by
      simp only [F, f, Function.update_of_ne hm', Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      rw [hY m hm' (s m) (s l0)]
      congr 4
      funext i
      by_cases hi : i = m
      · subst hi; simp
      by_cases hi0 : i = l0
      · subst hi0; simp [hi]
      · simp [hi, hi0, Equiv.swap_apply_of_ne_of_ne hi0 hi]
    rw [e, map_mul, Equiv.Perm.sign_swap hm'.symm]
    simp
  · intro h
    exact hm' (Equiv.swap_eq_one_iff.mp (mul_eq_left.mp h)).symm
  · simp [mul_assoc]

lemma S_change {j : ℕ} (u : Matrix ι ι R) (A : Fin j → Matrix ι ι R)
    (hu : ∀ k, Commute u (A k)) (hA : ∀ k l, Commute (A k) (A l))
    (X : Fin j → Fin j → Matrix ι ι R) (θ : Fin j → Matrix ι ι R)
    (hX : ∀ l p q, A p * X l q - X l q * A p = A q * X l p - X l p * A q) :
    S u (fun l k => X l k + (A k * θ l - θ l * A k)) = S u X := by
  classical
  let Y : Finset (Fin j) → Fin j → Fin j → Matrix ι ι R := fun T l k =>
    X l k + if l ∈ T then A k * θ l - θ l * A k else 0
  have hsym : ∀ T l p q, A p * Y T l q - Y T l q * A p = A q * Y T l p - Y T l p * A q := by
    intro T l p q
    simp only [Y, mul_add, add_mul, add_sub_add_comm, hX l p q]
    congr 1
    by_cases h : l ∈ T
    · simp only [if_pos h, mul_sub, sub_mul, ← mul_assoc, (hA p q).eq]
      simp only [mul_assoc, (hA p q).eq]
      abel
    · simp [h]
  suffices H : ∀ T, S u (Y T) = S u X by simpa [Y] using H Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp [Y]
  | insert a T ha ih =>
    have e1 : Y (insert a T) = Function.update (Y T) a
        (fun k => X a k + (A k * θ a - θ a * A k)) := by
      funext l k
      by_cases h : l = a
      · subst h; simp [Y]
      · simp [Y, h]
    let Z := Function.update (Y T) a (fun k => A k * θ a - θ a * A k)
    have e2 : ∀ s : Equiv.Perm (Fin j), (List.ofFn fun l => Y (insert a T) l (s l)).prod
        = (List.ofFn fun l => Y T l (s l)).prod + (List.ofFn fun l => Z l (s l)).prod := by
      intro s
      have hh := (MultilinearMap.mkPiAlgebraFin R j (Matrix ι ι R)).map_update_add
        (fun l => Y T l (s l)) a (X a (s a)) (A (s a) * θ a - θ a * A (s a))
      simp only [MultilinearMap.mkPiAlgebraFin_apply] at hh
      have q1 : (fun l => Y (insert a T) l (s l)) = Function.update (fun l => Y T l (s l)) a
          (X a (s a) + (A (s a) * θ a - θ a * A (s a))) := by
        funext l
        by_cases h : l = a
        · subst h; simp [e1]
        · simp [e1, h]
      have q2 : (fun l => Y T l (s l)) = Function.update (fun l => Y T l (s l)) a (X a (s a)) := by
        funext l
        by_cases h : l = a
        · subst h; simp [Y, ha]
        · simp [h]
      have q3 : (fun l => Z l (s l)) = Function.update (fun l => Y T l (s l)) a
          (A (s a) * θ a - θ a * A (s a)) := by
        funext l
        by_cases h : l = a
        · subst h; simp [Z]
        · simp [Z, h]
      rw [q1, q3, hh, ← q2]
    have e3 : S u Z = 0 := S_zero u A hu Z a (θ a)
      (fun m hm p q => by simp only [Z, Function.update_of_ne hm]; exact hsym T m p q)
      (fun k => by simp [Z])
    have e4 : S u (Y (insert a T)) = S u (Y T) + S u Z := by
      simp only [S, e2, mul_add, Matrix.trace_add, Finset.sum_add_distrib]
    rw [e4, e3, add_zero, ih]

omit [DecidableEq ι] in
lemma map_der {B : Type} [CommRing B] (π : B →+* R) (d : B →+ R) (hd : ArtinGalois.FA.IsDer π d)
    {κ μ : Type} (X : Matrix κ ι B) (Y : Matrix ι μ B) :
    (X * Y).map d = X.map π * Y.map d + X.map d * Y.map π := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [hd]; ring

lemma block_prod {κ : Type} [Fintype κ] [DecidableEq κ] : ∀ {j : ℕ}
    (f₁ : Fin j → Matrix ι ι R) (f₂ : Fin j → Matrix ι κ R) (f₃ : Fin j → Matrix κ κ R),
    ∃ Z, (List.ofFn fun l => fromBlocks (f₁ l) (f₂ l) 0 (f₃ l)).prod
      = fromBlocks (List.ofFn f₁).prod Z 0 (List.ofFn f₃).prod := by
  intro j
  induction j with
  | zero => intros; exact ⟨0, by simp⟩
  | succ j ih =>
    intro f₁ f₂ f₃
    obtain ⟨Z, hZ⟩ := ih (fun i => f₁ i.succ) (fun i => f₂ i.succ) (fun i => f₃ i.succ)
    refine ⟨f₁ 0 * Z + f₂ 0 * (List.ofFn fun i => f₃ i.succ).prod, ?_⟩
    simp only [List.ofFn_succ, List.prod_cons, hZ, fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, zero_add, add_zero]

omit [DecidableEq ι] in
lemma trace_reindex {κ : Type} [Fintype κ] (e : ι ≃ κ) (M : Matrix ι ι R) :
    (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp fun i => M i i

end ArtinGaloisProofs.F8A_trace

namespace ArtinGalois.FA

open ArtinGaloisProofs.F8A_trace Matrix

theorem alternating_trace_holds : TwistedTraceBasisIndependent := by
  intro B R _ _ π j d hd
  refine ⟨fun n u a g g' ha hu hg => ?_, fun n m u₁ u₂ u₃ a₁ a₂ a₃ => ?_⟩
  · have hg' : g' * g = 1 := mul_eq_one_comm.mp hg
    have hG : g.map π * g'.map π = 1 := by
      rw [← Matrix.map_mul, hg, Matrix.map_one _ (map_zero π) (map_one π)]
    have hG' : g'.map π * g.map π = 1 := by
      rw [← Matrix.map_mul, hg', Matrix.map_one _ (map_zero π) (map_one π)]
    let A := fun k => (a k).map π
    have hA : ∀ k l, Commute (A k) (A l) := fun k l => by
      show _ = _
      simp only [A, ← Matrix.map_mul, (ha k l).eq]
    have hX : ∀ l p q, A p * (a q).map (d l) - (a q).map (d l) * A p
        = A q * (a p).map (d l) - (a p).map (d l) * A q := by
      intro l p q
      have h := map_der π (d l) (hd l) (a p) (a q)
      rw [(ha p q).eq, map_der π (d l) (hd l) (a q) (a p)] at h
      rw [sub_eq_sub_iff_add_eq_add]
      exact h.symm
    let θ := fun l => g.map (d l) * g'.map π
    have hc : ∀ l k, (g' * a k * g).map (d l) = g'.map π *
        ((a k).map (d l) + (A k * θ l - θ l * A k)) * g.map π := by
      intro l k
      have h1 : (1 : Matrix (Fin n) (Fin n) B).map (d l) = 0 := by
        have d1 : d l 1 = 0 := by simpa using hd l 1 1
        ext i k
        by_cases h : i = k <;> simp [h, d1]
      rw [← hg', map_der π (d l) (hd l)] at h1
      have h2 : g'.map (d l) = -(g'.map π * g.map (d l) * g'.map π) := by
        have := congrArg (· * g'.map π) h1
        simp only [add_mul, zero_mul, mul_assoc, hG, mul_one] at this
        rw [mul_assoc]
        exact eq_neg_of_add_eq_zero_right this
      simp only [map_der π (d l) (hd l), Matrix.map_mul, h2, θ, A]
      simp only [neg_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hG', mul_one]
      abel
    have hl : Ttr d (g'.map π * u * g.map π) (fun k => g' * a k * g)
        = S u (fun l k => (a k).map (d l) + (A k * θ l - θ l * A k)) := by
      simp only [Ttr, S, hc, conj_prod _ _ hG hG']
      refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
      generalize (List.ofFn fun l => (a (s l)).map (d l) + (A (s l) * θ l - θ l * A (s l))).prod = P
      calc _ = (g'.map π * (u * (g.map π * g'.map π) * P * g.map π)).trace := by
            simp only [mul_assoc]
        _ = _ := by
            rw [Matrix.trace_mul_comm, hG, mul_one, mul_assoc, hG, mul_one]
    rw [hl, S_change u A hu hA _ θ hX]
    rfl
  · have hd0 : ∀ l k, (fromBlocks (a₁ k) (a₂ k) 0 (a₃ k)).map (d l)
        = fromBlocks ((a₁ k).map (d l)) ((a₂ k).map (d l)) 0 ((a₃ k).map (d l)) := fun l k => by
      rw [fromBlocks_map]
      congr 1
      ext; simp
    simp only [Ttr, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
    have hr : (List.ofFn fun l => (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (a₁ (s l)) (a₂ (s l)) 0 (a₃ (s l)))).map (d l)).prod
        = Matrix.reindexAlgEquiv R R finSumFinEquiv (List.ofFn fun l =>
          fromBlocks ((a₁ (s l)).map (d l)) ((a₂ (s l)).map (d l)) 0 ((a₃ (s l)).map (d l))).prod := by
      rw [map_list_prod, List.map_ofFn]
      congr 2
      funext l
      simp only [Function.comp, ← hd0]
      rfl
    obtain ⟨Z, hZ⟩ := block_prod (fun l => (a₁ (s l)).map (d l)) (fun l => (a₂ (s l)).map (d l))
      (fun l => (a₃ (s l)).map (d l))
    rw [hr, hZ, ← Matrix.coe_reindexAlgEquiv R R, ← map_mul, Matrix.coe_reindexAlgEquiv,
      trace_reindex, fromBlocks_multiply]
    simp [Matrix.trace, Fintype.sum_sum_type]

end ArtinGalois.FA
