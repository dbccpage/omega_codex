import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {S : Type} [CommRing S] {J : Type} [Fintype J] [DecidableEq J] {k : ℕ}

def extendedMultiIndex (u : J → Bool) (κ : Fin k ≃ {x // u x = true}) (i : Fin k → Fin n) : J → Fin (n + 1) :=
  fun x => if h : u x = true then Fin.castSucc (i (κ.symm ⟨x, h⟩)) else Fin.last n

omit [Fintype J] [DecidableEq J] in
theorem extendedMultiIndex_apply_equiv (u : J → Bool) (κ : Fin k ≃ {x // u x = true}) (i : Fin k → Fin n) (a : Fin k) :
    extendedMultiIndex u κ i (κ a) = Fin.castSucc (i a) := by
  simp [extendedMultiIndex, (κ a).2]

omit [Fintype J] [DecidableEq J] in
theorem extendedMultiIndex_eq_last (u : J → Bool) (κ : Fin k ≃ {x // u x = true}) (i : Fin k → Fin n) {x : J}
    (h : ¬ u x = true) : extendedMultiIndex u κ i x = Fin.last n := by
  simp [extendedMultiIndex, h]

omit [Fintype J] [DecidableEq J] in
theorem exists_extendedMultiIndex_eq (u : J → Bool) (κ : Fin k ≃ {x // u x = true}) (I : J → Fin (n + 1))
    (h : ∀ x, u x = true ↔ I x ≠ Fin.last n) : ∃ i, extendedMultiIndex u κ i = I := by
  refine ⟨fun a => (I (κ a)).castPred ((h _).1 (κ a).2), funext fun x => ?_⟩
  by_cases hx : u x = true
  · simp [extendedMultiIndex, hx]
  · rw [extendedMultiIndex_eq_last _ _ _ hx]
    exact (not_not.1 fun e => hx ((h x).2 e)).symm

theorem ev_comp_extendedMultiIndex (u : J → Bool) (κ : Fin k ≃ {x // u x = true}) (P : Mat S (n + 1)) (R : Mat S n)
    (h1 : ∀ a b, P a.castSucc b.castSucc = R a b) (h2 : ∀ a : Fin n, P a.castSucc (Fin.last n) = 0)
    (h3 : ∀ a : Fin n, P (Fin.last n) a.castSucc = 0) (h4 : P (Fin.last n) (Fin.last n) = 1)
    (w : Ten S J (n + 1)) (i : Fin k → Fin n) :
    ev (fun j => w (extendedMultiIndex u κ j)) R i = ev w P (extendedMultiIndex u κ i) := by
  unfold ev
  refine Fintype.sum_of_injective (extendedMultiIndex u κ) (fun a b e => funext fun x => ?_) _ _
    (fun I hI => ?_) fun j => ?_
  · have := congrFun e (κ x)
    rwa [extendedMultiIndex_apply_equiv, extendedMultiIndex_apply_equiv, Fin.castSucc_inj] at this
  · have : ¬ ∀ x, u x = true ↔ I x ≠ Fin.last n := fun h => hI (exists_extendedMultiIndex_eq u κ I h)
    obtain ⟨x, hx⟩ := not_forall.1 this
    rw [Finset.prod_eq_zero (Finset.mem_univ x), mul_zero]
    by_cases h : u x = true
    · have e : I x = Fin.last n := by simpa [h] using hx
      simp [extendedMultiIndex, h, e, h3]
    · have e : I x ≠ Fin.last n := by simpa [h] using hx
      obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.2 e
      rw [extendedMultiIndex_eq_last _ _ _ h, ← ha, h2]
  · congr 1
    refine Fintype.prod_of_injective (fun a => (κ a : J))
      (Subtype.val_injective.comp κ.injective) _ _ (fun x hx => ?_) fun a => ?_
    · have h : ¬ u x = true := fun h => hx ⟨κ.symm ⟨x, h⟩, by simp⟩
      rw [extendedMultiIndex_eq_last _ _ _ h, extendedMultiIndex_eq_last _ _ _ h, h4]
    · rw [extendedMultiIndex_apply_equiv, extendedMultiIndex_apply_equiv, h1]

theorem der_comp_extendedMultiIndex (u : J → Bool) (κ : Fin k ≃ {x // u x = true}) (P : Mat S (n + 1)) (R : Mat S n)
    (h1 : ∀ a b, P a.castSucc b.castSucc = R a b) (h2 : ∀ a, P a (Fin.last n) = 0)
    (h3 : ∀ a : Fin n, P (Fin.last n) a.castSucc = 0)
    (w : Ten S J (n + 1)) (i : Fin k → Fin n) :
    der R (fun j => w (extendedMultiIndex u κ j)) i = der P w (extendedMultiIndex u κ i) := by
  unfold der
  refine Fintype.sum_of_injective (fun a => (κ a : J))
    (Subtype.val_injective.comp κ.injective) _ _ (fun x hx => ?_) fun a => ?_
  · have h : ¬ u x = true := fun h => hx ⟨κ.symm ⟨x, h⟩, by simp⟩
    simp [extendedMultiIndex_eq_last _ _ _ h, h2]
  · rw [Fin.sum_univ_castSucc, extendedMultiIndex_apply_equiv, h3, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h1]
    refine congrArg (fun y => w y * _) ?_
    funext x
    by_cases e : x = κ a
    · subst e
      simp [extendedMultiIndex_apply_equiv]
    · rw [Function.update_of_ne e]
      by_cases h : u x = true
      · have : κ.symm ⟨x, h⟩ ≠ a := fun e' => e (by simp [← e'])
        simp [extendedMultiIndex, h, Function.update_of_ne this]
      · rw [extendedMultiIndex_eq_last _ _ _ h, extendedMultiIndex_eq_last _ _ _ h]

variable {C : Type} [Fintype C] [DecidableEq C] {M r δ : ℕ}

def productMultiIndex (q : Fin M ≃ C × (Fin δ → Fin n)) (c : Fin r → C) (I : Fin r × Fin δ → Fin n) :
    Fin r → Fin M := fun a => q.symm (c a, fun s => I (a, s))

omit [Fintype C] [DecidableEq C] in
theorem productMultiIndex_of_equiv_components (q : Fin M ≃ C × (Fin δ → Fin n)) (K : Fin r → Fin M) :
    productMultiIndex q (fun a => (q (K a)).1) (fun x => (q (K x.1)).2 x.2) = K := by
  funext a
  simp [productMultiIndex]

theorem exists_matrix_ev_productMultiIndex (q : Fin M ≃ C × (Fin δ → Fin n)) (P : Mat S n) : ∃ B : Mat S M,
    (∀ w : C → Ten S (Fin δ) n, (fun a => w (q a).1 (q a).2) ᵥ* B
      = fun a => ev (w (q a).1) P (q a).2) ∧
    ∀ (d : Ten S (Fin r) M) c I, ev (fun I => d (productMultiIndex q c I)) P I = ev d B (productMultiIndex q c I) := by
  refine ⟨of fun a b => if (q a).1 = (q b).1 then ∏ s, P ((q a).2 s) ((q b).2 s) else 0,
    fun w => funext fun b => ?_, fun d c I => ?_⟩
  · simp only [vecMul, dotProduct, of_apply, ev]
    rw [q.sum_comp fun x => w x.1 x.2 * if x.1 = (q b).1 then ∏ s, P (x.2 s) ((q b).2 s) else 0,
      Fintype.sum_prod_type, Finset.sum_eq_single (q b).1]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  · unfold ev
    refine Fintype.sum_of_injective (productMultiIndex q c) (fun a b e => funext fun x => ?_) _ _
      (fun K hK => ?_) fun j => ?_
    · exact congrFun (Prod.ext_iff.1 (q.symm.injective (congrFun e x.1))).2 x.2
    · have : ¬ ∀ a, (q (K a)).1 = c a := fun h => hK ⟨_, by
        rw [← funext h]; exact productMultiIndex_of_equiv_components q K⟩
      obtain ⟨a, ha⟩ := not_forall.1 this
      rw [Finset.prod_eq_zero (Finset.mem_univ a), mul_zero]
      simp [productMultiIndex, ha]
    · simp [productMultiIndex, Fintype.prod_prod_type]

omit [Fintype C] [DecidableEq C] in
theorem exists_matrix_der_productMultiIndex (q : Fin M ≃ C × (Fin δ → Fin n)) (P : Mat S n) : ∃ B : Mat S M,
    (∀ w : C → Ten S (Fin δ) n, (fun a => w (q a).1 (q a).2) ᵥ* B
      = fun a => der P (w (q a).1) (q a).2) ∧
    ∀ (d : Ten S (Fin r) M) c I, der P (fun I => d (productMultiIndex q c I)) I = der B d (productMultiIndex q c I) := by
  let G : (Fin M → S) →ₗ[S] (Fin M → S) :=
    { toFun := fun v a => der P (fun i => v (q.symm ((q a).1, i))) (q a).2
      map_add' := fun v v' => funext fun a => by
        simp [der, add_mul, Finset.sum_add_distrib]
      map_smul' := fun t v => funext fun a => by
        simp [der, Finset.mul_sum, mul_assoc] }
  have hG : ∀ v, v ᵥ* (LinearMap.toMatrix' G)ᵀ = G v := fun v => by
    rw [vecMul_transpose, LinearMap.toMatrix'_mulVec]
  refine ⟨(LinearMap.toMatrix' G)ᵀ, fun w => ?_, fun d c I => ?_⟩
  · rw [hG]
    funext a
    simp [G]
  · rw [der, der, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Eq.trans ?_
      (congrFun (hG fun b => d (Function.update (productMultiIndex q c I) a b)) (productMultiIndex q c I a)).symm
    have e : q (productMultiIndex q c I a) = (c a, fun s => I (a, s)) := by simp [productMultiIndex]
    show _ = der P (fun i => d (Function.update (productMultiIndex q c I) a
      (q.symm ((q (productMultiIndex q c I a)).1, i)))) (q (productMultiIndex q c I a)).2
    rw [e, der]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
    refine congrArg (fun y => d y * _) ?_
    funext a'
    by_cases h : a' = a
    · subst h
      rw [Function.update_self]
      unfold productMultiIndex
      congr 2
      funext s'
      by_cases h' : s' = s
      · subst h'
        simp
      · rw [Function.update_of_ne h', Function.update_of_ne (by simpa using h')]
    · rw [Function.update_of_ne h]
      unfold productMultiIndex
      congr 2
      funext s'
      rw [Function.update_of_ne (by simp [h])]

end MumfordTateTateForms
