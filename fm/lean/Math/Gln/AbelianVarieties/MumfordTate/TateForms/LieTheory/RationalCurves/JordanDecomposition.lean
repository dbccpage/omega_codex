import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.DerivationBaseChange

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

def IsCurve (X : Matrix (Fin n) (Fin n) ℚ) (P : Matrix (Fin n) (Fin n) (Polynomial ℚ))
    (q : Polynomial ℚ) (c : ℚ) : Prop :=
  q.coeff 0 = 1 ∧ P.map (·.coeff 0) = 1 ∧ P.map (·.coeff 1) - q.coeff 1 • 1 = c • X ∧
  ∀ (J : Type) [Fintype J] [DecidableEq J],
    (∀ w : (J → Fin n) → ℚ, der X w = 0 → ∀ t : ℚ,
      ev w (P.map (Polynomial.eval t)) = q.eval t ^ Fintype.card J • w) ∧
    ∀ W : Submodule ℚ ((J → Fin n) → ℚ), (∀ w ∈ W, der X w ∈ W) → ∀ w ∈ W, ∀ t : ℚ,
      ev w (P.map (Polynomial.eval t)) ∈ W

section lmC14

variable {J : Type} [Fintype J] [DecidableEq J]

def multilinearSlotAction (s : J) (Y : Matrix (Fin n) (Fin n) ℚ) : Module.End ℚ ((J → Fin n) → ℚ) where
  toFun w I := ∑ a, w (Function.update I s a) * Y a (I s)
  map_add' v w := by
    funext I
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c w := by
    funext I
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem multilinearSlotAction_apply (s : J) (Y : Matrix (Fin n) (Fin n) ℚ) (w : (J → Fin n) → ℚ)
    (I : J → Fin n) : multilinearSlotAction s Y w I = ∑ a, w (Function.update I s a) * Y a (I s) := rfl

theorem multilinearSlotAction_add (s : J) (Y Z : Matrix (Fin n) (Fin n) ℚ) :
    multilinearSlotAction s (Y + Z) = multilinearSlotAction s Y + multilinearSlotAction s Z := by
  refine LinearMap.ext fun w => funext fun I => ?_
  simp only [LinearMap.add_apply, Pi.add_apply, multilinearSlotAction_apply, Matrix.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem multilinearSlotAction_smul (s : J) (c : ℚ) (Y : Matrix (Fin n) (Fin n) ℚ) :
    multilinearSlotAction s (c • Y) = c • multilinearSlotAction s Y := by
  refine LinearMap.ext fun w => funext fun I => ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, multilinearSlotAction_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

def multilinearSlotActionLinear (s : J) : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] Module.End ℚ ((J → Fin n) → ℚ) where
  toFun Y := multilinearSlotAction s Y
  map_add' := multilinearSlotAction_add s
  map_smul' := multilinearSlotAction_smul s

theorem multilinearSlotAction_zero (s : J) : multilinearSlotAction s (0 : Matrix (Fin n) (Fin n) ℚ) = 0 :=
  map_zero (multilinearSlotActionLinear (J := J) (n := n) s)

theorem multilinearSlotAction_one (s : J) : multilinearSlotAction s (1 : Matrix (Fin n) (Fin n) ℚ) = 1 := by
  refine LinearMap.ext fun w => funext fun I => ?_
  simp only [multilinearSlotAction_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Function.update_eq_self, Module.End.one_apply]

theorem multilinearSlotAction_mul (s : J) (Y Y' : Matrix (Fin n) (Fin n) ℚ) :
    multilinearSlotAction s Y * multilinearSlotAction s Y' = multilinearSlotAction s (Y' * Y) := by
  refine LinearMap.ext fun w => funext fun I => ?_
  simp only [Module.End.mul_apply, multilinearSlotAction_apply, Function.update_idem, Function.update_self,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem multilinearSlotAction_commute_of_ne {s t : J} (hst : s ≠ t) (Y Z : Matrix (Fin n) (Fin n) ℚ) :
    Commute (multilinearSlotAction s Y) (multilinearSlotAction t Z) := by
  show _ = _
  refine LinearMap.ext fun w => funext fun I => ?_
  simp only [Module.End.mul_apply, multilinearSlotAction_apply, Function.update_of_ne hst.symm,
    Function.update_of_ne hst, Function.update_comm hst, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem multilinearSlotAction_commute_of_commute (s t : J) {Y Z : Matrix (Fin n) (Fin n) ℚ} (h : Commute Y Z) :
    Commute (multilinearSlotAction s Y) (multilinearSlotAction t Z) := by
  by_cases hst : s = t
  · subst hst
    show _ = _
    rw [multilinearSlotAction_mul, multilinearSlotAction_mul, h.eq]
  · exact multilinearSlotAction_commute_of_ne hst Y Z

theorem multilinearSlotAction_pow (s : J) (Y : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    multilinearSlotAction s Y ^ k = multilinearSlotAction s (Y ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, multilinearSlotAction_one]
  | succ k ih => rw [pow_succ, ih, multilinearSlotAction_mul, ← pow_succ']

theorem aeval_multilinearSlotAction (s : J) (Y : Matrix (Fin n) (Fin n) ℚ) (p : Polynomial ℚ) :
    Polynomial.aeval (multilinearSlotAction s Y) p = multilinearSlotAction s (Polynomial.aeval Y p) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  change _ = multilinearSlotActionLinear s _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  change _ = _ • multilinearSlotAction s (Y ^ i)
  rw [multilinearSlotAction_pow]

def multilinearDerivationEnd (J : Type) [Fintype J] [DecidableEq J] (Y : Matrix (Fin n) (Fin n) ℚ) :
    Module.End ℚ ((J → Fin n) → ℚ) := ∑ s : J, multilinearSlotAction s Y

theorem der_eq_multilinearDerivationEnd (Y : Matrix (Fin n) (Fin n) ℚ) (w : (J → Fin n) → ℚ) :
    der Y w = multilinearDerivationEnd J Y w := by
  funext I
  rw [multilinearDerivationEnd, LinearMap.sum_apply, Finset.sum_apply]
  rfl

theorem multilinearDerivationEnd_add (Y Z : Matrix (Fin n) (Fin n) ℚ) :
    multilinearDerivationEnd J (Y + Z) = multilinearDerivationEnd J Y + multilinearDerivationEnd J Z := by
  simp only [multilinearDerivationEnd, multilinearSlotAction_add, Finset.sum_add_distrib]

theorem multilinearDerivationEnd_isSemisimple (Y : Matrix (Fin n) (Fin n) ℚ) (hY : Squarefree (minpoly ℚ Y)) :
    (multilinearDerivationEnd J Y).IsSemisimple := by
  have h : ∀ s : J, (multilinearSlotAction s Y).IsSemisimple := fun s =>
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hY
      (by rw [aeval_multilinearSlotAction, minpoly.aeval, multilinearSlotAction_zero])
  have key : ∀ S : Finset J, (∑ s ∈ S, multilinearSlotAction s Y).IsSemisimple := by
    intro S
    induction S using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]
      exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero
        (p := Polynomial.X) Polynomial.irreducible_X.squarefree (by simp)
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      refine Module.End.IsSemisimple.add_of_commute ?_ (h a) ih
      exact Commute.sum_right _ _ _ fun t ht =>
        multilinearSlotAction_commute_of_ne (fun hat => ha (by rwa [hat])) Y Y
  exact key Finset.univ

theorem multilinearDerivationEnd_isNilpotent (Z : Matrix (Fin n) (Fin n) ℚ) (hZ : IsNilpotent Z) :
    IsNilpotent (multilinearDerivationEnd J Z) := by
  obtain ⟨k, hk⟩ := hZ
  refine Commute.isNilpotent_sum (fun s _ => ⟨k, ?_⟩) (fun s t _ _ => multilinearSlotAction_commute_of_commute s t
    (Commute.refl Z))
  rw [multilinearSlotAction_pow, hk, multilinearSlotAction_zero]

theorem multilinearDerivationEnd_commute {Y Z : Matrix (Fin n) (Fin n) ℚ} (h : Commute Y Z) :
    Commute (multilinearDerivationEnd J Y) (multilinearDerivationEnd J Z) :=
  Commute.sum_left _ _ _ fun s _ => Commute.sum_right _ _ _ fun t _ => multilinearSlotAction_commute_of_commute s t h

theorem der_jordan_parts_kernel_and_invariant_submodule (X Y Z : Matrix (Fin n) (Fin n) ℚ) (hX : X = Y + Z) (hZ : IsNilpotent Z)
    (hY : Squarefree (minpoly ℚ Y)) (hYZ : Commute Y Z) :
    (∀ w : (J → Fin n) → ℚ, der X w = 0 → der Y w = 0 ∧ der Z w = 0) ∧
      ∀ W : Submodule ℚ ((J → Fin n) → ℚ), (∀ w ∈ W, der X w ∈ W) →
        ∀ w ∈ W, der Y w ∈ W ∧ der Z w ∈ W := by
  have hDY := multilinearDerivationEnd_isSemisimple (J := J) Y hY
  have hDZ := multilinearDerivationEnd_isNilpotent (J := J) Z hZ
  have hc : Commute (multilinearDerivationEnd J Z) (multilinearDerivationEnd J Y) := (multilinearDerivationEnd_commute hYZ).symm
  have hDX : multilinearDerivationEnd J Z + multilinearDerivationEnd J Y = multilinearDerivationEnd J X := by rw [hX, multilinearDerivationEnd_add, add_comm]
  obtain ⟨n', hn'm, s', hs'm, hn', hs', hf⟩ := (multilinearDerivationEnd J X).exists_isNilpotent_isSemisimple
  have hc' : Commute n' s' := Algebra.commute_of_mem_adjoin_singleton_of_commute hs'm
    (Algebra.commute_of_mem_adjoin_self hn'm).symm
  obtain ⟨hn_eq, hs_eq⟩ :=
    Module.End.isNilpotent_isSemisimple_unique hDZ hDY hn' hs' hc hc' (hDX.trans hf)
  have inv : ∀ a ∈ Algebra.adjoin ℚ {multilinearDerivationEnd J X}, ∀ W : Submodule ℚ ((J → Fin n) → ℚ),
      (∀ w ∈ W, multilinearDerivationEnd J X w ∈ W) → ∀ w ∈ W, a w ∈ W := by
    intro a ha W hW
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact hW
    | algebraMap r =>
      intro w hw
      rw [Module.algebraMap_end_apply]
      exact W.smul_mem r hw
    | add x y _ _ hx hy =>
      intro w hw
      rw [LinearMap.add_apply]
      exact W.add_mem (hx w hw) (hy w hw)
    | mul x y _ _ hx hy =>
      intro w hw
      rw [Module.End.mul_apply]
      exact hx _ (hy w hw)
  have invYZ : ∀ W : Submodule ℚ ((J → Fin n) → ℚ), (∀ w ∈ W, multilinearDerivationEnd J X w ∈ W) →
      ∀ w ∈ W, multilinearDerivationEnd J Y w ∈ W ∧ multilinearDerivationEnd J Z w ∈ W := fun W hW w hw => by
    rw [hs_eq, hn_eq]
    exact ⟨inv s' hs'm W hW w hw, inv n' hn'm W hW w hw⟩
  refine ⟨fun w hw0 => ?_, fun W hW w hw => ?_⟩
  · rw [der_eq_multilinearDerivationEnd] at hw0
    rw [der_eq_multilinearDerivationEnd, der_eq_multilinearDerivationEnd]
    have hWX : ∀ v ∈ Submodule.span ℚ {w}, multilinearDerivationEnd J X v ∈ Submodule.span ℚ {w} := by
      intro v hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [map_smul, hw0, smul_zero]
      exact Submodule.zero_mem _
    obtain ⟨c, hcY⟩ := Submodule.mem_span_singleton.mp
      (invYZ _ hWX w (Submodule.mem_span_singleton_self w)).1
    have hZw : multilinearDerivationEnd J Z w = (-c) • w := by
      rw [← hDX, LinearMap.add_apply, ← hcY] at hw0
      rw [neg_smul, eq_neg_iff_add_eq_zero]
      exact hw0
    have hpow : ∀ k : ℕ, (multilinearDerivationEnd J Z ^ k) w = (-c) ^ k • w := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hZw, smul_smul, ← pow_succ]
    obtain ⟨k, hk⟩ := hDZ
    have h0 := hpow k
    rw [hk, LinearMap.zero_apply] at h0
    rcases smul_eq_zero.mp h0.symm with h1 | h1
    · have hc0 : c = 0 := neg_eq_zero.mp (pow_eq_zero_iff'.mp h1).1
      rw [hZw, ← hcY, hc0, neg_zero, zero_smul]
      exact ⟨rfl, rfl⟩
    · rw [h1, map_zero, map_zero]
      exact ⟨rfl, rfl⟩
  · have hW' : ∀ v ∈ W, multilinearDerivationEnd J X v ∈ W := fun v hv => by
      rw [← der_eq_multilinearDerivationEnd]
      exact hW v hv
    rw [der_eq_multilinearDerivationEnd, der_eq_multilinearDerivationEnd]
    exact invYZ W hW' w hw

end lmC14

theorem jordan_der (X : Matrix (Fin n) (Fin n) ℚ) : ∃ Y Z : Matrix (Fin n) (Fin n) ℚ,
    X = Y + Z ∧ IsNilpotent Z ∧ Squarefree (minpoly ℚ Y) ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J],
        (∀ w : (J → Fin n) → ℚ, der X w = 0 → der Y w = 0 ∧ der Z w = 0) ∧
        ∀ W : Submodule ℚ ((J → Fin n) → ℚ), (∀ w ∈ W, der X w ∈ W) →
          ∀ w ∈ W, der Y w ∈ W ∧ der Z w ∈ W := by
  let e : Matrix (Fin n) (Fin n) ℚ ≃ₐ[ℚ] Module.End ℚ (Fin n → ℚ) := Matrix.toLinAlgEquiv'
  obtain ⟨n0, hn0m, s0, hs0m, hn0, hs0, hX⟩ := (e X).exists_isNilpotent_isSemisimple
  have hc : Commute s0 n0 := Algebra.commute_of_mem_adjoin_singleton_of_commute hn0m
    (Algebra.commute_of_mem_adjoin_self hs0m).symm
  have hXYZ : X = e.symm s0 + e.symm n0 := by
    rw [← map_add, add_comm, ← hX, AlgEquiv.symm_apply_apply]
  have hsq : Squarefree (minpoly ℚ (e.symm s0)) := by
    rw [minpoly.algEquiv_eq]
    exact hs0.minpoly_squarefree
  refine ⟨e.symm s0, e.symm n0, hXYZ, hn0.map e.symm, hsq, fun J _ _ => ?_⟩
  exact der_jordan_parts_kernel_and_invariant_submodule X _ _ hXYZ (hn0.map e.symm) hsq (hc.map e.symm)

end MumfordTateTateForms
