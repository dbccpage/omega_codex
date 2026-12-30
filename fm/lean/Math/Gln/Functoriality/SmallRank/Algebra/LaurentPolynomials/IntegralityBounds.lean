import Gln.Functoriality.SmallRank.Statements.SatoTate.GaloisData
section
open Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentRootBounds

def RecurrenceValue {B : Type} [CommRing B] (f : B[X]) (b : ℕ → B) (j : ℕ) : B := f.sum fun l c => c * b (j + l)

section
variable {B : Type} [CommRing B]

theorem kills_iff (f : B[X]) (b : ℕ → B) : Kills f b ↔ ∀ j, RecurrenceValue f b j = 0 := Iff.rfl

theorem recurrenceValue_add (f g : B[X]) (b : ℕ → B) (j : ℕ) : RecurrenceValue (f + g) b j = RecurrenceValue f b j + RecurrenceValue g b j :=
  sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem recurrenceOp_monomial (k : ℕ) (c : B) (b : ℕ → B) (j : ℕ) : RecurrenceValue (monomial k c) b j = c * b (j + k) :=
  sum_monomial_index _ _ (zero_mul _)

theorem recurrenceOp_map {B' : Type} [CommRing B'] (h : B →+* B') (f : B[X]) (b : ℕ → B) (j : ℕ) :
    RecurrenceValue (f.map h) (fun i => h (b i)) j = h (RecurrenceValue f b j) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, recurrenceValue_add, recurrenceValue_add, hp, hq, map_add]
  | monomial k c => rw [Polynomial.map_monomial, recurrenceOp_monomial, recurrenceOp_monomial, map_mul]

theorem recurrenceOp_X_mul (f : B[X]) (b : ℕ → B) (j : ℕ) : RecurrenceValue (X * f) b j = RecurrenceValue f b (j + 1) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, recurrenceValue_add, recurrenceValue_add, hp, hq]
  | monomial k c =>
    rw [X_mul_monomial, recurrenceOp_monomial, recurrenceOp_monomial]
    congr 2; omega

theorem recurrenceOp_C_mul (c : B) (f : B[X]) (b : ℕ → B) (j : ℕ) : RecurrenceValue (C c * f) b j = c * RecurrenceValue f b j := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, recurrenceValue_add, recurrenceValue_add, hp, hq, mul_add]
  | monomial k d => rw [C_mul_monomial, recurrenceOp_monomial, recurrenceOp_monomial, mul_assoc]

theorem recurrenceOp_X_sub_C_mul (x : B) (f : B[X]) (b : ℕ → B) (j : ℕ) :
    RecurrenceValue ((X - C x) * f) b j = RecurrenceValue f b (j + 1) - x * RecurrenceValue f b j := by
  rw [sub_mul, sub_eq_add_neg, ← neg_mul, ← C_neg, recurrenceValue_add, recurrenceOp_X_mul, recurrenceOp_C_mul, neg_mul, ← sub_eq_add_neg]

end

end LaurentRootBounds
end SchurFunctorLifts
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentRootBounds

variable {A L : Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L]

theorem alg [IsNoetherianRing A] [IsIntegrallyClosed A] (hinj : Function.Injective (algebraMap A L))
    (P : A[X]) (ξ : L) (hP : P ≠ 0) (hξ : aeval ξ P = 0) (a : ℕ → A) (ha : Kills P a)
    (hmin : ∀ Q : L[X], Q ≠ 0 → Kills Q (fun j => algebraMap A L (a j)) → P.natDegree ≤ Q.natDegree) :
    IsIntegral A ξ ∧ ∃ N : A, N ≠ 0 ∧ ∀ (e : A →+* ℂ) (η : ℂ), e N ≠ 0 → (minpoly A ξ).eval₂ e η = 0 →
      ∃ γ : ℂ, γ ≠ 0 ∧ ∃ f : ℂ[X], ∀ j, γ * η ^ j = RecurrenceValue f (fun i => e (a i)) j := by
  set S := Algebra.adjoin A ({ξ} : Set L) with hS
  let x : S := ⟨ξ, Algebra.self_mem_adjoin_singleton A ξ⟩
  let o := algebraMap A S
  let v : S →+* L := S.val.toRingHom
  have hvo : ∀ c, v (o c) = algebraMap A L c := fun c => rfl
  have hv : Function.Injective v := Subtype.val_injective
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).2 hinj
  have : Module.IsTorsionFree A L := inferInstance
  have ho : Function.Injective o := fun c d h => hinj (by rw [← hvo, ← hvo, h])
  have hroot : (P.map o).IsRoot x := by
    rw [IsRoot, eval_map_algebraMap]; apply Subtype.ext
    rw [Polynomial.aeval_subalgebra_coe, ZeroMemClass.coe_zero]; exact hξ
  obtain ⟨Q0, hQ0⟩ := dvd_iff_isRoot.2 hroot
  have hQZeroNe : Q0 ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ0
    exact hP ((Polynomial.map_eq_zero_iff ho).1 hQ0)
  let g : ℕ → S := fun j => RecurrenceValue Q0 (fun i => o (a i)) j
  have hg : ∀ j, g (j + 1) = x * g j := fun j => by
    have h1 := recurrenceOp_map o P a j
    rw [show RecurrenceValue P a j = 0 from ha j, map_zero, hQ0, recurrenceOp_X_sub_C_mul] at h1
    exact (sub_eq_zero.1 h1)
  have hgj : ∀ j, g j = x ^ j * g 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [hg, ih, pow_succ]; ring
  have hdeg : P.natDegree = Q0.natDegree + 1 := by
    rw [← natDegree_map_eq_of_injective ho P, hQ0, natDegree_mul (X_sub_C_ne_zero x) hQZeroNe,
      natDegree_X_sub_C]; ring
  have hg0 : g 0 ≠ 0 := by
    intro h0
    have hk : Kills (Q0.map v) (fun j => algebraMap A L (a j)) := fun j => by
      have h1 := recurrenceOp_map v Q0 (fun i => o (a i)) j
      simp only [hvo] at h1
      rw [RecurrenceValue] at h1; rw [h1]
      show v (g j) = 0
      rw [hgj, h0, mul_zero, map_zero]
    have := hmin _ ((Polynomial.map_ne_zero_iff hv).2 hQZeroNe) hk
    rw [natDegree_map_eq_of_injective hv, hdeg] at this
    omega
  let Nm : Submodule A S := Submodule.span A (Set.range g)
  let Mf : Submodule A S := Submodule.span A (↑(Q0.support.image Q0.coeff) : Set S)
  have hgM : ∀ j, g j ∈ Mf := fun j => by
    show Q0.sum (fun l c => c * o (a (j + l))) ∈ Mf
    rw [Polynomial.sum_def]
    refine Submodule.sum_mem _ fun l hl => ?_
    rw [mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hl)))
  have hNM : Nm ≤ Mf := Submodule.span_le.2 (Set.range_subset_iff.2 hgM)
  have hMf : Mf.FG := ⟨_, rfl⟩
  have : IsNoetherian A Mf := isNoetherian_of_fg_of_noetherian Mf hMf
  have hNfg : Nm.FG := Submodule.FG.of_le_of_isNoetherian hNM
  have hN0 : Nm ≠ ⊥ := fun h => hg0 (by
    have : g 0 ∈ Nm := Submodule.subset_span ⟨0, rfl⟩
    rw [h] at this; exact (Submodule.mem_bot A).1 this)
  have hstab : ∀ m ∈ Nm, x • m ∈ Nm := by
    have : Nm ≤ Nm.comap (LinearMap.mulLeft A x) := Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      show x * g j ∈ Nm
      rw [← hg]; exact Submodule.subset_span ⟨j + 1, rfl⟩)
    intro m hm; exact this hm
  have hxi : IsIntegral A x := isIntegral_of_smul_mem_submodule Nm hN0 hNfg x hstab
  have hξi : IsIntegral A ξ := hxi.map S.val
  refine ⟨hξi, ?_⟩
  have hSi : Algebra.IsIntegral A S := Algebra.IsIntegral.adjoin (by
    intro y hy; rw [Set.mem_singleton_iff.1 hy]; exact hξi)
  have hcb := Ideal.comap_ne_bot_of_integral_mem (R := A) hg0 (Ideal.mem_span_singleton_self (g 0))
    (Algebra.IsIntegral.isIntegral (R := A) (g 0))
  obtain ⟨N, hNm, hN⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcb
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hNm)
  refine ⟨N, hN, fun e η heN hη => ?_⟩
  let χ : S →+* ℂ := (AdjoinRoot.lift e η hη).comp (minpoly.equivAdjoin hξi).symm.toRingEquiv.toRingHom
  have hχo : ∀ c, χ (o c) = e c := fun c => by
    show AdjoinRoot.lift e η hη ((minpoly.equivAdjoin hξi).symm (algebraMap A S c)) = e c
    rw [AlgEquiv.commutes]; exact AdjoinRoot.lift_of hη
  have hχx : χ x = η := by
    have : (minpoly.equivAdjoin hξi).symm x = AdjoinRoot.root (minpoly A ξ) := by
      rw [AlgEquiv.symm_apply_eq, minpoly.coe_equivAdjoin]
      exact Subtype.ext (AdjoinRoot.Minpoly.coe_toAdjoin_mk_X (R := A) (x := ξ)).symm
    show AdjoinRoot.lift e η hη ((minpoly.equivAdjoin hξi).symm x) = η
    rw [this, AdjoinRoot.lift_root]
  refine ⟨χ (g 0), fun h0 => heN ?_, Q0.map χ, fun j => ?_⟩
  · rw [← hχo, ← hh, map_mul, h0, mul_zero]
  · have h1 := recurrenceOp_map χ Q0 (fun i => o (a i)) j
    simp only [hχo] at h1
    rw [h1]
    show χ (g 0) * η ^ j = χ (g j)
    rw [hgj j, map_mul, map_pow, hχx, mul_comm]

end LaurentRootBounds
end SchurFunctorLifts
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentRootBounds

theorem norm_recurrenceValue_le (f : ℂ[X]) (b : ℕ → ℂ) (C ε : ℝ) (hb : ∀ j, ‖b j‖ ≤ C * (1 + ε) ^ j) (j : ℕ) :
    ‖RecurrenceValue f b j‖ ≤ (1 + ε) ^ j * ∑ l ∈ f.support, ‖f.coeff l‖ * (C * (1 + ε) ^ l) := by
  unfold RecurrenceValue
  rw [Polynomial.sum_def, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul]
  calc ‖f.coeff l‖ * ‖b (j + l)‖ ≤ ‖f.coeff l‖ * (C * (1 + ε) ^ (j + l)) :=
        mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    _ = (1 + ε) ^ j * (‖f.coeff l‖ * (C * (1 + ε) ^ l)) := by rw [pow_add]; ring

theorem le_of_rec {γ η : ℂ} (hγ : γ ≠ 0) {D r : ℝ} (hr : 0 < r)
    (h : ∀ j : ℕ, ‖γ‖ * ‖η‖ ^ j ≤ r ^ j * D) : ‖η‖ ≤ r := by
  by_contra hlt
  push Not at hlt
  have h1 : 1 < ‖η‖ / r := (one_lt_div hr).2 hlt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (D / ‖γ‖) h1
  have hg : 0 < ‖γ‖ := norm_pos_iff.2 hγ
  rw [div_pow, lt_div_iff₀ (pow_pos hr j)] at hj
  have h2 : ‖η‖ ^ j ≤ r ^ j * D / ‖γ‖ := by
    rw [le_div_iff₀ hg]; linarith [h j]
  have h3 : D / ‖γ‖ * r ^ j = r ^ j * D / ‖γ‖ := by ring
  linarith

theorem prod_lb (s : Multiset ℂ) (z : ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ y ∈ s, δ ≤ ‖z - y‖) :
    δ ^ Multiset.card s ≤ ‖(s.map fun y => z - y).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ, mul_comm]
    exact mul_le_mul (h y (Multiset.mem_cons_self _ _))
      (ih fun y' hy' => h y' (Multiset.mem_cons_of_mem hy')) (by positivity) (norm_nonneg _)

theorem eval_lb (f : ℂ[X]) (hf : f.Monic) (z : ℂ) (ρ δ : ℝ) (hδ : 0 ≤ δ) (hz : ρ + δ ≤ ‖z‖)
    (hr : ∀ y ∈ f.roots, ‖y‖ ≤ ρ) : δ ^ f.natDegree ≤ ‖f.eval z‖ := by
  have hc : Multiset.card f.roots = f.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf hc
  have e : (eval z ∘ fun a : ℂ => (X - C a : ℂ[X])) = fun y : ℂ => z - y := by
    funext y; simp
  have h2 : f.eval z = (f.roots.map fun y : ℂ => z - y).prod := by
    conv_lhs => rw [← hp]
    rw [eval_multiset_prod, Multiset.map_map, e]
  rw [h2, ← hc]
  refine prod_lb _ z δ hδ fun y hy => ?_
  have h3 := hr y hy
  have h4 := norm_sub_norm_le z y
  linarith

end LaurentRootBounds
end SchurFunctorLifts
end
end
