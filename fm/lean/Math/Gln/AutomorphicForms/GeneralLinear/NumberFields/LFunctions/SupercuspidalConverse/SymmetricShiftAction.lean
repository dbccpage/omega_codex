import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.Steps

open MvPolynomial
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Converse.HeckeLaurentPolynomials
variable {m : ℕ}

def sh : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Module.End ℂ ((Fin m → ℤ) → ℂ) := AddMonoidAlgebra.lift ℂ _ _
  { toFun := fun κ => LinearMap.funLeft ℂ ℂ fun l i => l i + (κ.toAdd i : ℕ)
    map_one' := by ext A l; simp [LinearMap.funLeft]
    map_mul' := fun a b => by ext A l; simp [LinearMap.funLeft, add_assoc] }

lemma sh_mon (κ : Fin m →₀ ℕ) (c : ℂ) (A l) : sh (monomial κ c) A l = c * A fun i => l i + κ i := by
  rw [← single_eq_monomial, sh, AddMonoidAlgebra.lift_single]; rfl

lemma shift_esymm₂ (i : ℕ) (A l) : sh (esymm (Fin m) ℂ i) A l = ∑ I ∈ Finset.powersetCard i Finset.univ, A fun j => l j + if j ∈ I then 1 else 0 := by
  rw [esymm_eq_sum_monomial, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [sh_mon, one_mul]
  congr 1
  funext j
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma alternating_shift_esymm (i : ℕ) {A : (Fin m → ℤ) → ℂ} (h : Alt A) : Alt (sh (esymm (Fin m) ℂ i) A) := fun σ l => by
  rw [shift_esymm₂, shift_esymm₂, Finset.mul_sum]
  refine Finset.sum_equiv σ.finsetCongr (by simp) fun I _ => ?_
  rw [← h σ]
  congr 1
  funext j
  simp

lemma alt_zero {A : (Fin m → ℤ) → ℂ} (h : Alt A) {l : Fin m → ℤ} (hl : Antitone l) (I : Finset (Fin m))
    (hI : ¬Antitone fun j => l j + if j ∈ I then 1 else 0) : A ((fun j => l j + if j ∈ I then 1 else 0) + rho m) = 0 := by
  cases m with
  | zero => exact (hI (Subsingleton.antitone _)).elim
  | succ n =>
    rw [Fin.antitone_iff_succ_le] at hI hl
    push Not at hI
    obtain ⟨a, ha⟩ := hI
    have := hl a
    set x := (fun j => l j + if j ∈ I then 1 else 0) + rho (n + 1) with hx
    have e : x a.castSucc = x a.succ := by
      simp only [hx, rho, Pi.add_apply, Fin.val_succ, Fin.val_castSucc]
      split_ifs at ha ⊢ <;> omega
    have e' := h (Equiv.swap a.castSucc a.succ) x
    rw [Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne, show x ∘ Equiv.swap a.castSucc a.succ = x from funext fun j => Equiv.apply_swap_eq_self e j] at e'
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at e'
    linear_combination e' / 2

lemma isHomogeneous_esymm (i : ℕ) : (esymm (Fin m) ℂ i).IsHomogeneous i := by
  refine IsHomogeneous.sum _ _ _ fun I hI => ?_
  simpa [(Finset.mem_powersetCard.1 hI).2] using IsHomogeneous.prod I (fun j => (X j : MvPolynomial (Fin m) ℂ)) (fun _ => 1) fun j _ => isHomogeneous_X _ j

lemma gen (R : ℕ → MvPolynomial (Fin m) ℂ → Prop) (h0 : ∀ d, R d 0) (ha : ∀ d p p', R d p → R d p' → R d (p + p')) (hc : ∀ c, R 0 (C c))
    (hm : ∀ d d' p p', R d p → R d' p' → R (d + d') (p * p')) (he : ∀ i ≤ m, R i (esymm (Fin m) ℂ i))
    {p : MvPolynomial (Fin m) ℂ} {d : ℕ} (hs : p.IsSymmetric) (hd : p.IsHomogeneous d) : R d p := by
  let S : Submonoid (MvPolynomial (Fin m) ℂ) :=
    { carrier := {p | ∃ d, p.IsHomogeneous d ∧ R d p}
      one_mem' := ⟨0, isHomogeneous_C _ 1, hc 1⟩
      mul_mem' := fun ⟨_, a, a'⟩ ⟨_, b, b'⟩ => ⟨_, a.mul b, hm _ _ _ _ a' b'⟩ }
  obtain ⟨r, e⟩ := (esymmAlgHom_fin_bijective ℂ m).2 ⟨p, hs⟩
  rw [← homogeneousComponent_eq_self hd, show p = _ from (congrArg Subtype.val e).symm, esymmAlgHom_apply]
  clear e
  induction r using MvPolynomial.induction_on' with
  | monomial u a =>
    obtain ⟨d', h, h'⟩ : aeval (fun i : Fin m ↦ esymm (Fin m) ℂ (i + 1)) (monomial u a) ∈ S := by
      rw [aeval_monomial]
      exact S.mul_mem ⟨0, isHomogeneous_C _ a, hc a⟩ (S.prod_mem fun i _ => S.pow_mem ⟨_, isHomogeneous_esymm _, he _ i.2⟩ _)
    rw [homogeneousComponent_of_mem h]
    split_ifs with e
    · exact e ▸ h'
    · exact h0 d
  | add a b h h' => rw [map_add, map_add]; exact ha _ _ _ h h'

lemma laurent {p : (Fin m → ℤ) →₀ ℂ} (h : Sym0 p) : ∃ (N : ℕ) (P : MvPolynomial (Fin m) ℂ), P.IsSymmetric ∧ P.IsHomogeneous (m * N) ∧
    (∀ α : Fin m → ℂ, (∀ i, α i ≠ 0) → (∏ i, α i)⁻¹ ^ N * eval α P = val p α) ∧ ∀ A l, sh P A (fun i => l i - N) = p.sum fun κ c => c * A (l + κ) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ κ ∈ p.support, ∀ i, 0 ≤ κ i + N := ⟨p.support.sup fun κ => Finset.univ.sup fun i => (κ i).natAbs, fun κ hκ i => by
    have := (Finset.le_sup (f := fun i => (κ i).natAbs) (Finset.mem_univ i)).trans (Finset.le_sup (f := fun κ : Fin m → ℤ => Finset.univ.sup fun i => (κ i).natAbs) hκ)
    omega⟩
  let t (κ : Fin m → ℤ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (κ i + N).toNat
  have ht : ∀ κ ∈ p.support, ∀ i, (t κ i : ℤ) = κ i + N := fun κ hκ i => Int.toNat_of_nonneg (hN κ hκ i)
  refine ⟨N, ∑ κ ∈ p.support, monomial (t κ) (p κ), fun σ => ?_, IsHomogeneous.sum _ _ _ fun κ hκ => isHomogeneous_monomial _ ?_, fun α hα => ?_, fun A l => ?_⟩
  · rw [map_sum]
    have e : ∀ κ, p (σ.arrowCongr (.refl ℤ) κ) = p κ := fun κ => h.1 σ.symm κ
    refine Finset.sum_equiv (σ.arrowCongr (.refl ℤ)) (fun κ => by simp only [Finsupp.mem_support_iff, e]) fun κ _ => ?_
    rw [rename_monomial, e]
    congr 2
    ext j
    rw [Finsupp.mapDomain_equiv_apply]
    rfl
  · zify
    simp [Finsupp.degree_eq_sum, ht κ hκ, Finset.sum_add_distrib, h.2 κ hκ]
  · rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), mul_left_comm, ← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    rw [← zpow_natCast (α i), ht κ hκ, zpow_add₀ (hα i), zpow_natCast, inv_pow, mul_comm, mul_inv_cancel_right₀ (pow_ne_zero _ (hα i))]
  · rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [sh_mon]
    congr 2
    funext i
    rw [ht κ hκ, Pi.add_apply]
    ring

end GeneralLinearForms.Converse.HeckeLaurentPolynomials
