import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.PolynomialDivision

open Matrix Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_res
open GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet.ColumnDeterminantExpansion

variable {R : Type} [Ring R] [Algebra ℂ R]

def rdN (j : ℕ) (A : ℕ → ℕ → R) : R := rdt fun a b : Fin j => A a b

theorem rowDetNat_succ (j : ℕ) (A : ℕ → ℕ → R) : rdN (j + 1) A = ∑ b ∈ Finset.range (j + 1),
    A 0 b * (((-1 : ℤ) ^ b) • rdN j fun a c => A (a + 1) (if c < b then c else c + 1)) := by
  rw [rdN, RowDeterminantRow.main, ← Fin.sum_univ_eq_sum_range (fun b => A 0 b * (((-1 : ℤ) ^ b) • rdN j fun a c => A (a + 1) (if c < b then c else c + 1)))]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold rdN
  congr 3
  funext a c
  congr 1
  unfold Fin.succAbove
  by_cases h : c.val < b.val
  · rw [if_pos h, if_pos (by exact h)]; rfl
  · rw [if_neg h, if_neg (by exact h)]; rfl

theorem rowDetNat_congr {j : ℕ} {A B : ℕ → ℕ → R} (h : ∀ a < j, ∀ b < j, A a b = B a b) : rdN j A = rdN j B := by
  unfold rdN; congr 1; funext a b; exact h _ a.2 _ b.2

theorem block (I : Submodule ℂ R) (hI : ∀ x ∈ I, ∀ r, x * r ∈ I) (k p : ℕ) : ∀ A : ℕ → ℕ → R,
    (∀ a < p, ∀ b, p ≤ b → b < p + k → A a b ∈ I) → (∀ a < p, ∀ b < p, ∀ x ∈ I, A a b * x ∈ I) →
    rdN (p + k) A - rdN p A * rdN k (fun a c => A (p + a) (p + c)) ∈ I := by
  induction p with
  | zero => intro A _ _; rw [Nat.zero_add, show rdN 0 A = 1 by simp [rdN, rdt]]; simp
  | succ p ih =>
    intro A h1 h2
    rw [show p + 1 + k = p + k + 1 by omega, rowDetNat_succ, rowDetNat_succ, show p + k + 1 = p + 1 + k by omega, Finset.sum_range_add,
      Finset.sum_mul, add_sub_right_comm, ← Finset.sum_sub_distrib]
    refine I.add_mem (I.sum_mem fun b hb => ?_) (I.sum_mem fun b hb => hI _ (h1 0 (by omega) _ (by omega) (by simpa using hb)) _)
    have hb' := Finset.mem_range.1 hb
    rw [mul_assoc, ← mul_sub, smul_mul_assoc, ← smul_sub]
    refine h2 0 (by omega) b hb' _ (zsmul_mem ?_ _)
    have := ih (fun a c => A (a + 1) (if c < b then c else c + 1))
      (fun a ha c hc hc' => by rw [if_neg (by omega)]; exact h1 _ (by omega) _ (by omega) (by omega))
      (fun a ha c hc => h2 _ (by omega) _ (by split_ifs <;> omega))
    have e : (fun a c => A (p + 1 + a) (p + 1 + c)) = fun a c => A (p + a + 1) (if p + c < b then p + c else p + c + 1) := by
      funext a c; rw [if_neg (by omega)]; congr 1 <;> omega
    rw [e]; exact this

def AA (E : ℕ → ℕ → R) (j : ℕ) (u : ℂ) (i i' : ℕ) : R :=
  E (j - (i' + 1)) (j - (i + 1)) + if i = i' then algebraMap ℂ R (u + ((j : ℂ) - 1) / 2 - i) else 0
def Bd (E : ℕ → ℕ → R) (p j : ℕ) (u : ℂ) : R := rdN p (AA E j u)
def RestrictedGenerators (E : ℕ → ℕ → R) (j : ℕ) (a b : Fin j) : R := E a b

theorem cdet_Er_eq_Bd {E : ℕ → ℕ → R} {j : ℕ} (h : SatisfiesGlRelations₂ (RestrictedGenerators E j)) (u : ℂ) : capelliDeterminant (RestrictedGenerators E j) u = Bd E j j u := by
  rw [cdet_eq_rdt_rev h, Bd, rdN]
  congr 1; funext a b
  simp only [ShiftedMatrixEntry, AA, RestrictedGenerators, Fin.val_rev, Fin.rev_inj, Fin.ext_iff]
  congr 1
  exact if_congr (by omega) rfl rfl

theorem SatisfiesGlRelations₂.le {E : ℕ → ℕ → R} {j n : ℕ} (h : SatisfiesGlRelations₂ (RestrictedGenerators E n)) (hj : j ≤ n) : SatisfiesGlRelations₂ (RestrictedGenerators E j) := by
  intro a b c d
  have := h (a.castLE hj) (b.castLE hj) (c.castLE hj) (d.castLE hj)
  simpa [RestrictedGenerators] using this

theorem Bd_map {T : Type} [Ring T] [Algebra ℂ T] (ψ : R →ₐ[ℂ] T) (E : ℕ → ℕ → R) (p j : ℕ) (u : ℂ) :
    ψ (Bd E p j u) = Bd (fun a b => ψ (E a b)) p j u := by
  simp [Bd, rdN, rdt, AA, map_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite ψ]

theorem Bd_pol [Nontrivial R] (E : ℕ → ℕ → R) (p j : ℕ) (v : ℂ) : ∃ q : R[X], q.Monic ∧ q.natDegree = p ∧ ∀ u, ev u q = Bd E p j (u + v) := by
  obtain ⟨D, h1, h2⟩ := RowDeterminantPolynomiality.main R p fun a b => AA E j v a b
  have hc : (∑ i ∈ Finset.range (p + 1), monomial i (D i)).coeff p = 1 := by
    simp [finsetSum_coeff, coeff_monomial, h1]
  have hd : (∑ i ∈ Finset.range (p + 1), monomial i (D i)).natDegree ≤ p :=
    natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans (by simpa [Nat.lt_succ_iff] using hi)
  refine ⟨∑ i ∈ Finset.range (p + 1), monomial i (D i), monic_of_natDegree_le_of_coeff_eq_one p hd hc,
    natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [hc]; exact one_ne_zero), fun u => ?_⟩
  have e : Bd E p j (u + v) = rdt fun a b : Fin p => AA E j v a b + if a = b then algebraMap ℂ R u else 0 := by
    unfold Bd rdN; congr 1; funext a b
    simp only [AA, Fin.ext_iff]
    split_ifs
    · rw [add_assoc (E _ _), ← map_add]; congr 2; ring
    · simp
  rw [e, h2 _ fun _ _ => Algebra.commutes _ _, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, ev_C, ev_X, ← map_pow, Algebra.commutes]

theorem AA_add_index_eq_shift (E : ℕ → ℕ → R) (p k : ℕ) (u : ℂ) : (fun a c => AA E (p + k) u (p + a) (p + c)) = AA E k (u - p / 2) := by
  funext a c
  simp only [AA, Nat.add_left_cancel_iff]
  congr 2
  · omega
  · omega
  · congr 1; push_cast; ring

variable (R) in
def Idealiser (I : Submodule ℂ R) : Subalgebra ℂ R where
  carrier := {s | ∀ x ∈ I, s * x ∈ I}
  mul_mem' := fun ha hb x hx => by rw [mul_assoc]; exact ha _ (hb x hx)
  add_mem' := fun ha hb x hx => by rw [add_mul]; exact I.add_mem (ha x hx) (hb x hx)
  algebraMap_mem' := fun c x hx => by rw [← Algebra.smul_def]; exact I.smul_mem c hx

def phi (I : Submodule ℂ R) : Idealiser R I →ₐ[ℂ] Module.End ℂ (R ⧸ I) where
  toFun s := I.mapQ I (LinearMap.mulLeft ℂ s.1) s.2
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]; rfl
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_mul]; rfl
  commutes' c := by ext; simp [← Algebra.smul_def]

theorem phi_zero (I : Submodule ℂ R) (hI : ∀ x ∈ I, ∀ r, x * r ∈ I) (s : Idealiser R I) : phi I s = 0 ↔ s.1 ∈ I := by
  constructor
  · intro h
    have := congrArg (fun A => A (I.mkQ 1)) h
    have h2 : Submodule.Quotient.mk (p := I) (s.1 * 1) = 0 := this
    simpa using h2
  · intro h
    ext r
    exact (Submodule.Quotient.mk_eq_zero I).2 (hI _ h r)

theorem comm_Bd (x : R) (E : ℕ → ℕ → R) (p j : ℕ) (u : ℂ) (h : ∀ a < p, ∀ b < p, Commute x (E (j - (a + 1)) (j - (b + 1)))) :
    Commute x (Bd E p j u) := by
  refine commute_rowDet (A := fun a b : Fin p => AA E j u a b) _ fun a b => (h _ b.2 _ a.2).add_right ?_
  split_ifs
  · exact (Algebra.commutes _ _).symm
  · exact Commute.zero_right _

theorem mem_Bd (S : Subalgebra ℂ R) (E : ℕ → ℕ → R) (p j : ℕ) (u : ℂ) (h : ∀ a < p, ∀ b < p, E (j - (a + 1)) (j - (b + 1)) ∈ S) :
    Bd E p j u ∈ S := by
  refine S.sum_mem fun σ _ => zsmul_mem (S.list_prod_mem fun y hy => ?_) _
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
  refine S.add_mem (h _ (σ a).2 _ a.2) ?_
  split_ifs
  · exact S.algebraMap_mem _
  · exact S.zero_mem

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_res
