import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.HermiteNormalForm.ResidueRepresentatives

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteNormalFormCosets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ}

structure Tr (π : Fin n → kv v) (M : Matrix (Fin n) (Fin n) (kv v)) : Prop where
  low : ∀ a b, b < a → M a b = 0
  dia : ∀ a, M a a = π a
  int : ∀ a b, ‖M a b‖ ≤ 1

def rw0 (a₀ : Fin n) (t : Fin n → kv v) : Matrix (Fin n) (Fin n) (kv v) := of fun a b => if a = a₀ ∧ a₀ < b then t b else 0

theorem mul_singleRowMatrix_apply (M : Matrix (Fin n) (Fin n) (kv v)) (a₀ : Fin n) (t : Fin n → kv v) (a b : Fin n) :
    (M * rw0 v a₀ t) a b = if a₀ < b then M a a₀ * t b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a₀]
  · simp [rw0]
  · intro c _ hc
    simp [rw0, hc]
  · simp

theorem singleRowMatrix_mul_singleRowMatrix (a₀ : Fin n) (t t' : Fin n → kv v) : rw0 v a₀ t * rw0 v a₀ t' = 0 := by
  ext a b
  rw [mul_singleRowMatrix_apply]
  simp [rw0]

def el (a₀ : Fin n) (t : Fin n → kv v) : GL (Fin n) (kv v) :=
  ⟨1 + rw0 v a₀ t, 1 - rw0 v a₀ t,
    by
      have h := singleRowMatrix_mul_singleRowMatrix v a₀ t t
      calc (1 + rw0 v a₀ t) * (1 - rw0 v a₀ t) = 1 - rw0 v a₀ t * rw0 v a₀ t := by noncomm_ring
        _ = 1 := by rw [h, sub_zero],
    by
      have h := singleRowMatrix_mul_singleRowMatrix v a₀ t t
      calc (1 - rw0 v a₀ t) * (1 + rw0 v a₀ t) = 1 - rw0 v a₀ t * rw0 v a₀ t := by noncomm_ring
        _ = 1 := by rw [h, sub_zero]⟩

theorem i_one (a b : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (kv v)) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem norm_singleRowMatrix_le_one (a₀ : Fin n) (t : Fin n → kv v) (ht : ∀ b, ‖t b‖ ≤ 1) (a b : Fin n) : ‖rw0 v a₀ t a b‖ ≤ 1 := by
  simp only [rw0, of_apply]; split_ifs
  · exact ht b
  · simp

theorem elementaryMatrix_mem_maximalCompact (hB : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k n) (a₀ : Fin n) (t : Fin n → kv v) (ht : ∀ b, ‖t b‖ ≤ 1) : el v a₀ t ∈ KO v n :=
  (hC.ko v _).2 fun a b => ⟨i_add v hB (i_one v a b) (norm_singleRowMatrix_le_one v a₀ t ht a b), i_sub v hB (i_one v a b) (norm_singleRowMatrix_le_one v a₀ t ht a b)⟩

variable {π : Fin n → kv v} {N : Fin n → ℝ} {R : Fin n → Finset (kv v)}

theorem step (hB : AdeleComponentProperties k) (hR : ∀ a, IsResidueSystem v (π a) (N a) (R a)) (M : Matrix (Fin n) (Fin n) (kv v)) (hM : Tr v π M) (a₀ : Fin n) :
    ∃ t : Fin n → kv v, (∀ b, ‖t b‖ ≤ 1) ∧ Tr v π (M * (1 + rw0 v a₀ t)) ∧ (∀ a b, a₀ < a → (M * (1 + rw0 v a₀ t)) a b = M a b) ∧
      ∀ b, a₀ < b → (M * (1 + rw0 v a₀ t)) a₀ b ∈ R a₀ := by
  have h := fun b => (hR a₀).ex (M a₀ b) (hM.int a₀ b)
  choose r hr t ht e using h
  have ent : ∀ a b, (M * (1 + rw0 v a₀ fun b => -t b)) a b = M a b + if a₀ < b then M a a₀ * -t b else 0 := by
    intro a b
    rw [mul_add, mul_one, Matrix.add_apply, mul_singleRowMatrix_apply]
  refine ⟨fun b => -t b, fun b => by rw [norm_neg]; exact ht b, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    rw [ent, hM.low a b hab]
    split_ifs with h1
    · rw [hM.low a a₀ (h1.trans hab)]; simp
    · simp
  · intro a
    rw [ent, hM.dia a]
    split_ifs with h1
    · rw [hM.low a a₀ h1]; simp
    · simp
  · intro a b
    rw [ent]
    refine i_add v hB (hM.int a b) ?_
    split_ifs
    · exact i_mul v (hM.int a a₀) (by rw [norm_neg]; exact ht b)
    · simp
  · intro a b h1
    rw [ent, hM.low a a₀ h1]; simp
  · intro b h1
    rw [ent, if_pos h1, hM.dia a₀]
    have : M a₀ b + π a₀ * -t b = r b := by rw [e b]; ring
    rw [this]; exact hr b

theorem red (hB : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k n) (hR : ∀ a, IsResidueSystem v (π a) (N a) (R a)) (h : GL (Fin n) (kv v)) (hh : Tr v π h.val) (m : ℕ) :
    ∃ κ ∈ KO v n, Tr v π (h * κ).val ∧ ∀ a b : Fin n, a < b → n ≤ a.val + m → (h * κ).val a b ∈ R a := by
  induction m with
  | zero => exact ⟨1, (KO v n).one_mem, by rwa [mul_one], fun a b _ h1 => absurd a.isLt (by omega)⟩
  | succ m ih =>
    obtain ⟨κ, hκ, h1, h2⟩ := ih
    by_cases hm : m < n
    · obtain ⟨t, ht, t1, t2, t3⟩ := step v hB hR _ h1 ⟨n - m - 1, by omega⟩
      have e : (h * (κ * el v ⟨n - m - 1, by omega⟩ t)).val = (h * κ).val * (1 + rw0 v ⟨n - m - 1, by omega⟩ t) := by
        rw [← mul_assoc]; rfl
      refine ⟨κ * el v ⟨n - m - 1, by omega⟩ t, (KO v n).mul_mem hκ (elementaryMatrix_mem_maximalCompact v hB hC _ t ht), by rw [e]; exact t1, ?_⟩
      intro a b hab ha
      rw [e]
      by_cases h3 : a.val = n - m - 1
      · have h4 : a = ⟨n - m - 1, by omega⟩ := Fin.ext h3
        have := t3 b (h4 ▸ hab)
        rw [h4]; exact this
      · rw [t2 a b (Fin.lt_def.2 (by simp only []; omega))]
        exact h2 a b hab (by omega)
    · exact ⟨κ, hκ, h1, fun a b hab _ => h2 a b hab (by omega)⟩

theorem uniq (hB : AdeleComponentProperties k) (hR : ∀ a, IsResidueSystem v (π a) (N a) (R a)) (hπ : ∀ a, π a ≠ 0) (M M' κ : Matrix (Fin n) (Fin n) (kv v))
    (hM : Tr v π M) (hM' : Tr v π M') (hr : ∀ a b, a < b → M a b ∈ R a) (hr' : ∀ a b, a < b → M' a b ∈ R a)
    (hκ : ∀ a b, ‖κ a b‖ ≤ 1) (e : M * κ = M') : M = M' := by
  have key : ∀ a, ∀ b, κ a b = (1 : Matrix (Fin n) (Fin n) (kv v)) a b ∧ M a b = M' a b := by
    intro a
    induction a using WellFoundedGT.induction with
    | ind a ih =>
      intro b
      have e1 : M' a b = M a b + π a * (κ a b - (1 : Matrix (Fin n) (Fin n) (kv v)) a b) := by
        have e2 : ∀ c ∈ Finset.univ, M a c * κ c b = M a c * (1 : Matrix (Fin n) (Fin n) (kv v)) c b +
            if c = a then π a * (κ a b - (1 : Matrix (Fin n) (Fin n) (kv v)) a b) else 0 := by
          intro c _
          rcases lt_trichotomy c a with h1 | h1 | h1
          · rw [hM.low a c h1, if_neg h1.ne]; simp
          · subst h1; rw [if_pos rfl, hM.dia c]; ring
          · rw [(ih c h1 b).1, if_neg h1.ne']; simp
        rw [← e, Matrix.mul_apply, Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Matrix.mul_apply, mul_one,
          Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a)]
      have e3 : M a b = M' a b := by
        rcases lt_trichotomy b a with h1 | h1 | h1
        · rw [hM.low a b h1, hM'.low a b h1]
        · subst h1; rw [hM.dia, hM'.dia]
        · exact (hR a).un _ (hr a b h1) _ (hr' a b h1) _ (i_sub v hB (hκ a b) (i_one v a b)) e1
      refine ⟨?_, e3⟩
      rw [← e3] at e1
      have e4 : π a * (κ a b - (1 : Matrix (Fin n) (Fin n) (kv v)) a b) = 0 := by linear_combination -e1
      exact sub_eq_zero.1 ((mul_eq_zero.1 e4).resolve_left (hπ a))
  exact Matrix.ext fun a b => (key a b).2

end GeneralLinearForms.Proofs₂.HermiteNormalFormCosets
