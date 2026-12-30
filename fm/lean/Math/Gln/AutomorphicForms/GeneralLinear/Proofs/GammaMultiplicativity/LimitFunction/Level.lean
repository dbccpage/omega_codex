import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LimitFunction.TorusEquivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.ParabolicEquivariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.L_k37

namespace GeneralLinearForms.Proofs₂.GammaLimitFunction

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem val_blockDiagonal_eq_fromBlocks {R : Type} [CommRing R] {i l : ℕ} (a : GL (Fin i) R) (d : GL (Fin l) R) (x y : Fin i ⊕ Fin l) :
    (bl a d).val (finSumFinEquiv x) (finSumFinEquiv y) = fromBlocks a.val 0 0 d.val x y := by simp [bl]

theorem inv_blockDiagonal_eq_fromBlocks {R : Type} [CommRing R] {i l : ℕ} (a : GL (Fin i) R) (d : GL (Fin l) R) (x y : Fin i ⊕ Fin l) :
    (bl a d).inv (finSumFinEquiv x) (finSumFinEquiv y) = fromBlocks a.inv 0 0 d.inv x y := by simp [bl]

theorem lo_mul {R : Type} [CommRing R] {i l : ℕ} (h : i + l = n) (x y : GL (Fin l) R) : lo h (x * y) = lo h x * lo h y := by
  subst h
  show bl 1 (x * y) = bl 1 x * bl 1 y
  rw [← GeneralLinearForms.Proofs₂.SectionParabolicEquivariance.blockDiag_mul₄, one_mul]

theorem lowerBlock_diagonal_eq_singleEntry {R : Type} [CommRing R] {i l : ℕ} (h : i + (l + 1) = n) (τ : Rˣ) : lo h (blockScalarDiagonal 1 τ) = ai n i τ := by
  subst h
  show bl 1 (blockScalarDiagonal 1 τ) = _
  apply Units.ext
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  rw [val_blockDiagonal_eq_fromBlocks]
  have e : (ai (i + (l + 1)) i τ : GL (Fin (i + (l + 1))) R).val = diagonal fun j : Fin (i + (l + 1)) => ((if j.val = i then τ else 1 : Rˣ) : R) := rfl
  have e' : (blockScalarDiagonal 1 τ : GL (Fin (l + 1)) R).val = diagonal fun a : Fin (l + 1) => if a.val < 1 then (τ : R) else 1 := rfl
  rw [e, e', Matrix.diagonal_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  rcases a with a | a <;> rcases b with b | b
  · have hf : ((if (finSumFinEquiv (Sum.inl a) : Fin (i + (l + 1))).val = i then τ else 1 : Rˣ)) = 1 := if_neg (by simpa using a.isLt.ne)
    rw [hf]
    simp only [fromBlocks_apply₁₁, Units.val_one, Matrix.one_apply, Sum.inl.injEq]
  · simp only [fromBlocks_apply₁₂, Matrix.zero_apply, reduceCtorEq, if_false]
  · simp only [fromBlocks_apply₂₁, Matrix.zero_apply, reduceCtorEq, if_false]
  · simp only [fromBlocks_apply₂₂, Matrix.diagonal_apply, Sum.inr.injEq, finSumFinEquiv_apply_right, Fin.val_natAdd]
    by_cases hab : a = b
    · simp only [hab, if_true]
      by_cases h0 : b.val = 0
      · have h1 : b.val < 1 := by omega
        have h2 : i + b.val = i := by omega
        rw [if_pos h1, if_pos h2]
      · have h1 : ¬ b.val < 1 := by omega
        have h2 : ¬ i + b.val = i := by omega
        rw [if_neg h1, if_neg h2, Units.val_one]
    · simp only [hab, if_false]

theorem lo_kl (hc : St_cmp) {i l : ℕ} (h : i + l = n) (t : v.adicCompletion k) {κ : GL (Fin l) (v.adicCompletion k)} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v l t) : lo h κ ∈ PrincipalCongruenceSubgroup₉ v n t := by
  subst h
  show bl 1 κ ∈ PrincipalCongruenceSubgroup₉ v (i + l) t
  have hk := ((hc k l).ko v κ).1 hκ.1
  refine ⟨((hc k (i + l)).ko v _).2 fun a b => ?_, fun a b => ?_⟩
  · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
    rw [val_blockDiagonal_eq_fromBlocks, inv_blockDiagonal_eq_fromBlocks]
    rcases a with a | a <;> rcases b with b | b
    · have e1 : ((1 : GL (Fin i) (v.adicCompletion k)).inv) = 1 := rfl
      simp only [fromBlocks_apply₁₁, e1, Units.val_one, Matrix.one_apply]
      split_ifs <;> simp
    · simp
    · simp
    · exact hk a b
  · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
    rw [Matrix.sub_apply, val_blockDiagonal_eq_fromBlocks, Matrix.one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    rcases a with a | a <;> rcases b with b | b
    · simp [Matrix.one_apply]
    · simp
    · simp
    · have := hκ.2 a b
      rw [Matrix.sub_apply, Matrix.one_apply] at this
      simpa using this

noncomputable def dd (i : ℕ) {l : ℕ} (x : GL (Fin l) (v.adicCompletion k)) : ℂ := ((‖(GeneralLinearGroup.det x).val‖ ^ ((i : ℝ) / 2) : ℝ) : ℂ)

theorem limitFactor_mul (i : ℕ) {l : ℕ} (x y : GL (Fin l) (v.adicCompletion k)) : dd i (x * y) = dd i x * dd i y := by
  unfold dd
  rw [map_mul, Units.val_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  push_cast; rfl

theorem limitFactor_ne_zero (i : ℕ) {l : ℕ} (x : GL (Fin l) (v.adicCompletion k)) : dd i x ≠ 0 := by
  unfold dd
  exact_mod_cast (Real.rpow_pos_of_pos (norm_pos_iff.2 (GeneralLinearGroup.det x).ne_zero) _).ne'

theorem dd_eq_one_of_mem_KO (hb : St_bas) (i : ℕ) {l : ℕ} {x : GL (Fin l) (v.adicCompletion k)} (hx : x ∈ KO v l) : dd i x = 1 := by
  unfold dd
  rw [GeneralLinearForms.Proofs₂.TorusLaurentExpansion.norm_det_eq_one_of_mem_maximalCompact₆ hb v hx]; simp

theorem lj_La_of_invariant (hb : St_bas) (hc : St_cmp) {i l : ℕ} (h : i + l = n) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) (t : v.adicCompletion k)
    (hl : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ x, F (x * κ * g) = F (x * g)) : HasLevelAlong v (MonoidHom.id _) t (NormalizedBlockRestriction v h F g) := by
  intro κ hκ x
  show dd i (x * κ) * F (lo h (x * κ) * g) = dd i x * F (lo h x * g)
  rw [limitFactor_mul, dd_eq_one_of_mem_KO hb i hκ.1, mul_one, lo_mul, hl _ (lo_kl hc h t hκ)]

end GeneralLinearForms.Proofs₂.GammaLimitFunction
