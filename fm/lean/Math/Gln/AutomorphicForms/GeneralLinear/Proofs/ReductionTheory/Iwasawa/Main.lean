import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Iwasawa.CompactSetEmbedding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicIwasawaDecomposition₅
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem exists_iwasawa_decomposition₇ {k : Type} [Field k] [NumberField k] (hM : ∀ m, MatApi (Ad k) m) (hO : ∀ m, OmApi k m) :
    ∀ n : ℕ, ∃ C : ℝ, ∀ g : G k n, ∃ (y o : G k n) (t : Fin n → (Ad k)ˣ), Uni y ∧ o ∈ BoundedEntriesSet₂ C ∧ g = y * dg t * o
  | 0 => ⟨0, fun g => ⟨g, 1, 1, fun a => a.elim0, fun a => a.elim0, by ext i j; exact i.elim0⟩⟩
  | m + 1 => by
    obtain ⟨C, hC⟩ := exists_iwasawa_decomposition₇ hM hO m
    refine ⟨((m + 1 : ℕ) : ℝ) * max C ‖pinf (1 : Ad k)‖ * 1, fun g => ?_⟩
    obtain ⟨a, o, ho, hrow, -⟩ := (hO (m + 1)).piv g
    have hq : IsUnipotentFromRow m (g * o⁻¹ * (dg (tl a))⁻¹) := by
      have hz := ((hM (m + 1)).z0 (g * o⁻¹ * (dg (tl a))⁻¹)).2.2.2.2.2.1 (Nat.succ_pos m)
      refine hz.2 ?_
      have L := (hM (m + 1)).lrow
      rw [L, L, hrow, Matrix.smul_vecMul, ← L, mul_inv_cancel, Matrix.smul_vecMul, ← L, one_mul,
        lastRow_succ₂, lastRow_succ₂]
      funext j
      show a.val * (diagonal (fun i => ((tl a i)⁻¹ : (Ad k)ˣ).val)) (Fin.last m) j =
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (Ad k)) (Fin.last m) j
      by_cases hj : Fin.last m = j
      · subst hj; simp [tl]
      · rw [diagonal_apply_ne _ hj, one_apply_ne hj, mul_zero]
    obtain ⟨y, b, hy, hb⟩ := ((hM (m + 1)).qz m (Nat.le_succ m) _).1 hq
    obtain ⟨y', o', t', hy', ho', rfl⟩ := hC b
    refine ⟨y * up (Nat.le_succ m) y', up (Nat.le_succ m) o' * o,
      fun j => if h : j.val < m then t' ⟨j, h⟩ else a, ?_, ?_, ?_⟩
    · have u1 : IsUnipotentTrivialColumns₂ 0 y := ((hM (m + 1)).z0 y).2.1.mp hy.1
      have u2 : IsUnipotentTrivialColumns₂ 0 (up (Nat.le_succ m) y' : G k (m + 1)) :=
        ((hM (m + 1)).up m (Nat.le_succ m) y').2.2.1 0 (((hM m).z0 y').2.1.mp hy')
      exact ((hM (m + 1)).z0 _).2.1.mpr (((hM (m + 1)).zs 0).2.1 _ _ u1 u2)
    · exact ((hO (m + 1)).mul _ 1 _ (blockEmbedding_mem_compactSet (hM (m + 1)) (Nat.le_succ m) o' ho')).2 o ho
    · rw [← blockEmbedding_diagonal_mul_last_eq_diagonal (hM (m + 1)) t' a]
      have e : g = g * o⁻¹ * (dg (tl a))⁻¹ * dg (tl a) * o := by group
      rw [e, hb, map_mul, map_mul]
      have c := blockEmbedding_mul_diagonal_comm (hM (m + 1)) o' a
      calc y * (up (Nat.le_succ m) y' * up (Nat.le_succ m) (dg t') * up (Nat.le_succ m) o') * dg (tl a) * o
          = y * up (Nat.le_succ m) y' * up (Nat.le_succ m) (dg t') * (up (Nat.le_succ m) o' * dg (tl a)) * o := by
            group
        _ = y * up (Nat.le_succ m) y' * (up (Nat.le_succ m) (dg t') * dg (tl a)) * (up (Nat.le_succ m) o' * o) := by
            rw [c]; group

theorem main : GeneralLinearForms.ReductionTheory.St_mat → GeneralLinearForms.ReductionTheory.ReductionTheoryDef3 → GeneralLinearForms.ReductionTheory.St_iw := by
  intro hM hO k _ _ n
  have hM' : ∀ m, MatApi (Ad k) m := fun m => hM (Ad k) m
  have hO' : ∀ m, OmApi k m := fun m => hO k m
  refine ⟨exists_iwasawa_decomposition₇ hM' hO' n, ?_⟩
  intro f hf hB hT
  obtain ⟨C, hC⟩ := exists_iwasawa_decomposition₇ hM' hO' n
  obtain ⟨B, hBd⟩ := hB C
  funext g
  show f g = 0
  have key : ∀ N : ℕ, (N : ℝ) * |f g| ≤ B := by
    intro N
    obtain ⟨y, o, t, hy, ho, he⟩ := hC (g ^ N)
    have h1 : f (g ^ N) = f o := by
      rw [he, hf, hf, f_uni (hM' n) f hf y hy, hT]; ring
    rw [f_pow f hf] at h1
    calc (N : ℝ) * |f g| = |(N : ℝ) * f g| := by rw [abs_mul, Nat.abs_cast]
      _ = |f o| := by rw [h1]
      _ ≤ B := hBd o ho
  by_contra hne
  have hpos : 0 < |f g| := abs_pos.mpr hne
  obtain ⟨N, hN⟩ := exists_nat_gt (B / |f g|)
  have := key N
  rw [div_lt_iff₀ hpos] at hN
  linarith
