import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.AdelicLevelFunctions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.StrongApproximation

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Least.SphericalCharacterParity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke GeneralLinearForms.Main.Top
open GeneralLinearForms.MainTheorems₃.MaassForms₂ (int_le)

theorem norm_sub_one_le_of_mem_maximalCompact {k : Type} [Field k] [NumberField k] {n : ℕ} {w : Pl k} {x} (h : x ∈ KO w n) (a b) : ‖(x.val - 1) a b‖ ≤ 1 := by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  refine (((adelic_analysis_basis_statement k).nrm w _).2.2 _).2.trans (max_le (((adelicAnalysis_aux_three_holds k n).ko w _).1 h a b).1 ?_)
  rw [norm_neg, Matrix.one_apply]
  split_ifs <;> simp

theorem mem_of_loc {k : Type} [Field k] [NumberField k] {n : ℕ} {H : Subgroup (G k n)} (c : IsClosed (H : Set (G k n))) {s : G k n} (h1 : glInfiniteComponent s = 1)
    (h : ∀ v, finitePlaceEmbedding v (gv v s) ∈ H) : s ∈ H := by
  have C := adelicAnalysis_aux_three_holds k n
  have fin : ∀ S : Finset (Pl k), ∃ t ∈ H, glInfiniteComponent t = 1 ∧ ∀ v, gv v t = if v ∈ S then gv v s else 1 := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert w S n ih =>
      obtain ⟨t, a, b, d⟩ := ih
      refine ⟨_, mul_mem a (h w), by simp [b, (C.jF _ _).1], fun v => ?_⟩
      rcases eq_or_ne v w with rfl | e
      · simp [d, n, (C.jF _ _).2.1]
      · simp [d, e, (C.jF _ _).2.2 v e]
  refine c.closure_subset (mem_closure_iff_nhds.2 fun U hU => ?_)
  obtain ⟨ε, M, e, -, hM⟩ := C.nhd' _ ((continuous_const_mul s).continuousAt.preimage_mem_nhds (by rwa [mul_one]))
  have f := eventually_cofinite.1 (((adelic_analysis_basis_statement k).ae M⁻¹.val).and (C.ae s⁻¹))
  obtain ⟨t, a, b, d⟩ := fin f.toFinset
  refine ⟨t, mul_inv_cancel_left s t ▸ hM (s⁻¹ * t) ⟨by simp [b, h1, e.le], fun w hw => absurd trivial hw, fun w => ?_⟩, a⟩
  rw [map_mul, d]
  split_ifs with i
  · simp
  · obtain ⟨x, y⟩ := not_not.1 (mt f.mem_toFinset.2 i)
    have : ‖pv w M.val‖ * ‖pv w M⁻¹.val‖ = 1 := by rw [← norm_mul, ← map_mul, M.mul_inv, map_one, norm_one]
    rw [mul_one]
    exact ⟨y, fun a b => (norm_sub_one_le_of_mem_maximalCompact y a b).trans (by nlinarith [norm_nonneg (pv w M.val)])⟩

variable {m N : ℕ} {χ : DirichletCharacter ℂ N} {M : (Ad ℚ)ˣ} {Ψ : G ℚ (m + 1) → ℂ} {v : Pl ℚ}

theorem row_one : IsIntegralWithLastRowModN (n := m) v N 1 1 := ⟨one_mem _, fun b => by simp⟩

theorem row_unit (h : ‖(N : v.adicCompletion ℚ)‖ = 1) (c : ℤ) : IsIntegralWithLastRowModN (n := m) v N 1 c := ⟨one_mem _, fun b => by
  have := int_le v (1 - c)
  rw [h, Matrix.sub_apply, Matrix.smul_apply, Units.val_one, Matrix.one_apply]
  split_ifs <;> simp_all⟩

theorem row_iff {x} : IsIntegralWithLastRowModN (n := m) v N x 1 ↔ x ∈ KO v (m + 1) ∧ LocalLevelBound.Row v N x.val :=
  and_congr_right fun _ => forall_congr' fun b => by simp [Matrix.one_apply, eq_comm]

theorem rowV_dia_of_norm_eq_one {i : ℕ} (hi : i ≤ m) {u : (v.adicCompletion ℚ)ˣ} (hu : ‖u.val‖ = 1) : IsIntegralWithLastRowModN (n := m) v N (blockScalarDiagonal i u) 1 := by
  refine ⟨((adelicAnalysis_aux_three_holds ℚ _).ko v _).2 fun a b => ?_, fun b => ?_⟩
  · simp only [blockScalarDiagonal, diagonal_apply]
    split_ifs <;> simp [hu]
  · simp [blockScalarDiagonal, diagonal_apply, hi.not_gt, Matrix.one_apply]

theorem onK (h : IsLevelFunctionWithCharacter χ M Ψ) {c : ℤ} (hc : IsCoprime c (N : ℤ)) {κ : G ℚ (m + 1)} (h1 : glInfiniteComponent κ = 1) (h2 : ∀ w, IsIntegralWithLastRowModN w N (gv w κ) c) (g) : χ (c : ℤ) * Ψ (g * κ) = Ψ g := by
  obtain ⟨-, hM, -, hL, hP⟩ := h
  obtain ⟨k, k1, k2⟩ := (adelicAnalysis_aux_three_holds ℚ (m + 1)).ex 1 (fun w => if ‖(N : w.adicCompletion ℚ)‖ = 1 then 1 else gv w κ) (.of_forall fun w => by
    split_ifs
    exacts [one_mem _, (h2 w).1])
  rw [← hP k c ⟨hc, k1, fun w => by
    rw [k2]
    split_ifs with e
    exacts [⟨row_unit e c, fun _ => rfl⟩, ⟨h2 w, fun x => absurd x e⟩]⟩ g, ← hL (k⁻¹ * κ) (g * k) ⟨by simp [k1, h1], fun w hw => absurd trivial hw, fun w => ?_⟩, mul_assoc, mul_inv_cancel_left]
  rw [map_mul, map_inv, k2, hM]
  split_ifs with e
  · rw [inv_one, one_mul, e]
    exact ⟨(h2 w).1, norm_sub_one_le_of_mem_maximalCompact (h2 w).1⟩
  · simp

theorem onK1 (h : IsLevelFunctionWithCharacter χ M Ψ) {κ : G ℚ (m + 1)} (h1 : glInfiniteComponent κ = 1) (h2 : ∀ w, IsIntegralWithLastRowModN w N (gv w κ) 1) (g) : Ψ (g * κ) = Ψ g := by
  simpa using onK h isCoprime_one_left h1 h2 g

theorem atV (h : IsLevelFunctionWithCharacter χ M Ψ) {x} (hx : IsIntegralWithLastRowModN v N x 1) (g) : Ψ (g * finitePlaceEmbedding v x) = Ψ g :=
  have C := (adelicAnalysis_aux_three_holds ℚ (m + 1)).jF v x
  onK1 h C.1 (fun w => by
    rcases eq_or_ne w v with rfl | e
    · rwa [C.2.1]
    · rw [C.2.2 w e]; exact row_one) g

theorem apply_rat_mul_of_invariant {n : ℕ} {Φ : G ℚ n → ℂ} (h : IsInvariantRationalUnipotentFromRow n Φ) (γ g) : Φ (rat γ * g) = Φ g := h γ g fun a _ h => absurd a.2 h.not_gt

theorem move (h : IsLevelFunctionWithCharacter χ M Ψ) {c : ℤ} (hc : IsCoprime c (N : ℤ)) {τ} (e : CompletionRealEquiv τ) (γ : GL (Fin (m + 1)) ℚ) (h1 : IsIntegralWithLastRowModN (n := m) v N 1 c)
    (h2 : ∀ w ≠ v, IsIntegralWithLastRowModN w N (gv w (rat γ)) c) (x) : Ψ (infinitePlaceEmbedding _ e (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * x) * finitePlaceEmbedding v (gv v (rat γ))) = χ (c : ℤ) * Ψ (infinitePlaceEmbedding _ e x) := by
  obtain ⟨q1, -, -, q4, q5, q6, -⟩ := s_ClassicalMaassForms_St_q0 (m + 1) τ e
  have C := (adelicAnalysis_aux_three_holds ℚ (m + 1)).jF v (gv v (rat γ))
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (infinitePlaceEmbedding _ e (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ))⁻¹ * rat γ := ⟨_, rfl⟩
  have d : gr τ δ = 1 := by rw [hδ, map_mul, map_inv, q6, (q1 _).1, inv_mul_cancel]
  rw [← onK h hc (κ := (finitePlaceEmbedding v (gv v (rat γ)))⁻¹ * δ) (by simp [C.1, (q4 δ).1 d]) fun w => ?_, mul_assoc, mul_inv_cancel_left, map_mul, mul_assoc, ← (q5 δ x d).eq, hδ,
    mul_assoc, mul_inv_cancel_left, apply_rat_mul_of_invariant h.2.2.1]
  rw [hδ, map_mul, map_mul, map_inv, map_inv, (q1 _).2, inv_one, one_mul]
  rcases eq_or_ne w v with rfl | n
  · rwa [C.2.1, inv_mul_cancel]
  · simpa [C.2.2 w n] using h2 w n

theorem q_prime {p : ℕ} (hq : q v = p) : p.Prime := by
  obtain ⟨r, a, b⟩ := s_ClassicalHecke_St_q3a.2.1 v
  exact Nat.cast_injective (R := ℝ) (b.symm.trans hq) ▸ a

theorem nrm_unif {p : ℕ} (hq : q v = p) {ϖ} (h : Unif v ϖ) : ‖ϖ.val‖ = ‖(p : v.adicCompletion ℚ)‖ := by
  obtain ⟨π, e, k⟩ := (s_ClassicalHecke_St_q3 v p (q_prime hq) hq).1
  rw [← e, (((adelic_analysis_basis_statement ℚ).nrm v _).2.1 1).1 h, (((adelic_analysis_basis_statement ℚ).nrm v _).2.1 1).1 k]

theorem nrm_nat {p : ℕ} (hq : q v = p) {c : ℕ} : ‖(c : v.adicCompletion ℚ)‖ = 1 ↔ ¬ p ∣ c := by
  simpa [Int.natCast_dvd_natCast] using ((s_ClassicalHecke_St_q3 v p (q_prime hq) hq).2.2.1 c).2

theorem nrm_level (hN : N ≠ 0) {p : ℕ} (hq : q v = p) {ϖ} (h : Unif v ϖ) : ‖ϖ.val ^ N.factorization p‖ = ‖(N : v.adicCompletion ℚ)‖ := by
  conv_rhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N p]
  rw [Nat.cast_mul, norm_mul, (nrm_nat hq).2 (Nat.not_dvd_ordCompl (q_prime hq) hN), mul_one, Nat.cast_pow, norm_pow, norm_pow, nrm_unif hq h]

theorem natLevel_iff_row (hN : N ≠ 0) : HasNewformLevel N Ψ ↔ ∀ v x, IsIntegralWithLastRowModN v N x 1 → ∀ g, Ψ (g * finitePlaceEmbedding v x) = Ψ g := by
  refine ⟨fun h v x hx => ?_, fun h p v hq ϖ u κ a b => h v κ (row_iff.2 ⟨a, fun c => nrm_level hN hq u ▸ b c⟩)⟩
  obtain ⟨p, hp, hq⟩ := s_ClassicalHecke_St_q3a.2.1 v
  obtain ⟨ϖ, -, u⟩ := (s_ClassicalHecke_St_q3 v p hp hq).1
  exact h p v hq ϖ u x hx.1 fun c => (nrm_level hN hq u).symm ▸ (row_iff.1 hx).2 c

theorem apply_mul_eq_of_natLevel (hN : N ≠ 0) (c : Continuous Ψ) (h : HasNewformLevel N Ψ) {κ : G ℚ (m + 1)} (h1 : glInfiniteComponent κ = 1) (h2 : ∀ w, IsIntegralWithLastRowModN w N (gv w κ) 1) (g) : Ψ (g * κ) = Ψ g :=
  mem_of_loc (H := ⟨⟨⟨{y | ∀ g, Ψ (g * y) = Ψ g}, fun a b g => by rw [← mul_assoc, b, a]⟩, by simp⟩, fun {y} a g => by rw [← a, inv_mul_cancel_right]⟩)
    (show IsClosed {y | ∀ g, Ψ (g * y) = Ψ g} by rw [Set.ofPred_forall]; exact isClosed_iInter fun g => isClosed_eq (c.comp (continuous_const_mul g)) continuous_const) h1 (fun w => (natLevel_iff_row hN).1 h w _ (h2 w)) g

end GeneralLinearForms.Least.SphericalCharacterParity
