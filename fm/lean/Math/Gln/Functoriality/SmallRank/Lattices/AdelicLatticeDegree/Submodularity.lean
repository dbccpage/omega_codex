import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Minors
section
open Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace SubmodularDegree
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
def mu (W W' : Submodule K V) : ℕ := finrank K W + finrank K W' - 2 * finrank K ↥(W ⊓ W')
def SubmodularPair (f : Submodule K V → ℝ) (W W' : Submodule K V) : Prop := f W + f W' ≤ f (W ⊓ W') + f (W ⊔ W')
theorem fr_inf_le (W W' : Submodule K V) : finrank K ↥(W ⊓ W') ≤ finrank K W :=
  Submodule.finrank_mono inf_le_left
theorem step (f : Submodule K V → ℝ) (n : ℕ) (ih : ∀ m < n, ∀ X Y, mu X Y = m → SubmodularPair f X Y)
    (W W' W'' : Submodule K V) (h1 : W ⊓ W' < W'') (h2 : W'' < W') (hn : mu W W' = n) : SubmodularPair f W W' := by
  have e1 : W ⊓ W'' = W ⊓ W' := le_antisymm (inf_le_inf_left _ h2.le) (le_inf inf_le_left h1.le)
  have e2 : (W ⊔ W'') ⊓ W' = W'' := by
    rw [sup_comm, sup_inf_assoc_of_le W h2.le]; exact sup_eq_left.2 h1.le
  have e3 : (W ⊔ W'') ⊔ W' = W ⊔ W' := by rw [sup_assoc, sup_eq_right.2 h2.le]
  have r1 := Submodule.finrank_lt_finrank_of_lt h1
  have r2 := Submodule.finrank_lt_finrank_of_lt h2
  have r3 := Submodule.finrank_sup_add_finrank_inf_eq W W''
  have r4 := fr_inf_le W W'
  rw [e1] at r3
  have A := ih (mu W W'') (by unfold mu at hn ⊢; rw [e1]; omega) W W'' rfl
  have B := ih (mu (W ⊔ W'') W') (by unfold mu at hn ⊢; rw [e2]; omega) (W ⊔ W'') W' rfl
  unfold SubmodularPair at A B ⊢
  rw [e1] at A; rw [e2, e3] at B; linarith
theorem submodularPair_comm {f : Submodule K V → ℝ} {W W' : Submodule K V} (h : SubmodularPair f W' W) : SubmodularPair f W W' := by
  unfold SubmodularPair at h ⊢; rwa [inf_comm, sup_comm, add_comm]
theorem mu_comm (W W' : Submodule K V) : mu W W' = mu W' W := by unfold mu; rw [inf_comm, add_comm]
theorem submod_of_step (f : Submodule K V → ℝ)
    (hl : ∀ (U : Submodule K V) (a b : V), a ∉ U → b ∉ U ⊔ K ∙ a →
      f (U ⊔ K ∙ a) + f (U ⊔ K ∙ b) ≤ f U + f (U ⊔ K ∙ a ⊔ K ∙ b)) (W W' : Submodule K V) :
    f W + f W' ≤ f (W ⊓ W') + f (W ⊔ W') := by
  suffices H : ∀ n, ∀ W W' : Submodule K V, mu W W' = n → SubmodularPair f W W' from H _ W W' rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W W' hn
  by_cases hWW : W ≤ W'
  · unfold SubmodularPair; rw [inf_eq_left.2 hWW, sup_eq_right.2 hWW]
  by_cases hWW' : W' ≤ W
  · unfold SubmodularPair; rw [inf_eq_right.2 hWW', sup_eq_left.2 hWW', add_comm]
  have hUW : W ⊓ W' < W := lt_of_le_of_ne inf_le_left fun e => hWW (by rw [← e]; exact inf_le_right)
  have hUW' : W ⊓ W' < W' := lt_of_le_of_ne inf_le_right fun e => hWW' (by rw [← e]; exact inf_le_left)
  obtain ⟨a, haW, haU⟩ := SetLike.exists_of_lt hUW
  obtain ⟨b, hbW, hbU⟩ := SetLike.exists_of_lt hUW'
  have hWa : W ⊓ W' ⊔ K ∙ a ≤ W := sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 haW)
  have hWb : W ⊓ W' ⊔ K ∙ b ≤ W' := sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).2 hbW)
  have hUa : W ⊓ W' < W ⊓ W' ⊔ K ∙ a := lt_of_le_of_ne le_sup_left fun e =>
    haU (by rw [e]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self a))
  have hUb : W ⊓ W' < W ⊓ W' ⊔ K ∙ b := lt_of_le_of_ne le_sup_left fun e =>
    hbU (by rw [e]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))
  rcases hWa.lt_or_eq with hlt | hA
  · refine submodularPair_comm (step f n (fun m hm X Y h => ih m hm X Y h) W' W (W ⊓ W' ⊔ K ∙ a) (by rwa [inf_comm]) hlt
      (by rw [mu_comm]; exact hn))
  rcases hWb.lt_or_eq with hlt | hB
  · exact step f n (fun m hm X Y h => ih m hm X Y h) W W' _ hUb hlt hn
  have hb' : b ∉ W ⊓ W' ⊔ K ∙ a := by
    rw [hA]; exact fun h => hbU ⟨h, hbW⟩
  have := hl (W ⊓ W') a b haU hb'
  unfold SubmodularPair
  rw [hA, hB] at this
  have e : W ⊔ W' = W ⊔ K ∙ b := by
    conv_lhs => rw [← hB]
    rw [← sup_assoc, sup_inf_self]
  rw [e]; exact this
end SubmodularDegree
end C
end TwistedTraceFormula
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace SubmodularDegree
variable {R : Type*} [CommRing R] {N : ℕ}
def cm {k : ℕ} (c : Fin k → Fin N → R) : Matrix (Fin N) (Fin k) R := Matrix.of fun a j => c j a
def mn {k : ℕ} (c : Fin k → Fin N → R) (s : Fin k → Fin N) : R := ((cm c).submatrix s id).det
theorem cm_trans {k : ℕ} (x : Fin N → R) (D : Fin k → Fin N → R) (j : Fin k) (t : R) :
    cm (Fin.cons (x + t • D j) D) = cm (Fin.cons x D) * transvection j.succ 0 t := by
  ext a b
  refine Fin.cases ?_ (fun b => ?_) b
  · simp [cm, transvection, Matrix.mul_add, add_comm, mul_comm]
  · simp [cm, transvection, Matrix.mul_add, Fin.succ_ne_zero]
theorem cons_comb {k : ℕ} {M : Type*} (F : Matrix (Fin N) (Fin (k + 1)) R → M)
    (hF : ∀ A (j : Fin k) (t : R), F (A * transvection j.succ 0 t) = F A)
    (x : Fin N → R) (D : Fin k → Fin N → R) (t : Fin k → R) :
    F (cm (Fin.cons (x + ∑ j, t j • D j) D)) = F (cm (Fin.cons x D)) := by
  classical
  suffices h : ∀ S : Finset (Fin k), F (cm (Fin.cons (x + ∑ j ∈ S, t j • D j) D)) = F (cm (Fin.cons x D)) from h _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => rw [Finset.sum_insert hj, add_comm (t j • D j), ← add_assoc, cm_trans, hF, ih]
theorem minor_cons_add_sum_smul {k : ℕ} (x : Fin N → R) (D : Fin k → Fin N → R) (t : Fin k → R) (s : Fin (k + 1) → Fin N) :
    mn (Fin.cons (x + ∑ j, t j • D j) D) s = mn (Fin.cons x D) s :=
  cons_comb (fun A => (A.submatrix s id).det) (fun A j t => by
    rw [show (A * transvection j.succ 0 t).submatrix s id = A.submatrix s id * transvection j.succ 0 t from by
      ext a b; simp [Matrix.mul_apply], det_mul, det_transvection_of_ne _ _ (Fin.succ_ne_zero j), mul_one]) x D t
theorem minor_cons_laplace {k : ℕ} (x : Fin N → R) (D : Fin k → Fin N → R) (s : Fin (k + 1) → Fin N) :
    mn (Fin.cons x D) s = ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * x (s i) * mn D (s ∘ i.succAbove) := by
  rw [mn, det_succ_column_zero]
  rfl
theorem minor_cons_cons_of_vanishing {k : ℕ} (x : Fin N → R) (D : Fin k → Fin N → R) (p : Fin N) (s : Fin k → Fin N)
    (hx : ∀ i, x (s i) = 0) : mn (Fin.cons x D) (Fin.cons p s) = x p * mn D s := by
  rw [minor_cons_laplace, Fin.sum_univ_succ]
  simp [hx]
theorem cb {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).det = ∑ f : ι → κ, (∏ j, B (f j) j) * (A.submatrix id f).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
    Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [Finset.prod_mul_distrib, Matrix.submatrix_apply, id]
  ring
theorem minor_mulVec_eq_sum₂ {k : ℕ} (g : Matrix (Fin N) (Fin N) R) (c : Fin k → Fin N → R) (s : Fin k → Fin N) :
    mn (fun j => g *ᵥ c j) s = ∑ f : Fin k → Fin N, (∏ i, g (s i) (f i)) * mn c f := by
  have e : (cm (fun j => g *ᵥ c j)).submatrix s id = g.submatrix s id * cm c := by
    ext a b; simp [cm, mulVec, dotProduct, Matrix.mul_apply]
  rw [mn, e, ← det_transpose, transpose_mul, cb]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [mn, ← det_transpose (submatrix (cm c) f id)]
  rfl
variable {K : Type*} [Field K]
theorem solve {k : ℕ} {D : Fin k → Fin N → K} {T : Fin k → Fin N} (h : mn D T ≠ 0) (x : Fin N → K) :
    ∃ t : Fin k → K, ∀ i, (x + ∑ j, t j • D j) (T i) = 0 := by
  set A := (cm D).submatrix T id
  refine ⟨-(A⁻¹ *ᵥ (x ∘ T)), fun i => ?_⟩
  have hA : A * A⁻¹ = 1 := mul_nonsing_inv A (isUnit_iff_ne_zero.2 h)
  have e := congrFun (congrArg (· *ᵥ (x ∘ T)) hA) i
  simp only [← mulVec_mulVec, one_mulVec] at e
  have e' : ∑ j, (A⁻¹ *ᵥ (x ∘ T)) j * D j (T i) = x (T i) := by
    rw [show x (T i) = (x ∘ T) i from rfl, ← e]; simp [mulVec, dotProduct, A, cm, mul_comm]
  simp [Finset.sum_apply, e']
theorem exists_minor_ne_zero₃ : ∀ {k : ℕ} (c : Fin k → Fin N → K), LinearIndependent K c → ∃ s, mn c s ≠ 0
  | 0, c, _ => ⟨Fin.elim0, by simp [mn]⟩
  | k + 1, c, hc => by
    rw [← Fin.cons_self_tail c] at hc ⊢
    obtain ⟨hD, hx⟩ := linearIndependent_finCons.1 hc
    obtain ⟨T, hT⟩ := exists_minor_ne_zero₃ (Fin.tail c) hD
    obtain ⟨t, ht⟩ := solve hT (c 0)
    have hne : c 0 + ∑ j, t j • Fin.tail c j ≠ 0 := by
      intro h; apply hx
      rw [eq_neg_of_add_eq_zero_left h]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨p, hp⟩ : ∃ p, (c 0 + ∑ j, t j • Fin.tail c j) p ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    refine ⟨Fin.cons p T, ?_⟩
    rw [← minor_cons_add_sum_smul _ _ t, minor_cons_cons_of_vanishing _ _ _ _ ht]
    exact mul_ne_zero hp hT
theorem linearIndependent_of_minor_ne_zero {k : ℕ} {c : Fin k → Fin N → K} {s : Fin k → Fin N} (h : mn c s ≠ 0) :
    LinearIndependent K c := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine congrFun (eq_zero_of_mulVec_eq_zero h ?_)
  ext i
  have := congrFun hg (s i)
  simpa [mulVec, dotProduct, cm, mul_comm, Finset.sum_apply] using this
end SubmodularDegree
end C
end TwistedTraceFormula
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace SubmodularDegree
variable {R : Type*} [NormedField R] [IsUltrametricDist R] {N : ℕ}
def nu {k : ℕ} (c : Fin k → Fin N → R) : ℝ := ⨆ s : Fin k → Fin N, ‖mn c s‖
theorem le_nu {k : ℕ} (c : Fin k → Fin N → R) (s : Fin k → Fin N) : ‖mn c s‖ ≤ nu c :=
  le_ciSup (f := fun s => ‖mn c s‖) (Set.finite_range _).bddAbove s
theorem nu_nonneg {k : ℕ} (c : Fin k → Fin N → R) : 0 ≤ nu c := Real.iSup_nonneg fun s => norm_nonneg _
theorem nu_le {k : ℕ} {c : Fin k → Fin N → R} {r : ℝ} (hr : 0 ≤ r) (h : ∀ s, ‖mn c s‖ ≤ r) : nu c ≤ r :=
  Real.iSup_le h hr
theorem norm_minor_cons_le {k : ℕ} (x : Fin N → R) (D : Fin k → Fin N → R) (s : Fin (k + 1) → Fin N) :
    ‖mn (Fin.cons x D) s‖ ≤ ‖x‖ * nu D := by
  rw [minor_cons_laplace]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (nu_nonneg _)) fun i _ => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact mul_le_mul (norm_le_pi_norm x _) (le_nu _ _) (norm_nonneg _) (norm_nonneg _)
theorem nu_cons_le {k : ℕ} (x : Fin N → R) (D : Fin k → Fin N → R) : nu (Fin.cons x D) ≤ ‖x‖ * nu D :=
  nu_le (mul_nonneg (norm_nonneg _) (nu_nonneg _)) (norm_minor_cons_le x D)
theorem nu_comb {k : ℕ} (x : Fin N → R) (D : Fin k → Fin N → R) (t : Fin k → R) :
    nu (Fin.cons (x + ∑ j, t j • D j) D) = nu (Fin.cons x D) := by
  unfold nu; simp only [minor_cons_add_sum_smul]
theorem exists_max {k : ℕ} (D : Fin k → Fin N → R) (h : 0 < nu D) : ∃ T, ‖mn D T‖ = nu D := by
  rcases isEmpty_or_nonempty (Fin k → Fin N) with hE | hE
  · exact absurd h (by simp [nu, Real.iSup_of_isEmpty])
  · obtain ⟨T, hT⟩ := exists_eq_ciSup_of_finite (f := fun s => ‖mn D s‖)
    exact ⟨T, hT⟩
theorem elim {k : ℕ} (D : Fin k → Fin N → R) (h : 0 < nu D) (x : Fin N → R) :
    ∃ t : Fin k → R, ‖x + ∑ j, t j • D j‖ * nu D ≤ nu (Fin.cons x D) := by
  obtain ⟨T, hT⟩ := exists_max D h
  have hT0 : mn D T ≠ 0 := by rw [← norm_pos_iff, hT]; exact h
  obtain ⟨t, ht⟩ := solve hT0 x
  refine ⟨t, ?_⟩
  rw [← nu_comb x D t, ← le_div_iff₀ h]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (nu_nonneg _) h.le)).2 fun p => ?_
  rw [le_div_iff₀ h, ← hT, ← norm_mul, ← minor_cons_cons_of_vanishing _ _ _ _ ht]
  exact le_nu _ _
theorem nu_sub {k : ℕ} (a b : Fin N → R) (D : Fin k → Fin N → R) :
    nu (Fin.cons a (Fin.cons b D)) * nu D ≤ nu (Fin.cons a D) * nu (Fin.cons b D) := by
  rcases (nu_nonneg D).eq_or_lt with h0 | h
  · rw [← h0, mul_zero]; exact mul_nonneg (nu_nonneg _) (nu_nonneg _)
  obtain ⟨t, ht⟩ := elim D h a
  have e : a + ∑ j : Fin (k + 1), (Fin.cons (0 : R) t : Fin (k + 1) → R) j • (Fin.cons b D : Fin (k + 1) → Fin N → R) j =
      a + ∑ j, t j • D j := by simp [Fin.sum_univ_succ]
  have h1 := nu_cons_le (a + ∑ j, t j • D j) (Fin.cons b D)
  rw [← e, nu_comb] at h1
  calc nu (Fin.cons a (Fin.cons b D)) * nu D ≤ ‖a + ∑ j, t j • D j‖ * nu (Fin.cons b D) * nu D :=
        mul_le_mul_of_nonneg_right (by rw [← e]; exact h1) (nu_nonneg _)
    _ = (‖a + ∑ j, t j • D j‖ * nu D) * nu (Fin.cons b D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (nu_nonneg _)
theorem nu_le_one : ∀ {k : ℕ} (c : Fin k → Fin N → R), (∀ j a, ‖c j a‖ ≤ 1) → nu c ≤ 1
  | 0, c, _ => nu_le zero_le_one fun s => by simp [mn]
  | k + 1, c, h => by
    rw [← Fin.cons_self_tail c]
    refine (nu_cons_le _ _).trans ?_
    refine mul_le_one₀ ((pi_norm_le_iff_of_nonneg zero_le_one).2 (h 0)) (nu_nonneg _)
      (nu_le_one _ fun j => h j.succ)
theorem norm_minor_mulVec_le {k : ℕ} (g : Matrix (Fin N) (Fin N) R) (hg : ∀ a b, ‖g a b‖ ≤ 1)
    (c : Fin k → Fin N → R) (s : Fin k → Fin N) : ‖mn (fun j => g *ᵥ c j) s‖ ≤ nu c := by
  rw [minor_mulVec_eq_sum₂]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (nu_nonneg _) fun f _ => ?_
  rw [norm_mul, norm_prod]
  exact (mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hg _ _)
    (le_nu _ _) (norm_nonneg _) zero_le_one).trans (one_mul _).le
end SubmodularDegree
end C
end TwistedTraceFormula
end
end
section
open Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace SubmodularDegree
variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
def GramDeterminant {k : ℕ} (c : Fin k → Fin N → 𝕜) : ℝ := RCLike.re ((cm c)ᴴ * cm c).det
def ip (x y : Fin N → 𝕜) : 𝕜 := ∑ a, star (x a) * y a
def nx (x : Fin N → 𝕜) : ℝ := ∑ a, ‖x a‖ ^ 2
theorem gram_apply {k : ℕ} (c : Fin k → Fin N → 𝕜) (i j : Fin k) : ((cm c)ᴴ * cm c) i j = ip (c i) (c j) := by
  simp [cm, Matrix.mul_apply, ip]
theorem Gr_comb {k : ℕ} (x : Fin N → 𝕜) (D : Fin k → Fin N → 𝕜) (t : Fin k → 𝕜) :
    GramDeterminant (Fin.cons (x + ∑ j, t j • D j) D) = GramDeterminant (Fin.cons x D) :=
  cons_comb (fun A => RCLike.re (Aᴴ * A).det) (fun A j t => by
    have h1 := det_transvection_of_ne (R := 𝕜) _ _ (Fin.succ_ne_zero j) t
    simp only [conjTranspose_mul, Matrix.mul_assoc, det_mul, det_conjTranspose, h1, star_one, one_mul]
    rw [← Matrix.mul_assoc, det_mul, h1, mul_one]) x D t
theorem ip_self_eq_nx (x : Fin N → 𝕜) : ip x x = (nx x : 𝕜) := by
  simp only [ip, nx, RCLike.ofReal_sum, RCLike.ofReal_pow]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact RCLike.conj_mul (x a)
theorem Gr_orth {k : ℕ} (x : Fin N → 𝕜) (D : Fin k → Fin N → 𝕜) (h : ∀ j, ip (D j) x = 0) :
    GramDeterminant (Fin.cons x D) = nx x * GramDeterminant D := by
  rw [GramDeterminant, det_succ_column_zero, Fin.sum_univ_succ]
  simp only [gram_apply, Fin.cons_succ, h, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, ip_self_eq_nx, Fin.succAbove_zero]
  rw [RCLike.re_ofReal_mul, GramDeterminant]
  congr 3
theorem ip_add_sum_smul {k : ℕ} (y x : Fin N → 𝕜) (D : Fin k → Fin N → 𝕜) (t : Fin k → 𝕜) :
    ip y (x + ∑ j, t j • D j) = ip y x + ∑ j, t j * ip y (D j) := by
  simp only [ip, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  ring
theorem orth {k : ℕ} (D : Fin k → Fin N → 𝕜) (hD : GramDeterminant D ≠ 0) (x : Fin N → 𝕜) :
    ∃ t : Fin k → 𝕜, ∀ i, ip (D i) (x + ∑ j, t j • D j) = 0 := by
  set G := (cm D)ᴴ * cm D
  have hG : G.det ≠ 0 := fun e => hD (by simp [GramDeterminant, G, e])
  set u : Fin k → 𝕜 := fun i => ip (D i) x
  refine ⟨-(G⁻¹ *ᵥ u), fun i => ?_⟩
  have hA : G * G⁻¹ = 1 := mul_nonsing_inv G (isUnit_iff_ne_zero.2 hG)
  have e := congrFun (congrArg (· *ᵥ u) hA) i
  simp only [← mulVec_mulVec, one_mulVec] at e
  rw [ip_add_sum_smul]
  have e' : ∑ j, (G⁻¹ *ᵥ u) j * ip (D i) (D j) = u i := by
    rw [← e]; simp [mulVec, dotProduct, G, gram_apply, mul_comm]
  simp [e', u]
theorem nx_le_nx_add_of_orthogonal {k : ℕ} (z : Fin N → 𝕜) (c : Fin k → Fin N → 𝕜) (h : ∀ i, ip (c i) z = 0) (u : Fin k → 𝕜) :
    nx z ≤ nx (z + ∑ i, u i • c i) := by
  set w := ∑ i, u i • c i
  have hs : ∑ a, conj (z a) * w a = 0 := by
    have : ∀ i, ∑ a, conj (z a) * c i a = 0 := fun i => by
      have := congrArg star (h i)
      simp only [ip, star_sum, star_mul', star_star, star_zero] at this
      rw [← this]; exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
    simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← mul_zero (u i), ← this i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have e : nx (z + w) = nx z + 2 * RCLike.re (∑ a, conj (z a) * w a) + nx w := by
    simp only [nx, Pi.add_apply, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_add_sq (𝕜 := 𝕜), RCLike.inner_apply']
  rw [e, hs, map_zero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => by positivity)
theorem Gr_nil (c : Fin 0 → Fin N → 𝕜) : GramDeterminant c = 1 := by simp [GramDeterminant]
theorem Gr_pos : ∀ {k : ℕ} (c : Fin k → Fin N → 𝕜), LinearIndependent 𝕜 c → 0 < GramDeterminant c
  | 0, c, _ => by rw [Gr_nil]; exact one_pos
  | k + 1, c, hc => by
    rw [← Fin.cons_self_tail c] at hc ⊢
    obtain ⟨hD, hx⟩ := linearIndependent_finCons.1 hc
    have hp := Gr_pos (Fin.tail c) hD
    obtain ⟨t, ht⟩ := orth (Fin.tail c) hp.ne' (c 0)
    rw [← Gr_comb _ _ t, Gr_orth _ _ ht]
    refine mul_pos ?_ hp
    have hne : c 0 + ∑ j, t j • Fin.tail c j ≠ 0 := by
      intro h; apply hx
      rw [eq_neg_of_add_eq_zero_left h]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨p, hp'⟩ : ∃ p, (c 0 + ∑ j, t j • Fin.tail c j) p ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    exact Finset.sum_pos' (fun a _ => by positivity) ⟨p, Finset.mem_univ _, by positivity⟩
theorem Gr_sub {k : ℕ} (a b : Fin N → 𝕜) (D : Fin k → Fin N → 𝕜) (hD : 0 < GramDeterminant D)
    (hb : 0 < GramDeterminant (Fin.cons b D)) :
    GramDeterminant (Fin.cons a (Fin.cons b D)) * GramDeterminant D ≤ GramDeterminant (Fin.cons a D) * GramDeterminant (Fin.cons b D) := by
  obtain ⟨t, ht⟩ := orth D hD.ne' a
  set a' := a + ∑ j, t j • D j
  have e : a + ∑ j : Fin (k + 1), (Fin.cons (0 : 𝕜) t : Fin (k + 1) → 𝕜) j •
      (Fin.cons b D : Fin (k + 1) → Fin N → 𝕜) j = a' := by simp [a', Fin.sum_univ_succ]
  obtain ⟨u, hu⟩ := orth (Fin.cons b D) hb.ne' a'
  set a'' := a' + ∑ j, u j • (Fin.cons b D : Fin (k + 1) → Fin N → 𝕜) j
  have h1 : GramDeterminant (Fin.cons a D) = nx a' * GramDeterminant D := by rw [← Gr_comb a D t, Gr_orth _ _ ht]
  have h2 : GramDeterminant (Fin.cons a (Fin.cons b D)) = nx a'' * GramDeterminant (Fin.cons b D) := by
    rw [← Gr_comb a _ (Fin.cons 0 t), e, ← Gr_comb a' _ u, Gr_orth _ _ hu]
  have h3 : nx a'' ≤ nx a' := by
    have := nx_le_nx_add_of_orthogonal a'' _ hu (fun j => -u j)
    simpa [a'', neg_smul, Finset.sum_neg_distrib] using this
  rw [h1, h2]
  calc nx a'' * GramDeterminant (Fin.cons b D) * GramDeterminant D ≤ nx a' * GramDeterminant (Fin.cons b D) * GramDeterminant D := by gcongr
    _ = _ := by ring
end SubmodularDegree
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace SubmodularDegree
variable {K : Type} [Field K] {N : ℕ}
def transformedColumns {S : Type*} [CommRing S] (M : Matrix (Fin N) (Fin N) S) (f : K →+* S) {k : ℕ}
    (c : Fin k → Fin N → K) : Fin k → Fin N → S := fun j => M *ᵥ fun a => f (c j a)
theorem cm_transformedColumns {S : Type*} [CommRing S] (M : Matrix (Fin N) (Fin N) S) (f : K →+* S) {k : ℕ}
    (c : Fin k → Fin N → K) : cm (transformedColumns M f c) = M * (columnMatrix₄ c).map f := by
  ext a j; simp [cm, transformedColumns, columnMatrix₄, mulVec, dotProduct, Matrix.mul_apply]
theorem transformedColumns_cons {S : Type*} [CommRing S] (M : Matrix (Fin N) (Fin N) S) (f : K →+* S) {k : ℕ}
    (x : Fin N → K) (D : Fin k → Fin N → K) :
    transformedColumns M f (Fin.cons x D) = Fin.cons (M *ᵥ fun a => f (x a)) (transformedColumns M f D) := by
  funext j; refine Fin.cases rfl (fun j => rfl) j
theorem linearIndependent_transformedColumns {S : Type*} [Field S] (g : GL (Fin N) S) (f : K →+* S) {k : ℕ}
    {c : Fin k → Fin N → K} (hc : LinearIndependent K c) : LinearIndependent S (transformedColumns (g⁻¹).val f c) := by
  obtain ⟨s, hs⟩ := exists_minor_ne_zero₃ c hc
  have h1 : mn (fun j a => f (c j a)) s ≠ 0 := by
    have : mn (fun j a => f (c j a)) s = f (mn c s) := by
      rw [mn, mn, RingHom.map_det]; rfl
    rw [this]; exact (map_ne_zero f).2 hs
  have h2 := linearIndependent_of_minor_ne_zero h1
  refine h2.map' (Matrix.mulVecLin (g⁻¹).val) ?_
  rw [LinearMap.ker_eq_bot']
  intro y hy
  have : g.val *ᵥ ((g⁻¹).val *ᵥ y) = y := by
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  rw [← this]; simp only [Matrix.mulVecLin_apply] at hy; rw [hy, mulVec_zero]
variable [NumberField K]
theorem nuR_columnMatrix_eq_gramDeterminant (w : AutomorphicRepresentationsGL.RP K) (g : GL (Fin N) ℝ) {k : ℕ} (c : Fin k → Fin N → K) :
    nuR w g (columnMatrix₄ c) = GramDeterminant (transformedColumns (g⁻¹).val (AutomorphicRepresentationsGL.reE w) c) := by
  rw [GramDeterminant, cm_transformedColumns, conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real]; rfl
theorem nuC_columnMatrix_eq_gramDeterminant (w : AutomorphicRepresentationsGL.CP K) (g : GL (Fin N) ℂ) {k : ℕ} (c : Fin k → Fin N → K) :
    nuC w g (columnMatrix₄ c) = GramDeterminant (transformedColumns (g⁻¹).val (AutomorphicRepresentationsGL.coE w) c) := by
  rw [GramDeterminant, cm_transformedColumns]; rfl
theorem nuF_columnMatrix_eq_nu (v : Pl K) (g : GL (Fin N) (Fv K v)) {k : ℕ} (c : Fin k → Fin N → K) :
    nuF v g (columnMatrix₄ c) = nu (transformedColumns (g⁻¹).val (toV v) c) := by
  unfold nuF nu mn; rw [cm_transformedColumns]
theorem nu_pos_of_linearIndependent {S : Type*} [NormedField S] [IsUltrametricDist S] {k : ℕ} {c : Fin k → Fin N → S}
    (hc : LinearIndependent S c) : 0 < nu c := by
  obtain ⟨s, hs⟩ := exists_minor_ne_zero₃ c hc
  exact (norm_pos_iff.2 hs).trans_le (le_nu c s)
end SubmodularDegree
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace SubmodularDegree
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
theorem norm_toV_le_one_cofinite (z : K) : ∀ᶠ v : Pl K in cofinite, ‖toV v z‖ ≤ 1 := by
  by_cases h : z = 0
  · exact Eventually.of_forall fun v => by simp [h]
  · filter_upwards [(UnitaryConverseTheorem.hasFiniteMulSupport_norm_toCompletion h).eventually_cofinite_notMem] with v hv
    exact (Function.notMem_mulSupport.1 hv).le
theorem norm_toV_eq_one_cofinite {z : K} (h : z ≠ 0) : ∀ᶠ v : Pl K in cofinite, ‖toV v z‖ = 1 := by
  filter_upwards [(UnitaryConverseTheorem.hasFiniteMulSupport_norm_toCompletion h).eventually_cofinite_notMem] with v hv
  exact Function.notMem_mulSupport.1 hv
theorem ev_one (x2 : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) {k : ℕ} (c : Fin k → Fin N → K) (hc : LinearIndependent K c) :
    ∀ᶠ v in cofinite, nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x2) (columnMatrix₄ c) = 1 := by
  obtain ⟨s0, hs0⟩ := exists_minor_ne_zero₃ c hc
  have hx : ∀ᶠ v in cofinite, ∀ a b, ‖AutomorphicRepresentationsGL.ev v (x2.val a b)‖ ≤ 1 :=
    eventually_all.2 fun a => eventually_all.2 fun b => AutomorphicRepresentationsGL.ev_int _
  have hxi : ∀ᶠ v in cofinite, ∀ a b, ‖AutomorphicRepresentationsGL.ev v ((x2⁻¹).val a b)‖ ≤ 1 :=
    eventually_all.2 fun a => eventually_all.2 fun b => AutomorphicRepresentationsGL.ev_int _
  have hcz : ∀ᶠ v in cofinite, ∀ j a, ‖toV v (c j a)‖ ≤ 1 :=
    eventually_all.2 fun j => eventually_all.2 fun a => norm_toV_le_one_cofinite _
  filter_upwards [hx, hxi, hcz, norm_toV_eq_one_cofinite hs0] with v h1 h2 h3 h4
  set g := GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x2
  have eg : ∀ a b, g.val a b = AutomorphicRepresentationsGL.ev v (x2.val a b) := fun _ _ => rfl
  have egi : ∀ a b, (g⁻¹).val a b = AutomorphicRepresentationsGL.ev v ((x2⁻¹).val a b) := fun a b => by
    simp only [g]; rfl
  rw [nuF_columnMatrix_eq_nu]
  refine le_antisymm (nu_le_one _ fun j a => ?_) ?_
  · simp only [transformedColumns, mulVec, dotProduct]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ => ?_
    rw [norm_mul, egi]; exact mul_le_one₀ (h2 a b) (norm_nonneg _) (h3 j b)
  · have e1 : (fun j => g.val *ᵥ transformedColumns (g⁻¹).val (toV v) c j) = fun j a => toV v (c j a) := by
      funext j
      simp only [transformedColumns, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    have e2 : mn (fun j a => toV v (c j a)) s0 = toV v (mn c s0) := by
      rw [mn, mn, RingHom.map_det]; rfl
    have := norm_minor_mulVec_le g.val (fun a b => by rw [eg]; exact h1 a b) (transformedColumns (g⁻¹).val (toV v) c) s0
    rwa [e1, e2, h4] at this
theorem log_key {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (h : p * q ≤ r * s) :
    Real.log p + Real.log q ≤ Real.log r + Real.log s := by
  rw [← Real.log_mul hp.ne' hq.ne', ← Real.log_mul hr.ne' hs.ne']
  exact Real.log_le_log (mul_pos hp hq) h
theorem linearIndependent_subfamilies_of_cons_cons {k : ℕ} {a b : Fin N → K} {D : Fin k → Fin N → K}
    (hX : LinearIndependent K (Fin.cons b (Fin.cons a D) : Fin (k + 1 + 1) → Fin N → K)) :
    LinearIndependent K (Fin.cons a D : Fin (k + 1) → Fin N → K) ∧
    LinearIndependent K (Fin.cons b D : Fin (k + 1) → Fin N → K) ∧ LinearIndependent K D := by
  obtain ⟨hY, hbY⟩ := linearIndependent_finCons.1 hX
  obtain ⟨hD, haD⟩ := linearIndependent_finCons.1 hY
  refine ⟨hY, linearIndependent_finCons.2 ⟨hD, fun h => hbY (Submodule.span_mono ?_ h)⟩, hD⟩
  rw [Fin.range_cons]; exact Set.subset_insert _ _
theorem gr_loc {𝕜 : Type} [RCLike 𝕜] (g : GL (Fin N) 𝕜) (f : K →+* 𝕜) {k : ℕ} (a b : Fin N → K)
    (D : Fin k → Fin N → K) (hX : LinearIndependent K (Fin.cons b (Fin.cons a D) : Fin (k + 1 + 1) → Fin N → K)) :
    Real.log (GramDeterminant (transformedColumns (g⁻¹).val f (Fin.cons b (Fin.cons a D) : Fin (k + 1 + 1) → Fin N → K))) +
      Real.log (GramDeterminant (transformedColumns (g⁻¹).val f D)) ≤
    Real.log (GramDeterminant (transformedColumns (g⁻¹).val f (Fin.cons a D : Fin (k + 1) → Fin N → K))) +
      Real.log (GramDeterminant (transformedColumns (g⁻¹).val f (Fin.cons b D : Fin (k + 1) → Fin N → K))) := by
  obtain ⟨hY, hZ, hD⟩ := linearIndependent_subfamilies_of_cons_cons hX
  have pX := Gr_pos _ (linearIndependent_transformedColumns g f hX)
  have pY := Gr_pos _ (linearIndependent_transformedColumns g f hY)
  have pZ := Gr_pos _ (linearIndependent_transformedColumns g f hZ)
  have pD := Gr_pos _ (linearIndependent_transformedColumns g f hD)
  refine log_key pX pD pY pZ ?_
  rw [transformedColumns_cons, transformedColumns_cons] at pX ⊢; rw [transformedColumns_cons] at pY pZ ⊢
  exact (Gr_sub _ _ _ pD pY).trans_eq (mul_comm _ _)
theorem nu_loc (v : Pl K) (g : GL (Fin N) (Fv K v)) {k : ℕ} (a b : Fin N → K)
    (D : Fin k → Fin N → K) (hX : LinearIndependent K (Fin.cons b (Fin.cons a D) : Fin (k + 1 + 1) → Fin N → K)) :
    Real.log (nuF v g (columnMatrix₄ (Fin.cons b (Fin.cons a D) : Fin (k + 1 + 1) → Fin N → K))) +
      Real.log (nuF v g (columnMatrix₄ D)) ≤
    Real.log (nuF v g (columnMatrix₄ (Fin.cons a D : Fin (k + 1) → Fin N → K))) +
      Real.log (nuF v g (columnMatrix₄ (Fin.cons b D : Fin (k + 1) → Fin N → K))) := by
  obtain ⟨hY, hZ, hD⟩ := linearIndependent_subfamilies_of_cons_cons hX
  simp only [nuF_columnMatrix_eq_nu]
  have pX := nu_pos_of_linearIndependent (S := Fv K v) (linearIndependent_transformedColumns g (toV v) hX)
  have pY := nu_pos_of_linearIndependent (S := Fv K v) (linearIndependent_transformedColumns g (toV v) hY)
  have pZ := nu_pos_of_linearIndependent (S := Fv K v) (linearIndependent_transformedColumns g (toV v) hZ)
  have pD := nu_pos_of_linearIndependent (S := Fv K v) (linearIndependent_transformedColumns g (toV v) hD)
  refine log_key pX pD pY pZ ?_
  rw [transformedColumns_cons, transformedColumns_cons, transformedColumns_cons]
  exact (nu_sub _ _ _).trans_eq (mul_comm _ _)
end SubmodularDegree
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace SubmodularDegree
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
theorem fin_supp (x : AutomorphicRepresentationsGL.GA K (Fin N)) {m : ℕ} (c : Fin m → Fin N → K) (hc : LinearIndependent K c) :
    (Function.support fun v : Pl K => Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) (columnMatrix₄ c))).Finite := by
  refine (Filter.eventually_cofinite.1 (ev_one x.2 c hc)).subset fun v hv => ?_
  rw [Function.mem_support] at hv
  intro h; apply hv; rw [h, Real.log_one]
theorem basisDegree_cons_add_cons_le (x : AutomorphicRepresentationsGL.GA K (Fin N)) {k : ℕ} (a b : Fin N → K) (D : Fin k → Fin N → K)
    (hX : LinearIndependent K (Fin.cons b (Fin.cons a D) : Fin (k + 1 + 1) → Fin N → K)) :
    degB x (columnMatrix₄ (Fin.cons a D : Fin (k + 1) → Fin N → K)) + degB x (columnMatrix₄ (Fin.cons b D : Fin (k + 1) → Fin N → K)) ≤
      degB x (columnMatrix₄ D) + degB x (columnMatrix₄ (Fin.cons b (Fin.cons a D) : Fin (k + 1 + 1) → Fin N → K)) := by
  obtain ⟨hY, hZ, hD⟩ := linearIndependent_subfamilies_of_cons_cons hX
  have R0 : ∀ w : AutomorphicRepresentationsGL.RP K, Real.log (nuR w (x.1.1 w) (columnMatrix₄ (Fin.cons b (Fin.cons a D) : Fin (k + 1 + 1) → Fin N → K))) +
      Real.log (nuR w (x.1.1 w) (columnMatrix₄ D)) ≤ Real.log (nuR w (x.1.1 w) (columnMatrix₄ (Fin.cons a D : Fin (k + 1) → Fin N → K))) +
      Real.log (nuR w (x.1.1 w) (columnMatrix₄ (Fin.cons b D : Fin (k + 1) → Fin N → K))) := fun w => by
    simp only [nuR_columnMatrix_eq_gramDeterminant]; exact gr_loc ((x.1.1 w)) (AutomorphicRepresentationsGL.reE w) a b D hX
  have C0 : ∀ w : AutomorphicRepresentationsGL.CP K, Real.log (nuC w (x.1.2 w) (columnMatrix₄ (Fin.cons b (Fin.cons a D) : Fin (k + 1 + 1) → Fin N → K))) +
      Real.log (nuC w (x.1.2 w) (columnMatrix₄ D)) ≤ Real.log (nuC w (x.1.2 w) (columnMatrix₄ (Fin.cons a D : Fin (k + 1) → Fin N → K))) +
      Real.log (nuC w (x.1.2 w) (columnMatrix₄ (Fin.cons b D : Fin (k + 1) → Fin N → K))) := fun w => by
    simp only [nuC_columnMatrix_eq_gramDeterminant]; exact gr_loc ((x.1.2 w)) (AutomorphicRepresentationsGL.coE w) a b D hX
  have R := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => R0 w
  have C := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => C0 w
  simp only [Finset.sum_add_distrib] at R C
  have F : (∑ᶠ v : Pl K, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2)
        (columnMatrix₄ (Fin.cons b (Fin.cons a D) : Fin (k + 1 + 1) → Fin N → K)))) +
      ∑ᶠ v : Pl K, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) (columnMatrix₄ D)) ≤
      (∑ᶠ v : Pl K, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2)
        (columnMatrix₄ (Fin.cons a D : Fin (k + 1) → Fin N → K)))) +
      ∑ᶠ v : Pl K, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2)
        (columnMatrix₄ (Fin.cons b D : Fin (k + 1) → Fin N → K))) := by
    rw [← finsum_add_distrib (fin_supp x _ hX) (fin_supp x _ hD),
      ← finsum_add_distrib (fin_supp x _ hY) (fin_supp x _ hZ)]
    exact finsum_le_finsum' (((fin_supp x _ hX).union (fin_supp x _ hD)).subset (Function.support_add _ _))
      (((fin_supp x _ hY).union (fin_supp x _ hZ)).subset (Function.support_add _ _))
      fun v => nu_loc v _ a b D hX
  unfold degB
  simp only [← Finset.sum_div]
  linarith
theorem nu_nil {S : Type*} [NormedField S] [IsUltrametricDist S] (c : Fin 0 → Fin N → S) : nu c = 1 := by
  simp [nu, mn]
theorem basisDegree_columnMatrix_empty (x : AutomorphicRepresentationsGL.GA K (Fin N)) (c : Fin 0 → Fin N → K) : degB x (columnMatrix₄ c) = 0 := by
  simp [degB, nuR_columnMatrix_eq_gramDeterminant, nuC_columnMatrix_eq_gramDeterminant, nuF_columnMatrix_eq_nu, Gr_nil, nu_nil]
theorem deg_bot (x : AutomorphicRepresentationsGL.GA K (Fin N)) : deg x ⊥ = 0 := by
  have : ∀ m (hm : m = 0) (c : Fin m → Fin N → K), degB x (columnMatrix₄ c) = 0 := by
    rintro m rfl c; exact basisDegree_columnMatrix_empty x c
  exact this _ (finrank_bot K (Fin N → K)) _
theorem deg_step (h1 : DegreeInvariance) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (U : Submodule K (Fin N → K)) (a b : Fin N → K)
    (ha : a ∉ U) (hb : b ∉ U ⊔ K ∙ a) :
    deg x (U ⊔ K ∙ a) + deg x (U ⊔ K ∙ b) ≤ deg x U + deg x (U ⊔ K ∙ a ⊔ K ∙ b) := by
  set D : Fin (finrank K U) → Fin N → K := fun j => ((Module.finBasis K U j : U) : Fin N → K) with hDdef
  have hD : LinearIndependent K D := (Module.finBasis K U).linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hsD : Submodule.span K (Set.range D) = U := by
    have : Set.range D = U.subtype '' Set.range (Module.finBasis K U) := by rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, (Module.finBasis K U).span_eq, Submodule.map_subtype_top]
  have sY : Submodule.span K (Set.range (Fin.cons a D : Fin (finrank K U + 1) → Fin N → K)) = U ⊔ K ∙ a := by
    rw [Fin.range_cons, Submodule.span_insert, hsD, sup_comm]
  have sZ : Submodule.span K (Set.range (Fin.cons b D : Fin (finrank K U + 1) → Fin N → K)) = U ⊔ K ∙ b := by
    rw [Fin.range_cons, Submodule.span_insert, hsD, sup_comm]
  have hY : LinearIndependent K (Fin.cons a D : Fin (finrank K U + 1) → Fin N → K) :=
    linearIndependent_finCons.2 ⟨hD, by rwa [hsD]⟩
  have hX : LinearIndependent K (Fin.cons b (Fin.cons a D) : Fin (finrank K U + 1 + 1) → Fin N → K) :=
    linearIndependent_finCons.2 ⟨hY, by rwa [sY]⟩
  have sX : Submodule.span K (Set.range (Fin.cons b (Fin.cons a D) : Fin (finrank K U + 1 + 1) → Fin N → K)) =
      U ⊔ K ∙ a ⊔ K ∙ b := by
    rw [Fin.range_cons, Submodule.span_insert, sY, sup_comm]
  have hZ := (linearIndependent_subfamilies_of_cons_cons hX).2.1
  have e := basisDegree_cons_add_cons_le x a b D hX
  rw [(h1 K N x).1 _ _ _ hY sY, (h1 K N x).1 _ _ _ hZ sZ, (h1 K N x).1 _ _ _ hX sX] at e
  exact e
end SubmodularDegree
theorem deg_bot_and_submodular (h1 : DegreeInvariance) : ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (x : AutomorphicRepresentationsGL.GA K (Fin N)),
    deg x ⊥ = 0 ∧ ∀ W W', deg x W + deg x W' ≤ deg x (W ⊓ W') + deg x (W ⊔ W') := by
  intro K _ _ N x
  exact ⟨SubmodularDegree.deg_bot x, SubmodularDegree.submod_of_step (deg x) (fun U a b ha hb => SubmodularDegree.deg_step h1 x U a b ha hb)⟩
end C
end TwistedTraceFormula
end
end
