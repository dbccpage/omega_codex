import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GaugeBounds.DifferenceBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.GaugeEstimate

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaugeEstimate
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GodementJacquet.AdelicHeight

open GeneralLinearForms.Proofs₂.SmoothVectorGaugeEstimate GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem semi (t : Fin n → (Ad k)ˣ) (o : G k n) (i : Fin n) (b : i.val + 1 < n) (x : Ad k) :
    dg t * o * (o⁻¹ * el i x * o) = el i ((rt t i).val * x) * (dg t * o) := by
  have e : dg t * el i x = el i ((rt t i).val * x) * dg t := Units.ext (by
    rw [Units.val_mul, Units.val_mul, (elementary_val_inv i b _).1, (elementary_val_inv i b _).1]
    rw [mul_add, add_mul, mul_one, one_mul, add_right_inj]
    refine Matrix.ext fun a' b' => ?_
    simp only [dg, diagonal_mul, mul_diagonal, Matrix.single_apply]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      simp [rt, b, mul_right_comm _ x]
    · simp)
  rw [show dg t * o * (o⁻¹ * el i x * o) = (dg t * el i x) * o by group, e, mul_assoc]

theorem tw (M : MatApi (Ad k) n) {c : k} {W : G k n → ℂ} (hN : ∀ y g, Uni y → W (y * g) = psi (algebraMap k _ c * sup 0 y) * W g)
    (i : Fin n) (b : i.val + 1 < n) (x : Ad k) (g : G k n) (j : ℕ) : W (el i x ^ j * g) = psi (algebraMap k _ c * x) ^ j * W g := by
  obtain ⟨d1, -, d2⟩ := M.col (i + 1) (Pi.single (.last _) x) 0
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, hN (el i x) _ d1.1, ih, el, d2, if_pos ⟨by omega, b⟩, lst_eq_apply_last₂, Pi.single_eq_same, pow_succ', mul_assoc]

theorem conj_elementary_eq_archimedeanEmbedding (A : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (M : MatApi (Ad k) n) (o : G k n) (i : Fin n) (b : i.val + 1 < n) (x : EE k) :
    o⁻¹ * el i (infiniteInclusion x) * o = jE ((glInfiniteComponent o)⁻¹ * el i x * glInfiniteComponent o) := by
  have mp := fun (R' : Type) [CommRing R'] (f : Ad k →+* R') (i : Fin n) x =>
    show GeneralLinearGroup.map f (el i x) = el i (f x) from ((M.map R' f).1 _ _).trans (congrArg _ (funext fun j =>
      Pi.apply_single (fun _ => f) (fun _ => map_zero f) _ _ _))
  have e0 : ∀ (R' : Type) [CommRing R'] (i : Fin n), i.val + 1 < n → el i (0 : R') = 1 := fun R' _ i b =>
    Units.ext (by simp [(elementary_val_inv i b _).1])
  exact hc.ext _ _ (by
    rw [(hc.jE _).1, map_mul, map_mul, map_inv, show glInfiniteComponent (el i _) = _ from mp _ pinf i _, (A.infiniteEmbeddingComponents x).1]) fun v => by
    rw [(hc.jE _).2, map_mul, map_mul, map_inv, show gv v (el i _) = _ from mp _ (pv v) i _, (A.infiniteEmbeddingComponents x).2, e0 _ i b,
      mul_one, inv_mul_cancel]

theorem norm_conj_elementary_sub_one_le {b₀ : ℝ} {w : GL (Fin n) (EE k)} (hw : ∀ a b, ‖w.val a b‖ ≤ b₀ ∧ ‖w.inv a b‖ ≤ b₀) (i : Fin n) (b : i.val + 1 < n) (x : EE k) :
    ‖(w⁻¹ * el i x * w).val - 1‖ ≤ n * |b₀| * (n * |b₀|) * n * ‖x‖ := by
  rw [show (w⁻¹ * el i x * w).val - 1 = w.inv * single i ⟨i + 1, b⟩ x * w.val by
    rw [Units.val_mul, Units.val_mul, (elementary_val_inv i b _).1, mul_add, add_mul, mul_one, Units.inv_mul, add_sub_cancel_left]; rfl]
  calc _ ≤ n * |b₀| * (n * ‖x‖) * (n * |b₀|) :=
        norm_mul_le_of_le (norm_mul_le_of_le (nrm_le (abs_nonneg _) fun a b =>
          (hw a b).2.trans (le_abs_self _)) (nrm_le (norm_nonneg _) fun a b => by
          rw [Matrix.single_apply]; split_ifs <;> simp)) (nrm_le (abs_nonneg _) fun a b => (hw a b).1.trans (le_abs_self _))
    _ = _ := by ring

theorem decay (A : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (hp : St_psi) (M : MatApi (Ad k) n) (ht : AdelicHeightRules k n) {c : k} (c0 : c ≠ 0) {r : ℕ} {W : G k n → ℂ}
    (hN : ∀ y g, Uni y → W (y * g) = psi (algebraMap k _ c * sup 0 y) * W g)
    (hD : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : G k n) (y : GL (Fin n) (EE k)), ‖y.val - 1‖ ≤ 1 / 2 →
      ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * W (g * jE (y ^ j))‖ ≤ C * hh g ^ r * ‖y.val - 1‖ ^ N) (b₀ : ℝ) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : Fin n → (Ad k)ˣ) (o : G k n), (∀ a b, ‖(glInfiniteComponent o).val a b‖ ≤ b₀ ∧ ‖(glInfiniteComponent o).inv a b‖ ≤ b₀) →
      ‖W (dg t * o)‖ ≤ B * hh (dg t * o) ^ r ∧
      ∀ i : Fin n, i.val + 1 < n → ‖W (dg t * o)‖ * (1 + ‖pinf (rt t i).val‖) ^ N ≤ B * hh (dg t * o) ^ r := by
  obtain ⟨Bh, hB⟩ := half c0
  obtain ⟨C0, p0, h0⟩ := hD 0
  obtain ⟨CN, pN, hN'⟩ := hD N
  set Q : ℝ := n * |b₀| * (n * |b₀|) * n * |Bh| with hQ
  have Q0 : 0 ≤ Q := by positivity
  have R1 : (1 : ℝ) ≤ (1 + (1 + 2 * Q)) ^ N := one_le_pow₀ (by linarith)
  refine ⟨C0 * (1 + (1 + 2 * Q)) ^ N + CN * Q ^ N, by positivity, fun t o ho => ?_⟩
  generalize hg : dg t * o = g
  have h : 0 ≤ hh g ^ r := pow_nonneg (zero_le_one.trans (ht.one g).1) r
  have triv : ‖W g‖ ≤ C0 * hh g ^ r := by simpa using h0 g 1 (by simp)
  have q1 : 0 ≤ CN * Q ^ N * hh g ^ r := by positivity
  have q2 : 0 ≤ C0 * hh g ^ r := by positivity
  refine ⟨by nlinarith, fun i b => ?_⟩
  by_cases hβ : ‖pinf (rt t i).val‖ ≤ 1 + 2 * Q
  · calc _ ≤ C0 * hh g ^ r * (1 + (1 + 2 * Q)) ^ N :=
          mul_le_mul triv (pow_le_pow_left₀ (by positivity) (by linarith) N) (by positivity) q2
      _ ≤ _ := by nlinarith
  push Not at hβ
  obtain ⟨x, x1, x2⟩ := hB _ ((rt t i).isUnit.map pinf).ne_zero
  set y := (glInfiniteComponent o)⁻¹ * el i x * glInfiniteComponent o with hy
  have ny : ‖y.val - 1‖ * ‖pinf (rt t i).val‖ ≤ Q := by
    refine (mul_le_mul_of_nonneg_right (norm_conj_elementary_sub_one_le ho i b x) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (x2.trans (le_abs_self _)) (by positivity)
  have y0 := norm_nonneg (y.val - 1)
  have yh : ‖y.val - 1‖ ≤ 1 / 2 := by
    by_contra hh'
    push Not at hh'
    nlinarith
  have term : ∀ j : ℕ, W (g * jE (y ^ j)) = (-1) ^ j * W g := fun j => by
    have s : SemiconjBy g (jE y) (el i ((rt t i).val * infiniteInclusion x)) := by
      rw [hy, ← conj_elementary_eq_archimedeanEmbedding A hc M o i b x, ← hg]; exact semi t o i b _
    rw [map_pow, (s.pow_right j).eq, tw M hN i b, A.ext (_ * _)
      (infiniteInclusion (mixedEmbedding k c * pinf (rt t i).val * x)) (by simp [(A.infiniteEmbeddingComponents _).1, (A.alg c).1, mul_assoc])
      fun v => by simp [(A.infiniteEmbeddingComponents _).2], psi_archimedean_inclusion A hp, x1]
  have sm : ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * W (g * jE (y ^ j)) = 2 ^ N * W g := by
    have : ((2 : ℂ) ^ N) = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℂ) := by exact_mod_cast (Nat.sum_range_choose N).symm
    rw [this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [term]
    have e1 : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
    linear_combination ((N.choose j : ℂ) * W g) * e1
  have key := hN' g y yh
  rw [sm, norm_mul, norm_pow, Complex.norm_ofNat] at key
  have b0 := norm_nonneg (pinf (rt t i).val)
  calc _ ≤ ‖W g‖ * (2 * ‖pinf (rt t i).val‖) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) N) (norm_nonneg _)
    _ = 2 ^ N * ‖W g‖ * ‖pinf (rt t i).val‖ ^ N := by rw [mul_pow]; ring
    _ ≤ CN * hh g ^ r * ‖y.val - 1‖ ^ N * ‖pinf (rt t i).val‖ ^ N := mul_le_mul_of_nonneg_right key (by positivity)
    _ = CN * hh g ^ r * (‖y.val - 1‖ * ‖pinf (rt t i).val‖) ^ N := by rw [mul_pow]; ring
    _ ≤ CN * hh g ^ r * Q ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ny N) (by positivity)
    _ ≤ _ := by nlinarith

end GeneralLinearForms.Proofs₂.GaugeEstimate
