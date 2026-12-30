import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.Recurrence.RightTranslation
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalCutoff.DeterminantNearOne
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SatakeParameters.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_ptF
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

section
variable {R : Type} [CommRing R] {n : ℕ}
theorem transposeInv_mul₄ (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := Units.ext (transpose_mul _ _)
theorem transposeInv_one₂ : transposeInverse₃ (1 : GL (Fin n) R) = 1 := Units.ext (by simp [transposeInverse₃])
theorem scalar_mul_comm_gl₂ (t : Rˣ) (g : GL (Fin n) R) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  have : (blockScalarDiagonal n t : GL (Fin n) R).val = Matrix.scalar _ t.val := by
    ext a b; simp [blockScalarDiagonal, Matrix.scalar_apply, diagonal_apply]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, this]
  exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq
theorem uni_val {i : ℕ} (x : Blk n i → R) (a b : Fin n) : (uni x).val a b = (if a = b then 1 else 0) + if h : a.val < i ∧ i ≤ b.val then x ⟨(a, b), h⟩ else 0 := by
  show (1 + blk x) a b = _
  rw [Matrix.add_apply, one_apply, blk, of_apply]
theorem unipotent_block_condition {i : ℕ} (x : Blk n i → R) : IsUnipotentTrivialColumns₂ i (uni x) := by
  refine ⟨fun a b h => ?_, fun a b h h' => ?_⟩
  · have : b.val ≤ a.val := h
    rw [uni_val, dif_neg (by omega), add_zero]
  · rw [uni_val, if_neg h', dif_neg (by omega), add_zero]
end

theorem cell {K : Type} [Field K] {m : ℕ} (g : GL (Fin (m + 1)) K) (hg : g.val (Fin.last m) (Fin.last m) ≠ 0) :
    ∃ z p y, IsUnipotentFromRow m p ∧ IsUnipotentTrivialColumns₂ m y ∧ g = blockScalarDiagonal (m + 1) z * p * transposeInverse₃ y := by
  let y : GL (Fin (m + 1)) K := uni (i := m) fun p => -g.val (Fin.last m) p.1.1 / g.val (Fin.last m) (Fin.last m)
  refine ⟨Units.mk0 _ hg, (blockScalarDiagonal (m + 1) (Units.mk0 _ hg))⁻¹ * g * transposeInverse₃ y⁻¹, y, fun a b ha _ => ?_, unipotent_block_condition _, ?_⟩
  · obtain rfl : a = Fin.last m := Fin.ext (by have := a.2; simp only [Fin.val_last]; omega)
    have e : (g * transposeInverse₃ y⁻¹).val (Fin.last m) b = if Fin.last m = b then g.val (Fin.last m) (Fin.last m) else 0 := by
      show (g.val * y.valᵀ) _ _ = _
      simp only [Matrix.mul_apply, transpose_apply, y, uni_val, mul_add, Finset.sum_add_distrib]
      rw [Fin.sum_univ_castSucc (fun c => g.val (Fin.last m) c * dite _ _ _), Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))) fun c _ => by rw [dif_neg (by simp), mul_zero]]
      by_cases hb : Fin.last m = b
      · subst hb; simp
      · have : b.val < m := by have := b.2; have : b.val ≠ m := fun e => hb (Fin.ext e.symm); omega
        simp [hb, this]; field_simp; ring
    rw [mul_assoc]
    show (Matrix.diagonal _ * (g * transposeInverse₃ y⁻¹).val : Matrix (Fin (m + 1)) (Fin (m + 1)) K) _ _ = _
    rw [diagonal_mul, e]
    split_ifs with h1 h2
    · simp [hg]
    · simp
    · simp at h1
    · simp
  · rw [mul_assoc, mul_assoc, mul_assoc, ← transposeInv_mul₄, inv_mul_cancel, transposeInv_one₂, mul_one, mul_inv_cancel_left]

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

theorem nudge (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k (m + 1)) {t : v.adicCompletion k} (t0 : t ≠ 0) (t1 : ‖t‖ ≤ 1) (g : GL (Fin (m + 1)) (v.adicCompletion k)) :
    ∃ u ∈ PrincipalCongruenceSubgroup₉ v (m + 1) t, (g * u).val (Fin.last m) (Fin.last m) ≠ 0 := by
  by_cases hg : g.val (Fin.last m) (Fin.last m) = 0
  swap
  · exact ⟨1, ⟨one_mem _, fun a b => by simp⟩, by rwa [mul_one]⟩
  obtain ⟨a, ha⟩ : ∃ a, g.val (Fin.last m) a ≠ 0 := by
    by_contra h
    push Not at h
    have : (g.val * g.inv) (Fin.last m) (Fin.last m) = 0 := by simp [Matrix.mul_apply, h]
    rw [g.val_inv] at this; simp at this
  have ha' : a.val < m := by
    have := a.2
    have : a.val ≠ m := fun e => ha (by rw [show a = Fin.last m from Fin.ext e]; exact hg)
    omega
  let x : Blk (m + 1) m → v.adicCompletion k := fun p => if p.1.1 = a then t else 0
  have hx : ∀ a b, ‖blk x a b‖ ≤ ‖t‖ := fun a b => by
    simp only [blk, of_apply, x]; split_ifs <;> simp
  have o1 : ∀ a b, ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k)) a b‖ ≤ 1 := fun a b => by rw [one_apply]; split_ifs <;> simp
  refine ⟨uni x, ⟨(C.ko v _).2 fun a b => ⟨norm_add_le_of_le_adicCompletion B _ _ (o1 a b) ((hx a b).trans t1), ?_⟩, fun a b => ?_⟩, ?_⟩
  · show ‖(1 - blk x) a b‖ ≤ 1
    rw [Matrix.sub_apply, sub_eq_add_neg]; exact norm_add_le_of_le_adicCompletion B _ _ (o1 a b) (by rw [norm_neg]; exact (hx a b).trans t1)
  · show ‖(1 + blk x - 1) a b‖ ≤ _
    rw [add_sub_cancel_left]; exact hx a b
  · show (g.val * (1 + blk x)) _ _ ≠ 0
    rw [mul_add, mul_one, Matrix.add_apply, hg, zero_add, Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [blk, x, ha', ha, t0]
    · intro b _ hb; simp [blk, x, hb]
    · simp

theorem bd_pos {K : Type} [NormedField K] (d : ℕ) (σ : ℝ) (t : Fin m → Kˣ) : 0 < bd d σ t :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (norm_pos_iff.2 (t i).ne_zero) _
theorem bd_mul {K : Type} [NormedField K] (d : ℕ) (σ : ℝ) (t s : Fin m → Kˣ) : bd d σ (t * s) = bd d σ t * bd d σ s := by
  unfold bd
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.mul_apply, Units.val_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

def HasTorusBound₂ (w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) : Prop := ∀ σ : ℝ, 0 < σ → ∀ g, ∃ C : ℝ, ∀ t, ‖w (up m.le_succ (dg t) * g)‖ ≤ C * bd 1 σ t

theorem HasTorusBound₂.act {w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (h : HasTorusBound₂ w) (μ) : HasTorusBound₂ (act μ w) := fun σ hσ g => by
  choose C hC using h σ hσ
  refine ⟨∑ y ∈ μ.support, ‖μ y‖ * C (g * y), fun t => (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _ t) (norm_nonneg _)

theorem HasTorusBound₂.sum {ι : Type} (s : Finset ι) {w : ι → GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (h : ∀ i, HasTorusBound₂ (w i)) : HasTorusBound₂ fun g => ∑ i ∈ s, w i g := fun σ hσ g => by
  choose C hC using fun i => h i σ hσ g
  exact ⟨∑ i ∈ s, C i, fun t => (norm_sum_le _ _).trans (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hC i t)⟩

theorem HasTorusBound₂.mul {w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (h : HasTorusBound₂ w) (c : ℂ) : HasTorusBound₂ fun g => w g * c := fun σ hσ g => by
  obtain ⟨C, hC⟩ := h σ hσ g
  exact ⟨‖c‖ * C, fun t => by rw [norm_mul, mul_comm, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)⟩

theorem HasTorusBound₂.pt (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k (m + 1)) {w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (h : HasTorusBound₂ w) {t : v.adicCompletion k} (t0 : t ≠ 0)
    (hl : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v (m + 1) t, ∀ g, w (g * κ) = w g) (σ : ℝ) (hσ : 0 < σ) : UniformTorusBound 1 σ fun _ : Unit => w := fun Ω hΩ => by
  choose D hD using h σ hσ
  obtain ⟨s, hs⟩ := hΩ.elim_finite_subcover (fun g => {x | g⁻¹ * x ∈ KlS B C v t}) (fun g => (isOpen_congruenceSubgroup₄ B C v t0).preimage (continuous_const.mul continuous_id))
    fun x _ => Set.mem_iUnion.2 ⟨x, by simp⟩
  refine ⟨∑ g ∈ s, |D g|, fun _ t o ho => ?_⟩
  obtain ⟨g, hg, hx⟩ := Set.mem_iUnion₂.1 (hs ho)
  have := hl _ hx (up m.le_succ (dg t) * g)
  rw [mul_assoc, mul_inv_cancel_left] at this
  beta_reduce
  rw [this]
  exact (hD g t).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (f := fun g => |D g|) (fun _ _ => abs_nonneg _) hg)) (bd_pos _ _ _).le)

theorem tb0 (w : GL (Fin (0 + 1)) (v.adicCompletion k) → ℂ) : HasTorusBound₂ w := fun σ _ g =>
  ⟨‖w (up (Nat.le_succ 0) (dg 1) * g)‖, fun t => by rw [Subsingleton.elim t 1]; simp [bd]⟩

theorem dense (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hi : LocalIwasawaDecomposition₃) {w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (hN : ∀ y g, Uni y → ‖w (y * g)‖ = ‖w g‖)
    (hZ : ∀ z, ∃ c : ℂ, ∀ g, w (blockScalarDiagonal (m + 1) z * g) = c * w g) {t : v.adicCompletion k} (t0 : t ≠ 0) (t1 : ‖t‖ ≤ 1) (hl : GammaMultiplicativity.IsCongruenceRightInvariant v t w)
    (hG : ∀ y, IsUnipotentTrivialColumns₂ m y → HasTemperedWhittakerBound v fun g => w (g * transposeInverse₃ y)) : HasTorusBound₂ w := fun σ hσ g => by
  obtain ⟨u, hu, h⟩ := nudge (hb k) (hc k _) t0 t1 g
  obtain ⟨z, p, y, hp, hy, e⟩ := cell _ h
  obtain ⟨y', h, hy', rfl⟩ := ((hm _ _).qz m m.le_succ p).1 hp
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₂.exUnif v
  obtain ⟨l, ⟨y₁, x, h1, hx, rfl⟩, -⟩ := hi k v m ϖ hϖ h
  obtain ⟨D, hD⟩ := hG y hy σ hσ
  obtain ⟨c, hz⟩ := hZ z
  set s : Fin m → (v.adicCompletion k)ˣ := fun j => ϖ ^ l j
  refine ⟨‖c‖ * (D * bd 1 σ s), fun τ => ?_⟩
  have q1 : IsUnipotentFromRow m (up m.le_succ (dg τ))⁻¹ := ((hm _ _).qs m).2.2 _ ((((hm _ _).up m m.le_succ _).2.1 m le_rfl).2 ((hm _ m).z0 _).2.2.2.2.1)
  have u1 := (((hm _ _).nor m m _ y' le_rfl q1 hy').1).1
  rw [inv_inv] at u1
  have u2 : Uni (up m.le_succ (dg τ * y₁ * (dg τ)⁻¹)) :=
    ((hm _ _).z0 _).1.2 ((((hm _ _).up m m.le_succ _).2.1 0 (Nat.zero_le _)).2 (((hm _ _).z0 _).1.1 (TorusLaurentExpansion.unipotent_diagonal_conj₂ τ h1)))
  rw [← hl u hu.1 hu.2, mul_assoc, e, mul_assoc, ← mul_assoc _ (blockScalarDiagonal _ _), ← scalar_mul_comm_gl₂, mul_assoc, hz,
    show up m.le_succ (dg τ) * (y' * up m.le_succ (y₁ * dg s * x) * transposeInverse₃ y) = (up m.le_succ (dg τ) * y' * (up m.le_succ (dg τ))⁻¹) * (up m.le_succ (dg τ * y₁ * (dg τ)⁻¹) *
      (up m.le_succ (dg (τ * s) * x) * transposeInverse₃ y)) by rw [(hm _ _).dg.1]; simp only [map_mul, map_inv]; group, norm_mul, hN _ _ u1, hN _ _ u2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hD _ x hx).trans_eq ?_) (norm_nonneg _)
  rw [bd_mul]; ring

end GeneralLinearForms.Proofs₂.FiniteTemperedness_ptF
