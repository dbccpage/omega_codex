import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FinitePlaceLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet

namespace GeneralLinearForms.Proofs₂.TorusLaurentExpansion

section pure
variable {R : Type} [CommRing R] {n : ℕ}

theorem diagonal_conj_apply₄ (t : Fin n → Rˣ) (Y : GL (Fin n) R) (a b : Fin n) :
    (dg t * Y * (dg t)⁻¹).val a b = t a * Y.val a b * ((t b)⁻¹ : Rˣ) := by
  have : ((dg t)⁻¹ : GL (Fin n) R).val = diagonal fun i => (((t i)⁻¹ : Rˣ) : R) := rfl
  have h2 : (dg t : GL (Fin n) R).val = diagonal fun i => (t i : R) := rfl
  rw [Units.val_mul, Units.val_mul, this, h2, mul_diagonal, diagonal_mul]

theorem unipotent_diagonal_conj₂ (t : Fin n → Rˣ) {Y : GL (Fin n) R} (hY : Uni Y) : Uni (dg t * Y * (dg t)⁻¹) := by
  intro a b hab
  rw [diagonal_conj_apply₄, hY a b hab]
  split_ifs with h
  · subst h; simp
  · simp

theorem uni_inv (hm : St_mat) {Y : GL (Fin n) R} (hY : Uni Y) : Uni Y⁻¹ := by
  have h := (hm R n).z0
  rw [(h _).2.1] at hY ⊢
  exact ((hm R n).zs 0).2.2 Y hY

theorem diagonal_mul_comm (hm : St_mat) (t t' : Fin n → Rˣ) : dg t * dg t' = dg t' * dg t := by
  rw [← (hm R n).dg.1, ← (hm R n).dg.1, mul_comm]

theorem move (hm : St_mat) (δ τ T : Fin n → Rˣ) (Y : GL (Fin n) R) :
    dg δ * dg τ * Y * dg T = (dg (δ * τ) * Y * (dg (δ * τ))⁻¹) * (dg τ * dg T * dg δ) := by
  have e : dg τ * dg T * dg δ = dg (δ * τ) * dg T := by
    rw [(hm R n).dg.1, diagonal_mul_comm hm (τ) T, mul_assoc, diagonal_mul_comm hm τ δ, ← mul_assoc, diagonal_mul_comm hm T δ, mul_assoc, diagonal_mul_comm hm T τ, mul_assoc]
  rw [e, (hm R n).dg.1]; group

theorem diagonal_mul_mul_diagonal_eq_conj_mul (τ T : Fin n → Rˣ) (Y : GL (Fin n) R) :
    dg τ * Y * dg T = (dg τ * Y * (dg τ)⁻¹) * (dg τ * dg T) := by group
end pure

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem norm_sum_le_adicCompletion₂ (hb : AdeleComponentProperties k) (u : Pl k) {ι : Type} (s : Finset ι) (f : ι → u.adicCompletion k) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (((hb.nrm u (f a)).2.2 _).2).trans (max_le (h a (Finset.mem_insert_self ..)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_mul_entry_le₃ (hb : AdeleComponentProperties k) (u : Pl k) (A B : Matrix (Fin n) (Fin n) (u.adicCompletion k)) {M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hA : ∀ a b, ‖A a b‖ ≤ M) (hB : ∀ a b, ‖B a b‖ ≤ M') (a b : Fin n) : ‖(A * B) a b‖ ≤ M * M' := by
  rw [Matrix.mul_apply]
  refine norm_sum_le_adicCompletion₂ hb u _ _ (mul_nonneg hM hM') fun c _ => ?_
  rw [norm_mul]; exact mul_le_mul (hA a c) (hB c b) (norm_nonneg _) hM

theorem ev_add (u : Pl k) (x y : u.adicCompletion k) : ev u (x + y) = ev u x + ev u y :=
  Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)

theorem psi_one (hb : St_bas) (hp : St_psi) (u : Pl k) (c : k) (x : u.adicCompletion k)
    (h : ‖algebraMap k (u.adicCompletion k) c‖ * ‖x‖ ≤ 1) : psi (algebraMap k _ c * ev u x) = 1 := by
  have hI : IsIntegralAdele₂ (algebraMap k (Ad k) c * ev u x) := by
    intro v
    rw [map_mul]
    by_cases hv : v = u
    · subst hv; rw [((hb k).alg c).2.1, ((hb k).ev v x).2.1, norm_mul]; exact h
    · rw [((hb k).ev u x).2.2 v hv, mul_zero, norm_zero]; exact zero_le_one
  rw [(hp k).2.2.2.2 _ hI, map_mul, ((hb k).ev u x).1, mul_zero]
  simp [ee]

theorem psi_close (hb : St_bas) (hp : St_psi) (u : Pl k) (c : k) (x y : u.adicCompletion k)
    (h : ‖algebraMap k (u.adicCompletion k) c‖ * ‖x - y‖ ≤ 1) : psi (algebraMap k _ c * ev u x) = psi (algebraMap k _ c * ev u y) := by
  have : x = (x - y) + y := by ring
  rw [this, ev_add, mul_add, (hp k).1, psi_one hb hp u c _ h, one_mul]

theorem sub_one_le (hb : AdeleComponentProperties k) (u : Pl k) (x : u.adicCompletion k) (hx : ‖x‖ = 1) : ‖x - 1‖ ≤ 1 := by
  have := ((hb.nrm u x).2.2 (-1)).2
  rw [norm_neg, norm_one, hx, max_self] at this
  simpa [sub_eq_add_neg] using this

theorem sup_close (hb : AdeleComponentProperties k) (u : Pl k) (τ : Fin n → (u.adicCompletion k)ˣ) (Y : GL (Fin n) (u.adicCompletion k)) (i : ℕ)
    (x : (u.adicCompletion k)ˣ) (hx : ‖x.val‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a b : Fin n, a.val + 1 = i → b.val = i → ‖(τ a).val * Y.val a b * ((τ b)⁻¹ : (u.adicCompletion k)ˣ).val‖ ≤ ε) :
    ‖sup 0 (dg ((fun j : Fin n => if j.val < i then x else 1) * τ) * Y * (dg ((fun j : Fin n => if j.val < i then x else 1) * τ))⁻¹)
      - sup 0 (dg τ * Y * (dg τ)⁻¹)‖ ≤ ε := by
  unfold sup
  rw [← Finset.sum_sub_distrib]
  refine norm_sum_le_adicCompletion₂ hb u _ _ hε fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine norm_sum_le_adicCompletion₂ hb u _ _ hε fun b _ => ?_
  by_cases hab : 0 ≤ a.val ∧ a.val + 1 = b.val
  · rw [if_pos hab, if_pos hab, diagonal_conj_apply₄, diagonal_conj_apply₄]
    simp only [Pi.mul_apply, mul_inv, Units.val_mul]
    by_cases h1 : b.val < i
    · have h2 : a.val < i := by omega
      rw [if_pos h1, if_pos h2]
      have : (x.val * (τ a).val * Y.val a b * ((x⁻¹ : (u.adicCompletion k)ˣ).val * ((τ b)⁻¹ : (u.adicCompletion k)ˣ).val)) =
          (x.val * (x⁻¹ : (u.adicCompletion k)ˣ).val) * ((τ a).val * Y.val a b * ((τ b)⁻¹ : (u.adicCompletion k)ˣ).val) := by ring
      rw [this, Units.mul_inv, one_mul, sub_self, norm_zero]; exact hε
    · rw [if_neg h1]
      by_cases h2 : a.val < i
      · rw [if_pos h2]
        have : (x.val * (τ a).val * Y.val a b * (((1 : (u.adicCompletion k)ˣ)⁻¹ : (u.adicCompletion k)ˣ).val * ((τ b)⁻¹ : (u.adicCompletion k)ˣ).val)) -
          (τ a).val * Y.val a b * ((τ b)⁻¹ : (u.adicCompletion k)ˣ).val =
          (x.val - 1) * ((τ a).val * Y.val a b * ((τ b)⁻¹ : (u.adicCompletion k)ˣ).val) := by simp; ring
        rw [this, norm_mul]
        calc _ ≤ 1 * ε := mul_le_mul (sub_one_le hb u _ hx) (h a b (by omega) (by omega)) (norm_nonneg _) zero_le_one
          _ = ε := one_mul _
      · rw [if_neg h2]; simp [hε]
  · rw [if_neg hab, if_neg hab, sub_self, norm_zero]; exact hε

theorem norm_entry_le_localMatrixSize (u : Pl k) (y : GL (Fin n) (u.adicCompletion k)) (a b : Fin n) : ‖y.val a b‖ ≤ localMatrixSize u y :=
  (norm_le_pi_norm (fun p : Fin n × Fin n => y.val p.1 p.2) (a, b)).trans ((le_max_left _ _).trans (le_max_right _ _))
theorem norm_inv_entry_le_localMatrixSize (u : Pl k) (y : GL (Fin n) (u.adicCompletion k)) (a b : Fin n) : ‖y.inv a b‖ ≤ localMatrixSize u y :=
  (norm_le_pi_norm (fun p : Fin n × Fin n => y.inv p.1 p.2) (a, b)).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem szv_nonneg (u : Pl k) (y : GL (Fin n) (u.adicCompletion k)) : 0 ≤ localMatrixSize u y := zero_le_one.trans (le_max_left _ _)

theorem norm_unipotent_entry_le_localMatrixSize_sq (hb : St_bas) (hc : St_cmp) (hm : St_mat) (u : Pl k) (κ y Y x : GL (Fin n) (u.adicCompletion k)) (T : Fin n → (u.adicCompletion k)ˣ)
    (hκ : κ ∈ KO u n) (hx : x ∈ KO u n) (hY : Uni Y) (e : κ * y = Y * dg T * x) (a b : Fin n) : ‖Y.val a b‖ ≤ localMatrixSize u y * localMatrixSize u y := by
  have s0 := szv_nonneg u y
  have e1 : Y * dg T = κ * y * x⁻¹ := by rw [e]; group
  have e2 : (dg T)⁻¹ * Y⁻¹ = x * (y⁻¹ * κ⁻¹) := by
    have : x = (Y * dg T)⁻¹ * (κ * y) := by rw [e]; group
    rw [this]; group
  have k1 := ((hc k n).ko u κ).1 hκ
  have k2 := ((hc k n).ko u x).1 hx
  have b1 : ‖Y.val a b * (T b).val‖ ≤ localMatrixSize u y := by
    have : (Y * dg T).val a b = Y.val a b * (T b).val := by
      have h2 : (dg T : GL (Fin n) (u.adicCompletion k)).val = diagonal fun i => (T i).val := rfl
      rw [Units.val_mul, h2, mul_diagonal]
    rw [← this, e1, Units.val_mul, Units.val_mul]
    have := norm_mul_entry_le₃ (hb k) u (κ.val * y.val) (x⁻¹).val (M := 1 * localMatrixSize u y) (M' := 1) (by positivity) zero_le_one
      (norm_mul_entry_le₃ (hb k) u _ _ zero_le_one s0 (fun a b => (k1 a b).1) (norm_entry_le_localMatrixSize u y)) (fun a b => (k2 a b).2) a b
    simpa using this
  have b2 : ‖((T b)⁻¹ : (u.adicCompletion k)ˣ).val‖ ≤ localMatrixSize u y := by
    have : ((dg T)⁻¹ * Y⁻¹).val b b = ((T b)⁻¹ : (u.adicCompletion k)ˣ).val := by
      have h2 : ((dg T)⁻¹ : GL (Fin n) (u.adicCompletion k)).val = diagonal fun i => ((T i)⁻¹ : (u.adicCompletion k)ˣ).val := rfl
      rw [Units.val_mul, h2, diagonal_mul, uni_inv hm hY b b le_rfl, if_pos rfl, mul_one]
    rw [← this, e2, Units.val_mul, Units.val_mul]
    have := norm_mul_entry_le₃ (hb k) u x.val ((y⁻¹).val * (κ⁻¹).val) (M := 1) (M' := localMatrixSize u y * 1) zero_le_one (by positivity) (fun a b => (k2 a b).1)
      (norm_mul_entry_le₃ (hb k) u _ _ s0 zero_le_one (norm_inv_entry_le_localMatrixSize u y) (fun a b => (k1 a b).2)) b b
    simpa using this
  have : Y.val a b = (Y.val a b * (T b).val) * ((T b)⁻¹ : (u.adicCompletion k)ˣ).val := by rw [mul_assoc, Units.mul_inv, mul_one]
  rw [this, norm_mul]
  exact mul_le_mul b1 b2 (norm_nonneg _) s0

end GeneralLinearForms.Proofs₂.TorusLaurentExpansion
