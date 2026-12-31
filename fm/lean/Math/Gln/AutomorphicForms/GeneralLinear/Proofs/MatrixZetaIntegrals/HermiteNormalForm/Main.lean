import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.HermiteNormalForm.TriangularReduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteNormalFormCosets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ}

def mt (π : Fin n → kv v) (f : Fin n → Fin n → kv v) : Matrix (Fin n) (Fin n) (kv v) :=
  of fun a b => if a = b then π a else if a < b then f a b else 0

theorem hermiteMatrix_of_lt_lower (π : Fin n → kv v) (f : Fin n → Fin n → kv v) (a b : Fin n) (h : b < a) : mt v π f a b = 0 := by
  simp [mt, h.ne', not_lt.2 h.le]

theorem mt_apply_diagonal (π : Fin n → kv v) (f : Fin n → Fin n → kv v) (a : Fin n) : mt v π f a a = π a := by
  simp [mt]

theorem hermiteMatrix_of_lt_upper (π : Fin n → kv v) (f : Fin n → Fin n → kv v) (a b : Fin n) (h : a < b) : mt v π f a b = f a b := by
  simp [mt, h.ne, h]

theorem det_hermiteMatrix_ne_zero (π : Fin n → kv v) (hπ : ∀ a, π a ≠ 0) (f : Fin n → Fin n → kv v) : (mt v π f).det ≠ 0 := by
  rw [Matrix.det_of_upperTriangular (fun a b h => hermiteMatrix_of_lt_lower v π f a b h)]
  simp only [mt_apply_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun a _ => hπ a

def X (π : Fin n → kv v) (hπ : ∀ a, π a ≠ 0) (f : Fin n → Fin n → kv v) : GL (Fin n) (kv v) :=
  GeneralLinearGroup.mkOfDetNeZero (mt v π f) (det_hermiteMatrix_ne_zero v π hπ f)

theorem X_val (π : Fin n → kv v) (hπ : ∀ a, π a ≠ 0) (f : Fin n → Fin n → kv v) : (X v π hπ f).val = mt v π f := rfl

theorem i_prod (hB : AdeleComponentProperties k) (A B : Matrix (Fin n) (Fin n) (kv v)) (hA : ∀ a b, ‖A a b‖ ≤ 1) (hB' : ∀ a b, ‖B a b‖ ≤ 1) (a b : Fin n) :
    ‖(A * B) a b‖ ≤ 1 := by
  rw [Matrix.mul_apply]
  exact i_sum v hB _ _ fun c _ => i_mul v (hA a c) (hB' c b)

theorem card_P (N : Fin n → ℝ) (R : Fin n → Finset (kv v)) (hR : ∀ a, ((R a).card : ℝ) = N a) :
    ((Fintype.piFinset fun a : Fin n => Fintype.piFinset fun b : Fin n => if a < b then R a else {0}).card : ℝ) =
      ∏ a : Fin n, N a ^ (n - 1 - a.val) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have : ∀ b ∈ Finset.univ, (((if a < b then R a else {0} : Finset (kv v)).card : ℕ) : ℝ) = if a < b then N a else 1 := by
    intro b _
    split_ifs
    · exact hR a
    · simp
  rw [Finset.prod_congr rfl this, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_lt_eq_Ioi,
    Fin.card_Ioi]

theorem core (hB : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k n) (π : Fin n → (kv v)ˣ) (hπ1 : ∀ a, ‖(π a).val‖ ≤ 1) (N : Fin n → ℝ)
    (R : Fin n → Finset (kv v)) (hR : ∀ a, IsResidueSystem v (π a).val (N a) (R a)) : ∃ U : Finset (GL (Fin n) (kv v) ⧸ KO v n),
    (U.card : ℝ) = ∏ a : Fin n, N a ^ (n - 1 - a.val) ∧ ∀ x : GL (Fin n) (kv v), (x : _ ⧸ KO v n) ∈ U ↔
      Inv x ∧ ∃ y, ∃ κ ∈ KO v n, Uni y ∧ x = y * dg π * κ := by
  have hπ : ∀ a, (π a).val ≠ 0 := fun a => (π a).ne_zero
  set P := Fintype.piFinset fun a : Fin n => Fintype.piFinset fun b : Fin n => if a < b then R a else {0} with hP
  have memP : ∀ f, f ∈ P ↔ ∀ a b, (a < b → f a b ∈ R a) ∧ (¬ a < b → f a b = 0) := by
    intro f
    simp only [hP, Fintype.mem_piFinset]
    refine forall_congr' fun a => forall_congr' fun b => ?_
    by_cases h : a < b <;> simp [h]
  have trP : ∀ f ∈ P, Tr v (fun a => (π a).val) (mt v (fun a => (π a).val) f) := by
    intro f hf
    refine ⟨hermiteMatrix_of_lt_lower v _ f, mt_apply_diagonal v _ f, fun a b => ?_⟩
    rcases lt_trichotomy b a with h | h | h
    · rw [hermiteMatrix_of_lt_lower v _ f a b h]; simp
    · subst h; rw [mt_apply_diagonal]; exact hπ1 b
    · rw [hermiteMatrix_of_lt_upper v _ f a b h]; exact (hR a).int _ (((memP f).1 hf a b).1 h)
  refine ⟨P.image fun f => (X v (fun a => (π a).val) hπ f : _ ⧸ KO v n), ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [Finset.card_image_of_injOn, hP, card_P v N R fun a => (hR a).card]
    intro f hf f' hf' e
    rw [Finset.mem_coe] at hf hf'
    have e1 : (X v (fun a => (π a).val) hπ f)⁻¹ * X v (fun a => (π a).val) hπ f' ∈ KO v n := QuotientGroup.eq.1 e
    have e2 : mt v (fun a => (π a).val) f * ((X v (fun a => (π a).val) hπ f)⁻¹ * X v (fun a => (π a).val) hπ f').val =
        mt v (fun a => (π a).val) f' := by
      rw [← X_val v _ hπ f, ← Units.val_mul, mul_inv_cancel_left, X_val]
    have e3 := uniq v hB hR hπ _ _ _ (trP f hf) (trP f' hf')
      (fun a b h => by rw [hermiteMatrix_of_lt_upper v _ f a b h]; exact ((memP f).1 hf a b).1 h)
      (fun a b h => by rw [hermiteMatrix_of_lt_upper v _ f' a b h]; exact ((memP f').1 hf' a b).1 h)
      (fun a b => ((hC.ko v _).1 e1 a b).1) e2
    funext a b
    by_cases h : a < b
    · rw [← hermiteMatrix_of_lt_upper v _ f a b h, e3, hermiteMatrix_of_lt_upper v _ f' a b h]
    · rw [((memP f).1 hf a b).2 h, ((memP f').1 hf' a b).2 h]
  · intro hx
    obtain ⟨f, hf, e⟩ := Finset.mem_image.1 hx
    have e1 : (X v (fun a => (π a).val) hπ f)⁻¹ * x ∈ KO v n := QuotientGroup.eq.1 e
    have e2 : x = X v (fun a => (π a).val) hπ f * ((X v (fun a => (π a).val) hπ f)⁻¹ * x) := by rw [mul_inv_cancel_left]
    refine ⟨?_, X v (fun a => (π a).val) hπ f * (dg π)⁻¹, _, e1, ?_, by rw [inv_mul_cancel_right, mul_inv_cancel_left]⟩
    · intro a b
      rw [e2, Units.val_mul]
      exact i_prod v hB _ _ (trP f hf).int (fun a b => ((hC.ko v _).1 e1 a b).1) a b
    · intro a b hab
      have e3 : (X v (fun a => (π a).val) hπ f * (dg π)⁻¹).val = mt v (fun a => (π a).val) f * diagonal fun i => ((π i)⁻¹).val := rfl
      rw [e3, Matrix.mul_diagonal]
      rcases hab.lt_or_eq with h | h
      · rw [hermiteMatrix_of_lt_lower v _ f a b h, if_neg h.ne', zero_mul]
      · subst h; rw [mt_apply_diagonal, if_pos rfl, Units.mul_inv]
  · rintro ⟨hx, y, κ, hκ, hy, rfl⟩
    have ev : ∀ a b, (y * dg π).val a b = y.val a b * (π b).val := by
      intro a b
      have e3 : (y * dg π).val = y.val * diagonal fun i => (π i).val := rfl
      rw [e3, Matrix.mul_diagonal]
    have hh : Tr v (fun a => (π a).val) (y * dg π).val := by
      refine ⟨fun a b h => ?_, fun a => ?_, fun a b => ?_⟩
      · rw [ev, hy a b h.le, if_neg h.ne', zero_mul]
      · rw [ev, hy a a le_rfl, if_pos rfl, one_mul]
      · have e4 : (y * dg π).val = (y * dg π * κ).val * (κ⁻¹).val := by rw [← Units.val_mul, mul_inv_cancel_right]
        rw [e4]
        exact i_prod v hB _ _ hx (fun a b => ((hC.ko v _).1 ((KO v n).inv_mem hκ) a b).1) a b
    obtain ⟨κ', hκ', h1, h2⟩ := red v hB hC hR _ hh n
    refine Finset.mem_image.2 ⟨fun a b => if a < b then (y * dg π * κ').val a b else 0, (memP _).2 fun a b => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · rw [if_pos h]; exact h2 a b h (by omega)
    · rw [if_neg h]
    · have e5 : X v (fun a => (π a).val) hπ (fun a b => if a < b then (y * dg π * κ').val a b else 0) = y * dg π * κ' := by
        refine Units.ext (Matrix.ext fun a b => ?_)
        rw [X_val]
        rcases lt_trichotomy b a with h | h | h
        · rw [hermiteMatrix_of_lt_lower v _ _ a b h, h1.low a b h]
        · subst h; rw [mt_apply_diagonal, h1.dia]
        · rw [hermiteMatrix_of_lt_upper v _ _ a b h, if_pos h]
      rw [e5]
      refine QuotientGroup.eq.2 ?_
      have e6 : (y * dg π * κ')⁻¹ * (y * dg π * κ) = κ'⁻¹ * κ := by group
      rw [e6]
      exact (KO v n).mul_mem ((KO v n).inv_mem hκ') hκ

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → LocalSphericalIntegrals.LocalHaarMeasureProperties → St_herm := by
  intro hq hB hC _ _ k _ _ v n ϖ l hϖ
  have hq1 : 1 < q v := by linarith [(hq k).1 v]
  have h := fun a : Fin n => exists_isResidueSystem_uniformizer_pow v (hB k) hq1 ϖ hϖ (l a)
  choose R hR using h
  have hn : ‖ϖ.val‖ ≤ 1 := by
    rw [norm_unif v (hB k) ϖ hϖ]; exact inv_le_one_of_one_le₀ hq1.le
  obtain ⟨U, h1, h2⟩ := core v (hB k) (hC k n) (fun i => ϖ ^ l i)
    (fun a => by rw [Units.val_pow_eq_pow_val, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hn) (fun a => q v ^ l a) R
    (fun a => by rw [Units.val_pow_eq_pow_val]; exact hR a)
  refine ⟨U, ?_, h2⟩
  rw [h1]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← pow_mul, mul_comm]

end GeneralLinearForms.Proofs₂.HermiteNormalFormCosets
