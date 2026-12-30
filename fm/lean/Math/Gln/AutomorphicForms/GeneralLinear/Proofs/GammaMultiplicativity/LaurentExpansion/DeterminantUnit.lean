import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.FiniteBox

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet

namespace GeneralLinearForms.Proofs₂.TorusLaurentExpansion

theorem upper_embedding_diagonal_eq (hm : St_mat) {R : Type} [CommRing R] {m : ℕ} (t : Fin m → Rˣ) :
    up m.le_succ (dg t) = dg (fun j : Fin (m + 1) => if h : j.val < m then t ⟨j, h⟩ else 1) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [((hm R (m + 1)).up m m.le_succ (dg t)).2.2.2.2 i j]
  have h1 : (dg t : GL (Fin m) R).val = diagonal fun i => (t i : R) := rfl
  have h2 : (dg (fun j : Fin (m + 1) => if h : j.val < m then t ⟨j, h⟩ else 1) : GL (Fin (m + 1)) R).val =
    diagonal fun j : Fin (m + 1) => ((if h : j.val < m then t ⟨j, h⟩ else 1 : Rˣ) : R) := rfl
  rw [h1, h2, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val < m
    · simp [hi]
    · simp [hi]
  · rw [if_neg hij]
    split_ifs with e
    · rw [diagonal_apply, if_neg]; intro h; exact hij (Fin.ext (by simpa using congrArg Fin.val h))
    · rfl

theorem upperLeftEmbedding_diagonal_zpow (hm : St_mat) {R : Type} [CommRing R] {m : ℕ} (w : Rˣ) (l : Fin m → ℤ) :
    up m.le_succ (dg fun j => w ^ l j) = dg (fun j : Fin (m + 1) => w ^ ex l j) := by
  rw [upper_embedding_diagonal_eq hm]; congr 1; funext j; unfold ex; split_ifs <;> simp

theorem upperLeftEmbedding_partialScalar (hm : St_mat) {R : Type} [CommRing R] {m i : ℕ} (hi : i ≤ m) (x : Rˣ) :
    up m.le_succ (blockScalarDiagonal i x : GL (Fin m) R) = blockScalarDiagonal i x := by
  rw [(hm R m).dg.2.2.1, (hm R (m + 1)).dg.2.2.1, upper_embedding_diagonal_eq hm]; congr 1; funext j
  split_ifs <;> first | rfl | omega

theorem det_partialScalar₃ (hm : St_mat) {R : Type} [CommRing R] {m i : ℕ} (hi : i ≤ m) (x : Rˣ) :
    GeneralLinearGroup.det (blockScalarDiagonal i x : GL (Fin m) R) = x ^ i := by
  rw [(hm R m).dg.2.2.1, (hm R m).dg.2.1, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Fin.card_filter_val_lt, min_eq_right hi]

theorem partialScalar_mul₅ (hm : St_mat) {R : Type} [CommRing R] {m : ℕ} (i : ℕ) (x y : Rˣ) : (blockScalarDiagonal i (x * y) : GL (Fin m) R) = blockScalarDiagonal i x * blockScalarDiagonal i y := by
  rw [(hm R m).dg.2.2.1, (hm R m).dg.2.2.1, (hm R m).dg.2.2.1, ← (hm R m).dg.1]; congr 1; funext j
  simp only [Pi.mul_apply]; split_ifs <;> simp

theorem diagonal_mul_single_entry_comm (hm : St_mat) {R : Type} [CommRing R] {m : ℕ} (i : ℕ) (x : Rˣ) (t : Fin m → Rˣ) : dg t * blockScalarDiagonal i x = blockScalarDiagonal i x * dg t := by
  rw [(hm R m).dg.2.2.1, diagonal_mul_comm hm]

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem localCharacter_mul₄ (hm : St_mat) (χ : (Ad k)ˣ →* ℂ) (u : Pl k) (x y : (u.adicCompletion k)ˣ) : cu χ u (x * y) = cu χ u x * cu χ u y := by
  unfold cu; rw [partialScalar_mul₅ hm, map_mul, map_mul, map_mul]

theorem localCharacter_pow_mul (hm : St_mat) (χ : (Ad k)ˣ →* ℂ) (u : Pl k) (x y : (u.adicCompletion k)ˣ) (i : ℕ) : cu χ u (x ^ i * y) = cu χ u x ^ i * cu χ u y := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, localCharacter_mul₄ hm, ih, pow_succ']; ring

theorem upperLeftEmbedding_mem_maximalCompact (hc : St_cmp) (hm : St_mat) (u : Pl k) {κ : GL (Fin m) (u.adicCompletion k)} (hκ : κ ∈ KO u m) : up m.le_succ κ ∈ KO u (m + 1) := by
  have h := ((hc k m).ko u κ).1 hκ
  rw [(hc k (m + 1)).ko]
  intro a b
  have e : (up m.le_succ κ).inv = (up m.le_succ κ⁻¹).val := by rw [map_inv]; rfl
  rw [e, ((hm _ (m + 1)).up m m.le_succ κ).2.2.2.2 a b, ((hm _ (m + 1)).up m m.le_succ κ⁻¹).2.2.2.2 a b]
  split_ifs
  · exact ⟨(h _ _).1, (h _ _).2⟩
  · simp
  · simp

theorem norm_det_eq_one_of_mem_maximalCompact₆ (hb : St_bas) (u : Pl k) {κ : GL (Fin m) (u.adicCompletion k)} (hκ : κ ∈ KO u m) : ‖(GeneralLinearGroup.det κ).val‖ = 1 := by
  obtain ⟨κ₀, rfl⟩ := hκ
  rw [GeneralLinearGroup.map_det]
  set w := GeneralLinearGroup.det κ₀
  have h1 : ‖(w.val : u.adicCompletion k)‖ ≤ 1 := (((hb k).nrm u _).1).2 w.val.2
  have h2 : ‖((w⁻¹).val : u.adicCompletion k)‖ ≤ 1 := (((hb k).nrm u _).1).2 (w⁻¹).val.2
  have h3 : ‖(w.val : u.adicCompletion k)‖ * ‖((w⁻¹).val : u.adicCompletion k)‖ = 1 := by
    rw [← norm_mul, ← Subring.coe_mul, Units.mul_inv]; simp
  have : ‖(w.val : u.adicCompletion k)‖ = 1 := by nlinarith [norm_nonneg (w.val : u.adicCompletion k), norm_nonneg ((w⁻¹).val : u.adicCompletion k)]
  exact this

end GeneralLinearForms.Proofs₂.TorusLaurentExpansion
