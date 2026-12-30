import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.IwahoriVectors.Eigenvectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.UnipotentConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedEverywhere_t1u
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.WhittakerUnipotentConjugation
open GeneralLinearForms.Proofs₂.IwahoriTypeExponentProof (norm_sub_le_of_norm_le₂ inv_unipotent_mul_diagonal_quotient)

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem mle {p q : v.adicCompletion k} {r : ℝ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ r) : ‖p * q‖ ≤ r := by
  rw [norm_mul]; exact (mul_le_mul hp hq (norm_nonneg _) zero_le_one).trans (one_mul r).le
theorem one_le (a c : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a c‖ ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
variable (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n)
def RowCongruenceSubgroup₂ (v : Pl k) (t : v.adicCompletion k) : Subgroup (GL (Fin n) (v.adicCompletion k)) where
  carrier := {x | x ∈ KO v n ∧ ∀ a : Fin n, ¬ a.val < 1 → ∀ c, ‖(x.val - 1) a c‖ ≤ ‖t‖}
  one_mem' := ⟨one_mem _, fun a _ c => by simp⟩
  mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, fun a ha c => by
    rw [show (x * y).val - 1 = (x.val - 1) * y.val + (y.val - 1) by rw [Units.val_mul]; noncomm_ring, Matrix.add_apply, Matrix.mul_apply]
    exact norm_add_le_of_le_adicCompletion B _ _ (norm_sum_le_ultrametric B _ _ (norm_nonneg _) fun d _ => by rw [mul_comm]; exact mle ((C.ko v y).1 hy.1 _ _).1 (hx.2 a ha d)) (hy.2 a ha c)⟩
  inv_mem' := fun {x} hx => ⟨inv_mem hx.1, fun a ha c => by
    rw [show (x⁻¹).val - 1 = -((x.val - 1) * (x⁻¹).val) by rw [sub_mul, one_mul, Units.mul_inv, neg_sub], Matrix.neg_apply, norm_neg, Matrix.mul_apply]
    exact norm_sum_le_ultrametric B _ _ (norm_nonneg _) fun d _ => by rw [mul_comm]; exact mle ((C.ko v x).1 hx.1 _ _).2 (hx.2 a ha d)⟩
variable {t : v.adicCompletion k}
theorem blk_le {i : ℕ} {b : Blk n i → v.adicCompletion k} (hb : ∀ p, ‖b p‖ ≤ 1) (a c : Fin n) : ‖blk b a c‖ ≤ 1 := by
  simp only [blk, of_apply]; split_ifs
  · exact hb _
  · simp
theorem uni_mem {b : Blk n 1 → v.adicCompletion k} (hb : ∀ p, ‖b p‖ ≤ 1) : uni b ∈ RowCongruenceSubgroup₂ B C v t := by
  refine ⟨(C.ko v _).2 fun a c => ⟨?_, ?_⟩, fun a ha c => ?_⟩
  · show ‖(1 + blk b) a c‖ ≤ 1
    rw [Matrix.add_apply]; exact norm_add_le_of_le_adicCompletion B _ _ (one_le a c) (blk_le hb a c)
  · show ‖(1 - blk b) a c‖ ≤ 1
    rw [Matrix.sub_apply]; exact norm_sub_le_of_norm_le₂ B (one_le a c) (blk_le hb a c)
  · show ‖(1 + blk b - 1) a c‖ ≤ _
    rw [add_sub_cancel_left, blk, of_apply, dif_neg fun h => ha h.1]; simp
theorem uni_uni {R : Type} [CommRing R] {i : ℕ} (b : Blk n i → R) : Uni (uni b) := fun a c h => by
  show (1 + blk b) a c = _
  have : c.val ≤ a.val := h
  rw [Matrix.add_apply, blk, of_apply, dif_neg (by omega), add_zero, one_apply]
theorem diagonal_mem_congruenceSubgroup {u : (v.adicCompletion k)ˣ} (h : Valued.v u.val = 1) : blockScalarDiagonal 1 u ∈ RowCongruenceSubgroup₂ B C v t := by
  refine ⟨blockScalar_mem_integralGL B C h, fun a ha c => ?_⟩
  show ‖(Matrix.diagonal _ - 1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a c‖ ≤ _
  rw [Matrix.sub_apply, diagonal_apply, one_apply, if_neg ha]; simp
theorem red {z : GL (Fin n) (v.adicCompletion k)} (hz : z ∈ RowCongruenceSubgroup₂ B C v t) {r : ℝ} (hr : ‖t‖ ≤ r) {b : Blk n 1 → v.adicCompletion k} (hb : ∀ p, ‖b p‖ ≤ 1)
    (h : ∀ p : Blk n 1, ‖z.val p.1.1 p.1.2 - b p‖ ≤ r) (a c : Fin n) (ha : a.val < 1) (hc : ¬ c.val < 1) : ‖((uni b)⁻¹ * z).val a c‖ ≤ r := by
  rw [show ((uni b)⁻¹ * z).val = z.val - blk b - blk b * (z.val - 1) by
    show (1 - blk b) * z.val = _
    noncomm_ring, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
  refine norm_sub_le_of_norm_le₂ B ?_ (norm_sum_le_ultrametric B _ _ ((norm_nonneg _).trans hr) fun d _ => ?_)
  · rw [blk, of_apply, dif_pos ⟨ha, not_lt.1 hc⟩]; exact h ⟨(a, c), ha, not_lt.1 hc⟩
  · by_cases hd : d.val < 1
    · rw [blk, of_apply, dif_neg fun h => absurd hd (not_lt.2 h.2)]; simpa using (norm_nonneg _).trans hr
    · exact mle (blk_le hb _ _) ((hz.2 d hd c).trans hr)
theorem cj {ϖ : (v.adicCompletion k)ˣ} (h1 : ‖ϖ.val‖ ≤ 1) (ht : ‖t‖ ≤ ‖ϖ.val‖) {y : GL (Fin n) (v.adicCompletion k)} (hy : y ∈ RowCongruenceSubgroup₂ B C v t)
    (h : ∀ a c : Fin n, a.val < 1 → ¬ c.val < 1 → ‖y.val a c‖ ≤ ‖ϖ.val‖) : (blockScalarDiagonal 1 ϖ)⁻¹ * y * blockScalarDiagonal 1 ϖ ∈ RowCongruenceSubgroup₂ B C v t := by
  have ne : ∀ {a c : Fin n}, a.val < 1 → ¬ c.val < 1 → a ≠ c := fun ha hc e => hc (e ▸ ha)
  have A2 : ∀ y ∈ RowCongruenceSubgroup₂ B C v t, ∀ a : Fin n, ¬ a.val < 1 → ∀ c, ‖(((blockScalarDiagonal 1 ϖ)⁻¹ * y * blockScalarDiagonal 1 ϖ).val - 1) a c‖ ≤ ‖t‖ := fun y hy a ha c => by
    rw [blockScalar_conj_sub_one, conj_dia_one_entry, if_neg ha, one_mul, mul_comm]
    exact mle (by split_ifs <;> simp [h1]) (hy.2 a ha c)
  have A : ∀ y ∈ RowCongruenceSubgroup₂ B C v t, (∀ a c : Fin n, a.val < 1 → ¬ c.val < 1 → ‖(y.val - 1) a c‖ ≤ ‖ϖ.val‖) → ∀ a c, ‖(((blockScalarDiagonal 1 ϖ)⁻¹ * y * blockScalarDiagonal 1 ϖ).val - 1) a c‖ ≤ 1 := fun y hy h a c => by
    by_cases ha : a.val < 1
    swap; · exact (A2 y hy a ha c).trans (ht.trans h1)
    rw [blockScalar_conj_sub_one, conj_dia_one_entry, if_pos ha]
    split_ifs with hc
    · rw [mul_right_comm, Units.inv_mul, one_mul, Matrix.sub_apply]; exact norm_sub_le_of_norm_le₂ B ((C.ko v y).1 hy.1 _ _).1 (one_le a c)
    · rw [mul_one, norm_mul, Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 ϖ.ne_zero), mul_one]; exact h a c ha hc
  have h' : ∀ a c : Fin n, a.val < 1 → ¬ c.val < 1 → ‖(y.val - 1) a c‖ ≤ ‖ϖ.val‖ := fun a c ha hc => by
    rw [Matrix.sub_apply, one_apply_ne (ne ha hc), sub_zero]; exact h a c ha hc
  refine ⟨mem_integralGL_of_norm_sub_one_le B C (A y hy h') fun a c => ?_, A2 y hy⟩
  rw [show ((blockScalarDiagonal 1 ϖ)⁻¹ * y * blockScalarDiagonal 1 ϖ)⁻¹ = (blockScalarDiagonal 1 ϖ)⁻¹ * y⁻¹ * blockScalarDiagonal 1 ϖ by group]
  refine A _ (inv_mem hy) (fun a c ha hc => ?_) a c
  rw [show (y⁻¹).val - 1 = -((y⁻¹).val * (y.val - 1)) by rw [mul_sub, mul_one, Units.inv_mul, neg_sub], Matrix.neg_apply, norm_neg, Matrix.mul_apply]
  refine norm_sum_le_ultrametric B _ _ (norm_nonneg _) fun d _ => mle ((C.ko v y).1 hy.1 _ _).2 ?_
  by_cases hd : d.val < 1
  · exact h' d c hd hc
  · exact (hy.2 d hd c).trans ht
theorem unit (ht : ‖t‖ < 1) {y : GL (Fin n) (v.adicCompletion k)} (hy : y ∈ RowCongruenceSubgroup₂ B C v t) (a : Fin n) (ha : a.val < 1) : ‖y.val a a‖ = 1 := by
  refine le_antisymm ((C.ko v y).1 hy.1 _ _).1 (not_lt.1 fun h => ?_)
  have : ‖((y⁻¹).val * y.val) a a‖ ≤ max ‖y.val a a‖ ‖t‖ := by
    rw [Matrix.mul_apply]
    refine norm_sum_le_ultrametric B _ _ (le_max_of_le_left (norm_nonneg _)) fun d _ => mle ((C.ko v y).1 hy.1 _ _).2 ?_
    by_cases e : d = a
    · rw [e]; exact le_max_left _ _
    · have := hy.2 d (fun hd => e (Fin.ext (by omega))) a
      rw [Matrix.sub_apply, one_apply_ne e, sub_zero] at this
      exact le_max_of_le_right this
  rw [Units.inv_mul, one_apply_eq, norm_one] at this
  exact absurd this (not_le.2 (max_lt h ht))
theorem dec (hn : 0 < n) (ht : ‖t‖ < 1) {x : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ RowCongruenceSubgroup₂ B C v t) :
    ∃ (b : Blk n 1 → v.adicCompletion k) (u : (v.adicCompletion k)ˣ), ∃ κ ∈ PrincipalCongruenceSubgroup₉ v n t, (∀ p, ‖b p‖ ≤ 1) ∧ Valued.v u.val = 1 ∧ x = uni b * (blockScalarDiagonal 1 u * κ) := by
  have hb : ∀ p : Blk n 1, ‖x.val p.1.1 p.1.2‖ ≤ 1 := fun p => ((C.ko v x).1 hx.1 _ _).1
  have hy := mul_mem (inv_mem (uni_mem B C (t := t) hb)) hx
  have h := red B C hx le_rfl hb fun p => by simp
  set y := (uni fun p : Blk n 1 => x.val p.1.1 p.1.2)⁻¹ * x with e
  have h1 := unit B C ht hy ⟨0, hn⟩ one_pos
  let u := Units.mk0 _ (norm_ne_zero_iff.1 (h1.trans_ne one_ne_zero))
  have hu : Valued.v u.val = 1 := by simpa using ((B.nrm v u.val).2.1 0).2 (by rw [neg_zero, zpow_zero]; exact h1)
  have hκ := mul_mem (inv_mem (diagonal_mem_congruenceSubgroup B C (t := t) hu)) hy
  refine ⟨_, u, (blockScalarDiagonal 1 u)⁻¹ * y, ⟨hκ.1, fun a c => ?_⟩, hb, hu, by rw [e]; group⟩
  by_cases ha : a.val < 1
  swap; · exact hκ.2 a ha c
  obtain rfl : a = ⟨0, hn⟩ := Fin.ext (by simpa using ha)
  show ‖(Matrix.diagonal _ * y.val - 1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) _ c‖ ≤ _
  rw [Matrix.sub_apply, diagonal_mul, if_pos ha]
  by_cases hc : c.val < 1
  · obtain rfl : c = ⟨0, hn⟩ := Fin.ext (by simpa using hc)
    rw [one_apply_eq, show (u⁻¹).val * y.val _ _ = 1 from u.inv_mul]; simp
  · rw [one_apply_ne (fun e => hc (by rw [← e]; exact ha)), sub_zero]
    exact mle (by rw [Units.val_inv_eq_inv_val, norm_inv, show ‖u.val‖ = 1 from h1, inv_one]) (h _ c ha hc)
theorem perm (hr : St_res) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (ht : ‖t‖ ≤ ‖ϖ.val‖) {x : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ RowCongruenceSubgroup₂ B C v t) :
    ∃ σ : (Blk n 1 → 𝓞 k ⧸ v.asIdeal) → (Blk n 1 → 𝓞 k ⧸ v.asIdeal), Function.Injective σ ∧ ∀ β, (uni (IwahoriForms.lf v (σ β)) * blockScalarDiagonal 1 ϖ)⁻¹ * x * (uni (IwahoriForms.lf v β) * blockScalarDiagonal 1 ϖ) ∈ RowCongruenceSubgroup₂ B C v t := by
  obtain ⟨-, r1, r2, r3, r4⟩ := hr k v
  have l1 := (GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance.norm_unif B hϖ).1
  have hz : ∀ β : Blk n 1 → 𝓞 k ⧸ v.asIdeal, x * uni (IwahoriForms.lf v β) ∈ RowCongruenceSubgroup₂ B C v t := fun β => mul_mem hx (uni_mem B C fun p => r1 _)
  choose σ hσ using fun (β : Blk n 1 → 𝓞 k ⧸ v.asIdeal) (p : Blk n 1) => r2 _ ((C.ko v _).1 (hz β).1 p.1.1 p.1.2).1
  have key : ∀ β, (uni (IwahoriForms.lf v (σ β)) * blockScalarDiagonal 1 ϖ)⁻¹ * x * (uni (IwahoriForms.lf v β) * blockScalarDiagonal 1 ϖ) ∈ RowCongruenceSubgroup₂ B C v t := fun β => by
    have := cj B C l1.le ht (mul_mem (inv_mem (uni_mem B C (b := IwahoriForms.lf v (σ β)) fun p => r1 _)) (hz β)) (red B C (hz β) ht (fun p => r1 _) fun p => r4 ϖ _ hϖ (hσ β p))
    convert this using 1; group
  refine ⟨σ, fun β β' e => funext fun p => r3 _ _ ?_, key⟩
  have h1 := mul_mem (inv_mem (key β')) (key β)
  rw [e, show ∀ a b c : GL (Fin n) (v.adicCompletion k), (a⁻¹ * x * b)⁻¹ * (a⁻¹ * x * c) = b⁻¹ * c by intros; group] at h1
  have h2 := ((C.ko v _).1 h1.1 p.1.1 p.1.2).2
  rw [inv_unipotent_mul_diagonal_quotient, Matrix.sub_apply, one_apply_ne (fun e => by have := p.2; rw [e] at this; omega), zero_sub, norm_neg, Matrix.smul_apply, smul_eq_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.2 ϖ.ne_zero), mul_one, blk, of_apply, dif_pos p.2] at h2
  exact h2.trans_lt l1

end GeneralLinearForms.Proofs₂.TemperedEverywhere_t1u
