import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.CosetRepresentativesKey

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.IwahoriForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.LocalUltrametricBounds (add_lt norm_sum_lt_one_adicCompletion mul_lt)
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (vlt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def IsIntegralUpperTriangular (M : GL (Fin n) (v.adicCompletion k)) : Prop := ∀ a b : Fin n, (b < a → M.val a b = 0) ∧ ‖M.val a b‖ ≤ 1

theorem partialDiagonal_mul_mul_inv_apply (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (M : GL (Fin n) (v.adicCompletion k)) (a b : Fin n) :
    (blockScalarDiagonal i ϖ * M * (blockScalarDiagonal i ϖ)⁻¹).val a b = (if a.val < i then ϖ.val else 1) * M.val a b * (if b.val < i then (ϖ⁻¹ : (v.adicCompletion k)ˣ).val else 1) := by
  rw [Units.val_mul, Units.val_mul]
  show (Matrix.diagonal (fun a : Fin n => if a.val < i then ϖ.val else 1) * M.val *
    Matrix.diagonal (fun a : Fin n => if a.val < i then (ϖ⁻¹ : (v.adicCompletion k)ˣ).val else 1)) a b = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem partialDiagonal_conj_integralUpperTriangular {ϖ : (v.adicCompletion k)ˣ} (h1 : ‖ϖ.val‖ ≤ 1) (i : ℕ) {M : GL (Fin n) (v.adicCompletion k)} (hM : IsIntegralUpperTriangular M) (a b : Fin n) :
    (b < a → (blockScalarDiagonal i ϖ * M * (blockScalarDiagonal i ϖ)⁻¹).val a b = 0) ∧ ‖(blockScalarDiagonal i ϖ * M * (blockScalarDiagonal i ϖ)⁻¹).val a b‖ ≤ 1 := by
  rw [partialDiagonal_mul_mul_inv_apply]
  have h0 : ‖ϖ.val‖ ≠ 0 := norm_ne_zero_iff.2 ϖ.ne_zero
  refine ⟨fun hab => by rw [(hM a b).1 hab]; simp, ?_⟩
  by_cases hab : b < a
  · rw [(hM a b).1 hab]; simp
  · have hle : a.val ≤ b.val := not_lt.1 hab
    have hm := (hM a b).2
    by_cases ha : a.val < i <;> by_cases hb : b.val < i
    · simp only [ha, hb, if_true, norm_mul, Units.val_inv_eq_inv_val, norm_inv]
      rw [mul_right_comm, mul_inv_cancel₀ h0, one_mul]; exact hm
    · simp only [ha, hb, if_true, if_false, norm_mul, mul_one]
      exact mul_le_one₀ h1 (norm_nonneg _) hm
    · omega
    · simp only [ha, hb, if_false, one_mul, mul_one]; exact hm

theorem dia_conj_mem_IwS (C : AdelicGLComponentProperties k n) {ϖ : (v.adicCompletion k)ˣ} (h1 : ‖ϖ.val‖ ≤ 1) (i : ℕ) {M : GL (Fin n) (v.adicCompletion k)} (hM : IsIntegralUpperTriangular M) (hM' : IsIntegralUpperTriangular M⁻¹) :
    blockScalarDiagonal i ϖ * M * (blockScalarDiagonal i ϖ)⁻¹ ∈ IwahoriCarrier v n := by
  refine ⟨(C.ko v _).2 fun a b => ⟨(partialDiagonal_conj_integralUpperTriangular h1 i hM a b).2, ?_⟩, fun a b hab => by rw [(partialDiagonal_conj_integralUpperTriangular h1 i hM a b).1 hab]; simp⟩
  show ‖((blockScalarDiagonal i ϖ * M * (blockScalarDiagonal i ϖ)⁻¹)⁻¹).val a b‖ ≤ 1
  have e : (blockScalarDiagonal i ϖ * M * (blockScalarDiagonal i ϖ)⁻¹)⁻¹ = blockScalarDiagonal i ϖ * M⁻¹ * (blockScalarDiagonal i ϖ)⁻¹ := by group
  rw [e]; exact (partialDiagonal_conj_integralUpperTriangular h1 i hM' a b).2

theorem UT_mul_dg_and_inv (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) {y : GL (Fin n) (v.adicCompletion k)} (hy : y ∈ KO v n) (hU : Uni y)
    (D : Fin n → (v.adicCompletion k)ˣ) (hD : ∀ i, ‖(D i).val‖ = 1) : IsIntegralUpperTriangular (y * dg D) ∧ IsIntegralUpperTriangular (y * dg D)⁻¹ := by
  have hU' : Uni y⁻¹ := (hm.z0 _).1.2 ((hm.qs 0).2.2 y ((hm.z0 y).1.1 hU))
  have yb := (C.ko v y).1 hy
  constructor
  · intro a b
    have e : (y * dg D).val a b = y.val a b * (D b).val := by
      rw [Units.val_mul]
      show (y.val * Matrix.diagonal fun i => (D i).val) a b = _
      rw [Matrix.mul_diagonal]
    rw [e]
    refine ⟨fun hab => by rw [hU a b hab.le, if_neg hab.ne']; simp, ?_⟩
    rw [norm_mul, hD, mul_one]; exact (yb a b).1
  · intro a b
    have e : ((y * dg D)⁻¹).val a b = ((D a)⁻¹ : (v.adicCompletion k)ˣ).val * (y⁻¹).val a b := by
      rw [_root_.mul_inv_rev, Units.val_mul]
      show (Matrix.diagonal (fun i => ((D i)⁻¹ : (v.adicCompletion k)ˣ).val) * (y⁻¹).val) a b = _
      rw [Matrix.diagonal_mul]
    rw [e]
    refine ⟨fun hab => by rw [hU' a b hab.le, if_neg hab.ne']; simp, ?_⟩
    rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, hD, inv_one, one_mul]; exact (yb a b).2

theorem claimB [TrivialFieldCondition k] [AdeleTopologyProperties k] (hg1 : St_g1) (hclX : ClassRightTranslate) (hipT : ClassInnerProductProperties) (Bs : AdeleComponentProperties k) (f : Form k) (C : AdelicGLComponentProperties k f.n)
    (hm : MatApi (v.adicCompletion k) f.n) {ϖ : (v.adicCompletion k)ˣ} (h1 : ‖ϖ.val‖ < 1) (hd : ∀ s : v.adicCompletion k, ‖s‖ < 1 → ‖s‖ ≤ ‖ϖ.val‖)
    (i : ℕ) {x ξ : G k f.n → ℂ} (hx : GeneralLinearForms.WhittakerRays.InCuspidalClass f x) (hξ : GeneralLinearForms.WhittakerRays.InCuspidalClass f ξ) (hI : ∀ κ ∈ IwahoriCarrier v f.n, ∀ g, ξ (g * finitePlaceEmbedding v κ) = ξ g)
    (hl : ∀ l ∈ KO v f.n, Uni (transposeInverse₃ l) → (∀ a b : Fin f.n, b < a → ‖l.val a b‖ < 1) → ∀ g, x (g * finitePlaceEmbedding v l) = x g)
    {u κ : GL (Fin f.n) (v.adicCompletion k)} (hu : u ∈ IwahoriCarrier v f.n) (hκ : κ ∈ IwahoriCarrier v f.n) :
    ip (fun g => x (g * finitePlaceEmbedding v (u * blockScalarDiagonal i ϖ) * finitePlaceEmbedding v κ)) ξ = ip (RightTranslationAt v (blockScalarDiagonal i ϖ) x) ξ := by
  obtain ⟨y, D, l, hy, hU, hD, hlK, hlU, hls, rfl⟩ := hg1 k v f.n ϖ.val κ h1 hκ.1 (fun a b hab => hd _ (hκ.2 a b hab))
  obtain ⟨m1, m2⟩ := UT_mul_dg_and_inv C hm hy hU D hD
  have hκ' := mul_mem_iwahoriCarrier Bs C hu (dia_conj_mem_IwS C h1.le i m1 m2)
  have e : (fun g => x (g * finitePlaceEmbedding v (u * blockScalarDiagonal i ϖ) * finitePlaceEmbedding v (y * dg D * l))) =
      fun g => RightTranslationAt v (blockScalarDiagonal i ϖ) x (g * finitePlaceEmbedding v (u * (blockScalarDiagonal i ϖ * (y * dg D) * (blockScalarDiagonal i ϖ)⁻¹))) := by
    funext g
    show _ = x (g * finitePlaceEmbedding v (u * (blockScalarDiagonal i ϖ * (y * dg D) * (blockScalarDiagonal i ϖ)⁻¹)) * finitePlaceEmbedding v (blockScalarDiagonal i ϖ))
    rw [map_mul (finitePlaceEmbedding v) (y * dg D) l, ← mul_assoc, hl l hlK hlU (fun a b hab => lt_of_le_of_lt (hls a b hab) h1)]
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul]
    congr 3
    group
  rw [e, ((hipT k f (RightTranslationAt v (blockScalarDiagonal i ϖ) x) ξ (hclX k f x (finitePlaceEmbedding v (blockScalarDiagonal i ϖ)) hx) hξ).2.1 _)]
  congr 1
  funext g
  have := hI _ hκ' (g * (finitePlaceEmbedding v (u * (blockScalarDiagonal i ϖ * (y * dg D) * (blockScalarDiagonal i ϖ)⁻¹)))⁻¹)
  rw [inv_mul_cancel_right] at this
  exact this.symm

end GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey
