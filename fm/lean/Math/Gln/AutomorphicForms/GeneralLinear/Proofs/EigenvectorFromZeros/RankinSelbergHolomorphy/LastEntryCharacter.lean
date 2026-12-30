import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.TorusTerm
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.CosetPermutation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.LocalLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.LocalWhittakerFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTranslateBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

theorem bd3 (hb : St_bas) {n : ℕ} {C : ℝ} (hC : 0 ≤ C) {X E Y : Matrix (Fin n) (Fin n) (u.adicCompletion k)}
    (hX : In X) (hE : ∀ a b, ‖E a b‖ ≤ C) (hY : In Y) : ∀ a b, ‖(X * E * Y) a b‖ ≤ C := by
  have h1 : ∀ a b, ‖(X * E) a b‖ ≤ C := fun a b => by
    rw [Matrix.mul_apply]
    exact norm_sum_le' hb _ _ hC fun c _ => by
      rw [norm_mul]; exact (mul_le_mul (hX a c) (hE c b) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  intro a b
  rw [Matrix.mul_apply]
  exact norm_sum_le' hb _ _ hC fun c _ => by
    rw [norm_mul]; exact (mul_le_mul (h1 a c) (hY c b) (norm_nonneg _) hC).trans (by rw [mul_one])

theorem bd_vec (hb : St_bas) {n : ℕ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) {X : Matrix (Fin n) (Fin n) (u.adicCompletion k)} {x : Fin n → u.adicCompletion k}
    (a : Fin n) (hX : ∀ b, ‖X a b‖ ≤ C) (hx : ∀ a, ‖x a‖ ≤ D) : ‖(X *ᵥ x) a‖ ≤ C * D := by
  show ‖∑ b, X a b * x b‖ ≤ _
  exact norm_sum_le' hb _ _ (mul_nonneg hC hD) fun c _ => by
    rw [norm_mul]; exact mul_le_mul (hX c) (hx c) (norm_nonneg _) hC

theorem integral_and_inv_integral_of_mem_maximalCompact (hc : St_cmp) {n : ℕ} {y : GL (Fin n) (u.adicCompletion k)} (hy : y ∈ KO u n) : In y.val ∧ In (y⁻¹).val :=
  ⟨fun a b => (((hc k n).ko u y).1 hy a b).1, fun a b => (((hc k n).ko u y).1 hy a b).2⟩

theorem norm_conj_inv_sub_one_le (hb : St_bas) (hc : St_cmp) {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {κ y : GL (Fin n) (u.adicCompletion k)}
    (hκ : κ ∈ KO u n) (hy : y ∈ KO u n) (h : ∀ a b, ‖(y.val - 1) a b‖ ≤ δ) :
    ∀ a b, ‖((κ * y⁻¹ * κ⁻¹).val - 1) a b‖ ≤ δ := by
  have h1 : (y⁻¹).val * y.val = 1 := y.inv_mul
  have h2 : κ.val * (κ⁻¹).val = 1 := κ.mul_inv
  have e : (κ * y⁻¹ * κ⁻¹).val - 1 = -((κ.val * (y⁻¹).val) * (y.val - 1) * (κ⁻¹).val) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc κ.val, h1, Matrix.mul_one, h2, neg_sub]
    rfl
  intro a b
  rw [e, Matrix.neg_apply, norm_neg]
  exact bd3 hb hδ (in_mul hb (integral_and_inv_integral_of_mem_maximalCompact hc hκ).1 (integral_and_inv_integral_of_mem_maximalCompact hc hy).2) h (integral_and_inv_integral_of_mem_maximalCompact hc hκ).2 a b

theorem psi_one (K : AdelicBasicFacts) {c : k} (hU : IsUnramifiedCharacterOff c {u}ᶜ) {t : u.adicCompletion k} (ht : ‖t‖ ≤ 1) :
    psi (algebraMap k (Ad k) c * ev u t) = 1 := by
  have := (dif_iff K.bas K.dif hU 1).2 (by simp) t ht
  simpa using this

theorem psi_eq (K : AdelicBasicFacts) {c : k} (hU : IsUnramifiedCharacterOff c {u}ᶜ) {t t' : u.adicCompletion k} (ht : ‖t - t'‖ ≤ 1) :
    psi (algebraMap k (Ad k) c * ev u t) = psi (algebraMap k (Ad k) c * ev u t') := by
  have e : t = t' + (t - t') := by ring
  rw [e, GeneralLinearForms.Proofs₂.LocalWhittakerTest.ev_add, mul_add, (K.psi k).1, psi_one K hU ht, mul_one]

def chi (c : k) (ϖ : (u.adicCompletion k)ˣ) (x : Fin (J + 1) → u.adicCompletion k) (j : ℤ)
    (κ : GL (Fin (J + 1)) (u.adicCompletion k)) : ℂ :=
  psi (algebraMap k (Ad k) c * ev u ((ϖ ^ j : (u.adicCompletion k)ˣ).val * (κ.val *ᵥ x) (Fin.last J)))

theorem chi_left (K : AdelicBasicFacts) {c : k} (hU : IsUnramifiedCharacterOff c {u}ᶜ) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {x : Fin (J + 1) → u.adicCompletion k}
    {X : ℝ} (hX : 0 ≤ X) (hx : ∀ a, ‖x a‖ ≤ X) {M' : (Ad k)ˣ} (hM : ‖pv u M'.val‖ * X ≤ 1) {j : ℤ} (hj : 0 ≤ j)
    {p κ : GL (Fin (J + 1)) (u.adicCompletion k)} (hp : K1 u M' p) (hκ : κ ∈ KO u (J + 1)) :
    chi c ϖ x j (p * κ) = chi c ϖ x j κ := by
  refine psi_eq K hU ?_
  have e : ((p * κ).val *ᵥ x) (Fin.last J) - (κ.val *ᵥ x) (Fin.last J) = ((p.val - 1) *ᵥ (κ.val *ᵥ x)) (Fin.last J) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Units.val_mul, Matrix.mulVec_mulVec]; rfl
  rw [← mul_sub, e, norm_mul]
  have h1 : ∀ a, ‖(κ.val *ᵥ x) a‖ ≤ X := fun a => by
    simpa using bd_vec K.bas zero_le_one hX a (fun b => (integral_and_inv_integral_of_mem_maximalCompact K.cmp hκ).1 a b) hx
  have h2 := bd_vec K.bas (norm_nonneg _) hX (Fin.last J) hp.2 h1
  calc _ ≤ 1 * (‖pv u M'.val‖ * X) := mul_le_mul (norm_pi_le K.bas K.q1 hϖ hj) h2 (norm_nonneg _) zero_le_one
    _ ≤ 1 := by rw [one_mul]; exact hM

theorem chi_right (K : AdelicBasicFacts) {c : k} (hU : IsUnramifiedCharacterOff c {u}ᶜ) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {x : Fin (J + 1) → u.adicCompletion k}
    {X : ℝ} (hX : 0 ≤ X) (hx : ∀ a, ‖x a‖ ≤ X) {δ : ℝ} (hδ : 0 ≤ δ) (hM : δ * X ≤ 1) {j : ℤ} (hj : 0 ≤ j)
    {κ y : GL (Fin (J + 1)) (u.adicCompletion k)} (hκ : κ ∈ KO u (J + 1)) (hy : ∀ a b, ‖(y.val - 1) a b‖ ≤ δ) :
    chi c ϖ x j (κ * y) = chi c ϖ x j κ := by
  refine psi_eq K hU ?_
  have e : ((κ * y).val *ᵥ x) (Fin.last J) - (κ.val *ᵥ x) (Fin.last J) = (κ.val *ᵥ ((y.val - 1) *ᵥ x)) (Fin.last J) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Units.val_mul, Matrix.mulVec_mulVec]; rfl
  rw [← mul_sub, e, norm_mul]
  have h1 : ∀ a, ‖((y.val - 1) *ᵥ x) a‖ ≤ δ * X := fun a => bd_vec K.bas hδ hX a (hy a) hx
  have h2 := bd_vec K.bas zero_le_one (mul_nonneg hδ hX) (Fin.last J) (fun b => (integral_and_inv_integral_of_mem_maximalCompact K.cmp hκ).1 _ b) h1
  calc _ ≤ 1 * (1 * (δ * X)) := mul_le_mul (norm_pi_le K.bas K.q1 hϖ hj) h2 (norm_nonneg _) zero_le_one
    _ ≤ 1 := by rw [one_mul, one_mul]; exact hM

theorem chi_big (K : AdelicBasicFacts) {c : k} (hU : IsUnramifiedCharacterOff c {u}ᶜ) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {x : Fin (J + 1) → u.adicCompletion k}
    {X : ℝ} (hX : 0 ≤ X) (hx : ∀ a, ‖x a‖ ≤ X) {j : ℤ} (hj : q u ^ (-j) * X ≤ 1)
    {κ : GL (Fin (J + 1)) (u.adicCompletion k)} (hκ : κ ∈ KO u (J + 1)) : chi c ϖ x j κ = 1 := by
  refine psi_one K hU ?_
  rw [norm_mul, norm_pi K.bas K.q1 hϖ]
  have h1 : ‖(κ.val *ᵥ x) (Fin.last J)‖ ≤ X := by
    simpa using bd_vec K.bas zero_le_one hX (Fin.last J) (fun b => (integral_and_inv_integral_of_mem_maximalCompact K.cmp hκ).1 _ b) hx
  exact (mul_le_mul_of_nonneg_left h1 (by rw [← norm_pi K.bas K.q1 hϖ]; exact norm_nonneg _)).trans hj

end GeneralLinearForms.Proofs₂.WhittakerTranslateBound
