import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.HeckeRelation.TwoVariableOperators

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CentralPolynomialRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

def cA (s : ℂ) (i l p : ℕ) : ℂ := s ^ (p * l) / s ^ (p * (i - p))
def cB (s : ℂ) (i l r : ℕ) : ℂ := 1 / (s ^ (r * (l - r)) * s ^ (r * i))

theorem sc (s : ℂ) (hs : s ≠ 0) {p r i l : ℕ} (hp : p ≤ i) (hr : r ≤ l) :
    s ^ ((p + r) * (i + l - (p + r))) * (cA s i l p * cB s i l r) = (s ^ 2) ^ (p * (l - r)) := by
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hr
  have e : p + i' + (r + l') - (p + r) = i' + l' := by omega
  rw [e, cA, cB, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  field_simp
  ring

variable {k : Type} [Field k] [NumberField k] (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (i l : ℕ)

def IsScaledHeckeOperator (T : Module.End ℂ (G k i × G k l → ℂ)) : Prop :=
  (∃ (c : ℂ) (p : ℕ), p ≤ i ∧ T = c • TA u ϖ i l p) ∨ ∃ (c : ℂ) (p : ℕ), p ≤ l ∧ T = c • RightHeckeOperator u ϖ i l p

variable {u ϖ i l}
theorem op_inv (hcos : St_cos) (hcm : SphericalHeckeGeneratorsCommute) (hϖ : Unif u ϖ) {T} (hT : IsScaledHeckeOperator u ϖ i l T) {F} (h : F ∈ Inv u i l) :
    T F ∈ Inv u i l := by
  rcases hT with ⟨c, p, hp, rfl⟩ | ⟨c, p, hp, rfl⟩
  · exact (Inv u i l).smul_mem c (TA_mem_Inv hcos hcm hϖ hp h)
  · exact (Inv u i l).smul_mem c (TB_mem_Inv hcos hcm hϖ hp h)

theorem op_comm (hcos : St_cos) (hcm : SphericalHeckeGeneratorsCommute) (hϖ : Unif u ϖ) {S T} (hS : IsScaledHeckeOperator u ϖ i l S) (hT : IsScaledHeckeOperator u ϖ i l T) {F}
    (h : F ∈ Inv u i l) : S (T F) = T (S F) := by
  rcases hS with ⟨c, p, hp, rfl⟩ | ⟨c, p, hp, rfl⟩ <;> rcases hT with ⟨c', r, hr, rfl⟩ | ⟨c', r, hr, rfl⟩ <;>
    simp only [LinearMap.smul_apply, map_smul]
  · rw [cAA hcos hcm hϖ hp hr h, smul_comm]
  · rw [cAB, smul_comm]
  · rw [cAB, smul_comm]
  · rw [cBB hcos hcm hϖ hp hr h, smul_comm]

theorem sh_inv (x : GL (Fin i) (u.adicCompletion k)) (hx : ∀ y, x * y = y * x) {F} (h : F ∈ Inv u i l) :
    sh (finitePlaceEmbedding u x) 1 F ∈ Inv u i l := fun κ hκ κ' hκ' a d => by
  rw [sh_apply, sh_apply]
  show F (a * finitePlaceEmbedding u κ * finitePlaceEmbedding u x, d * finitePlaceEmbedding u κ' * 1) = F (a * finitePlaceEmbedding u x, d * 1)
  rw [mul_assoc a, ← map_mul, ← hx, map_mul, ← mul_assoc, mul_one, mul_one, h κ hκ κ' hκ']

theorem core (hnil : St_nil) (hcos : St_cos) (hcm : SphericalHeckeGeneratorsCommute) (hϖ : Unif u ϖ) (a : Multiset ℂ) (ha : a.card = i + l)
    (s : ℂ) (hs : s ≠ 0) : ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∀ F ∈ Inv u i l,
      (∀ j ≤ i + l, ∀ z, ∑ p ∈ ad i l j, (s ^ 2) ^ (p.1 * (l - p.2)) * TA u ϖ i l p.1 (RightHeckeOperator u ϖ i l p.2 F) z =
        s ^ (j * (i + l - j)) * a.esymm j * F z) →
      ∀ z : G k i × G k l, P.sum (fun n b => b * F (z.1 * finitePlaceEmbedding u (blockScalarDiagonal i ϖ) ^ n, z.2)) = 0 := by
  let A : ℕ → Module.End ℂ (G k i × G k l → ℂ) := fun p => cA s i l (min p i) • TA u ϖ i l (min p i)
  let B : ℕ → Module.End ℂ (G k i × G k l → ℂ) := fun p => cB s i l (min p l) • RightHeckeOperator u ϖ i l (min p l)
  have hop : ∀ T ∈ Set.range A ∪ Set.range B, IsScaledHeckeOperator u ϖ i l T := by
    rintro T (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact Or.inl ⟨_, _, min_le_right _ _, rfl⟩
    · exact Or.inr ⟨_, _, min_le_right _ _, rfl⟩
  obtain ⟨P, hP, h⟩ := p2 hnil _ (Inv u i l) i l a A B (fun T hT F hF => op_inv hcos hcm hϖ (hop T hT) hF)
    (fun S hS T hT F hF => op_comm hcos hcm hϖ (hop S hS) (hop T hT) hF) ha
    (fun F hF => by simp [A, cA, TA_zero_eq_self hcos hϖ hF]) (fun F hF => by simp [B, cB, TB_zero_eq_self hcos hϖ hF])
  have hc : cA s i l i ≠ 0 := by simp [cA, hs]
  have hco : ∀ n, (P.comp (Polynomial.C (cA s i l i) * Polynomial.X)).coeff n = P.coeff n * cA s i l i ^ n :=
    fun n => Polynomial.comp_C_mul_X_coeff
  refine ⟨P.comp (Polynomial.C (cA s i l i) * Polynomial.X), fun h0 => hP ?_, fun F hF hrel z => ?_⟩
  · ext n
    have := hco n
    rw [h0] at this
    simpa [hc] using this.symm
  have hpow : ∀ n : ℕ, ∀ F ∈ Inv u i l, (A i ^ n) F = cA s i l i ^ n • sh (finitePlaceEmbedding u (blockScalarDiagonal i ϖ) ^ n) 1 F := by
    intro n
    induction n with
    | zero => intro F _; funext z; simp [sh_apply]
    | succ n ih =>
      intro F hF
      have h1 : A i F = cA s i l i • sh (finitePlaceEmbedding u (blockScalarDiagonal i ϖ)) 1 F := by
        simp only [A, min_self, LinearMap.smul_apply, TA_top_eq_sh hcos hϖ hF]
      rw [pow_succ, Module.End.mul_apply, h1, map_smul,
        ih _ (sh_inv _ (GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃ ϖ) hF), smul_smul, ← pow_succ']
      congr 1
      funext z
      simp only [sh_apply, mul_one, pow_succ, mul_assoc]
  have h1 := congrFun (h F hF fun j hj => by
    funext z
    rw [Finset.sum_apply]
    apply mul_left_cancel₀ (pow_ne_zero (j * (i + l - j)) hs)
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← hrel j hj z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [ad, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
    obtain ⟨⟨hp1, hp2⟩, rfl⟩ := hp
    rw [← sc s hs hp1 hp2]
    simp only [A, B, min_eq_left hp1, min_eq_left hp2, LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    ring) z
  rw [Polynomial.sum_def, Finset.sum_apply, Pi.zero_apply] at h1
  rw [Polynomial.sum_def, ← h1]
  have hsupp : (P.comp (Polynomial.C (cA s i l i) * Polynomial.X)).support = P.support := by
    ext n; simp [Polynomial.mem_support_iff, hco, hc]
  rw [hsupp]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hco, hpow n F hF]
  simp only [Pi.smul_apply, smul_eq_mul, sh_apply, mul_one]
  ring

end GeneralLinearForms.GodementJacquet.CentralPolynomialRelation
