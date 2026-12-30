import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.UnramifiedPrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.RootElementMembership
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.IwahoriEigenvectors.IwahoriSet
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.LocalIwasawaRule
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.ShintaniDiagonalConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedHeckeEigenvalues
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SphericalVectors GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {S : GL (Fin n) (v.adicCompletion k) → ℂ}

theorem s_out (hK : ∀ κ ∈ KO v n, ∀ g, S (g * κ) = S g) (g a : GL (Fin n) (v.adicCompletion k)) :
    S (g * ((a : GL (Fin n) (v.adicCompletion k)) : GL (Fin n) (v.adicCompletion k) ⧸ KO v n).out) = S (g * a) := by
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO v n) a
  rw [hκ, ← mul_assoc, hK _ κ.2]

theorem sum_left (hK : ∀ κ ∈ KO v n, ∀ g, S (g * κ) = S g) (b : GL (Fin n) (v.adicCompletion k) ⧸ KO v n)
    (g x : GL (Fin n) (v.adicCompletion k)) (hx : x ∈ KO v n) :
    ∑ᶠ h ∈ MulAction.orbit (KO v n) b, S (g * x * h.out) = ∑ᶠ h ∈ MulAction.orbit (KO v n) b, S (g * h.out) := by
  let x' : KO v n := ⟨x, hx⟩
  refine finsum_mem_eq_of_bijOn (fun h => x' • h) ⟨?_, ?_, ?_⟩ fun h _ => ?_
  · rintro _ ⟨κ, rfl⟩
    exact ⟨x' * κ, mul_smul _ _ _⟩
  · intro h _ h' _ e
    exact MulAction.injective x' e
  · intro h hh
    refine ⟨x'⁻¹ • h, ?_, smul_inv_smul x' h⟩
    obtain ⟨κ, rfl⟩ := hh
    exact ⟨x'⁻¹ * κ, mul_smul _ _ _⟩
  · have e : x' • h = ((x * h.out : GL (Fin n) (v.adicCompletion k)) : GL (Fin n) (v.adicCompletion k) ⧸ KO v n) := by
      conv_lhs => rw [← QuotientGroup.out_eq' h]
      rfl
    show S (g * x * h.out) = S (g * (x' • h).out)
    rw [e, s_out hK, mul_assoc]

theorem sum_cos (hK : ∀ κ ∈ KO v n, ∀ g, S (g * κ) = S g) {i : ℕ} {ϖ : (v.adicCompletion k)ˣ}
    {U : Finset (Fin n) → Finset (GL (Fin n) (v.adicCompletion k))}
    (hbij : Set.BijOn (fun x : Finset (Fin n) × GL (Fin n) (v.adicCompletion k) =>
      ((x.2 * dg fun j => if j ∈ x.1 then ϖ else 1 : GL (Fin n) _) : _ ⧸ KO v n)) {x | x.1.card = i ∧ x.2 ∈ U x.1}
      (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n))) (g : GL (Fin n) (v.adicCompletion k)) :
    ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n), S (g * h.out) =
      ∑ I ∈ Finset.powersetCard i Finset.univ, ∑ u ∈ U I, S (g * (u * dg fun j => if j ∈ I then ϖ else 1)) := by
  let r : Finset (Finset (Fin n) × GL (Fin n) (v.adicCompletion k)) :=
    ((Finset.powersetCard i Finset.univ) ×ˢ (Finset.univ.biUnion U)).filter fun x => x.2 ∈ U x.1
  have hr : ∀ p : Finset (Fin n) × GL (Fin n) (v.adicCompletion k),
      p ∈ r ↔ p.1 ∈ Finset.powersetCard i Finset.univ ∧ p.2 ∈ U p.1 := fun p => by
    simp only [r, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, p.1, h.2⟩, h.2⟩⟩
  have hS : {x : Finset (Fin n) × GL (Fin n) (v.adicCompletion k) | x.1.card = i ∧ x.2 ∈ U x.1} = ↑r := by
    ext p
    simp [hr, Finset.mem_powersetCard]
  rw [← finsum_mem_eq_of_bijOn _ hbij (f := fun x => S (g * (x.2 * dg fun j => if j ∈ x.1 then ϖ else 1))), hS,
    finsum_mem_coe_finset, Finset.sum_finset_product r _ _ hr]
  intro x _
  exact (s_out hK _ _).symm

theorem finset_prod_zpow_eq_zpow_sum₂ {ι : Type} {Q : ℂ} (hQ : Q ≠ 0) (s : Finset ι) (a : ι → ℤ) : ∏ j ∈ s, Q ^ a j = Q ^ ∑ j ∈ s, a j :=
  Finset.induction_on s (by simp) fun j s hj ih => by rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ hQ, ih]

theorem fac (Bs : AdeleComponentProperties k) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (β : Fin n → ℂ) (I : Finset (Fin n)) (j : Fin n) :
    IwahoriForms.chU v (List.ofFn β) j (if j ∈ I then ϖ else 1) *
      ((‖((if j ∈ I then ϖ else 1 : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ) =
    (if j ∈ I then β j else 1) * ((√(q v) : ℝ) : ℂ) ^ (-(((n : ℤ) - 1 - 2 * j.val) * if j ∈ I then 1 else 0)) := by
  have hq : 0 < q v := lt_trans one_pos (RecurrencesAndSeparation_Lib_loc.q_gt v)
  split_ifs with h
  · have hn := JacquetShalikaLocalTerms.norm_unif Bs v ϖ hϖ
    rw [IntertwiningWhittakerValue.unramifiedCharacter_eq_getD_zpow _ _ _ (-1) (by rw [hn, _root_.zpow_neg_one]), hn]
    have e1 : (List.ofFn β).getD j.val 1 = β j := by
      rw [List.getD_eq_getElem _ _ (by simp)]; simp
    rw [e1, neg_neg, zpow_one, mul_one]
    congr 1
    rw [← Complex.ofReal_zpow]
    congr 1
    conv_lhs => rw [← Real.sq_sqrt hq.le]
    rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_neg (Real.sqrt_nonneg _), ← Real.rpow_mul (Real.sqrt_nonneg _)]
    congr 1
    push_cast
    ring
  · rw [IntertwiningWhittakerValue.unramifiedCharacter_eq_getD_zpow _ _ _ 0 (by simp)]
    simp

theorem wt (Bs : AdeleComponentProperties k) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (β : Fin n → ℂ) (I : Finset (Fin n)) :
    ((q v : ℝ) : ℂ) ^ (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I).card *
    ∏ j : Fin n, IwahoriForms.chU v (List.ofFn β) j (if j ∈ I then ϖ else 1) *
      ((‖((if j ∈ I then ϖ else 1 : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ) =
    ((√(q v) : ℝ) : ℂ) ^ (I.card * (n - I.card)) * ∏ j ∈ I, β j := by
  have hq : 0 < q v := lt_trans one_pos (RecurrencesAndSeparation_Lib_loc.q_gt v)
  set Q : ℂ := ((√(q v) : ℝ) : ℂ) with hQ
  have hQ0 : Q ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne'
  have hQ2 : Q ^ 2 = ((q v : ℝ) : ℂ) := by rw [hQ, ← Complex.ofReal_pow, Real.sq_sqrt hq.le]
  have hc : I.card ≤ n := by simpa using Finset.card_le_univ I
  rw [Finset.prod_congr rfl fun j _ => fac Bs hϖ β I j, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
    finset_prod_zpow_eq_zpow_sum₂ hQ0, Finset.sum_neg_distrib]
  have e := ShintaniRecursionProof.comb I
  have e2 : ∑ j : Fin n, ((n : ℤ) - 1 - 2 * j.val) * (if j ∈ I then 1 else 0) = twoRhoPairing (fun j => if j ∈ I then 1 else 0) := rfl
  rw [e2, ← hQ2, ← pow_mul, mul_left_comm, ← zpow_natCast, ← zpow_natCast Q (I.card * (n - I.card)), ← zpow_add₀ hQ0, mul_comm]
  congr 2
  push_cast [Nat.cast_sub hc]
  linarith

end GeneralLinearForms.Proofs₂.UnramifiedHeckeEigenvalues
