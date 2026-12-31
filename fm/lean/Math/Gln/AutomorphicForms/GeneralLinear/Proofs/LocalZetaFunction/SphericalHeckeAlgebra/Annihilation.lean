import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.BlockRestriction
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain RamanujanSelberg Matrix Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SymmetricFunctionAnnihilation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GodementJacquet.CentralPolynomialRelation

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i l : ℕ}

theorem core (hbl : AllBlockMatrixIdentities) (C : St_cmp) (hcos : St_cos) (hcm : SphericalHeckeGeneratorsCommute) (hsat : St_sat) {ϖ : (v.adicCompletion k)ˣ}
    (hϖ : Unif v ϖ) {𝔥} (H : IsHeckeRealisation₂ (n := i + l) v ϖ 𝔥) (hs : (√(q v) : ℂ) ≠ 0) (hs2 : (√(q v) : ℂ) ^ 2 = (q v : ℂ))
    (P : ℂ[X]) {F : MvPolynomial ℕ ℂ} {Qt : MvPolynomial (ℕ ⊕ ℕ) ℂ}
    (h : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (A B : ℕ → R), A 0 = 1 → B 0 = 1 →
      MvPolynomial.aeval (fun j => ∑ p ∈ ad i l j, A p.1 * B p.2) F = MvPolynomial.aeval (Sum.elim A B) Qt *
        Polynomial.aeval (A i) (P.comp (Polynomial.C (cA (√(q v) : ℂ) i l i)⁻¹ * Polynomial.X)))
    (θ : GL (Fin (i + l)) (v.adicCompletion k) → ℂ) (hθ : WW θ)
    (hP : ∀ g, P.sum (fun j c => c * θ ((blockScalarDiagonal i ϖ : GL (Fin (i + l)) _) ^ j * g)) = 0) :
    rho (act (𝔥 (sg (i + l) F)) θ) = 0 := by
  set s : ℂ := (√(q v) : ℂ) with hsd
  let A0 : ℕ → Module.End ℂ (G k i × G k l → ℂ) := fun p => cA s i l (min p i) • TA v ϖ i l (min p i)
  let B0 : ℕ → Module.End ℂ (G k i × G k l → ℂ) := fun p => cB s i l (min p l) • RightHeckeOperator v ϖ i l (min p l)
  have hopA : ∀ p, IsScaledHeckeOperator v ϖ i l (A0 p) := fun p => Or.inl ⟨_, _, min_le_right _ _, rfl⟩
  have hopB : ∀ p, IsScaledHeckeOperator v ϖ i l (B0 p) := fun p => Or.inr ⟨_, _, min_le_right _ _, rfl⟩
  let A : ℕ → Module.End ℂ (Inv v i l) := fun p => (A0 p).restrict fun _ hF => op_inv hcos hcm hϖ (hopA p) hF
  let B : ℕ → Module.End ℂ (Inv v i l) := fun p => (B0 p).restrict fun _ hF => op_inv hcos hcm hϖ (hopB p) hF
  have hval : ∀ S ∈ Set.range A ∪ Set.range B, ∃ T, IsScaledHeckeOperator v ϖ i l T ∧ ∀ x : Inv v i l, (S x : G k i × G k l → ℂ) = T x := by
    rintro S (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨A0 p, hopA p, fun x => rfl⟩
    · exact ⟨B0 p, hopB p, fun x => rfl⟩
  obtain ⟨Ψ, hX, Q, hQ⟩ := p1 h (Inv v i l) A B (fun S hS T hT => by
      obtain ⟨S0, hS0, h1⟩ := hval S hS
      obtain ⟨T0, hT0, h2⟩ := hval T hT
      refine LinearMap.ext fun x => Subtype.ext ?_
      rw [Module.End.mul_apply, Module.End.mul_apply, h1, h2, h2, h1]
      exact op_comm hcos hcm hϖ hS0 hT0 x.2)
    (LinearMap.ext fun x => Subtype.ext (by
      show A0 0 x.1 = x.1
      simp [A0, cA, TA_zero_eq_self hcos hϖ x.2]))
    (LinearMap.ext fun x => Subtype.ext (by
      show B0 0 x.1 = x.1
      simp [B0, cB, TB_zero_eq_self hcos hϖ x.2]))
  have hTn : ∀ j ≤ i + l, ∀ θ : GL (Fin (i + l)) (v.adicCompletion k) → ℂ, WW θ → WW (NormalisedHeckeOperator₂ v ϖ j θ) := fun j hj θ hθ => by
    rw [← H.gen j hj θ hθ.2]; exact act_WW_of_isHk H _ hθ
  have hXj : ∀ j (hj : j ≤ i + l) (θ : GL (Fin (i + l)) (v.adicCompletion k) → ℂ) (hθ : WW θ),
      Ψ (MvPolynomial.X j) ⟨rho θ, rho_inv hbl C hθ⟩ = ⟨rho (NormalisedHeckeOperator₂ v ϖ j θ), rho_inv hbl C (hTn j hj θ hθ)⟩ := by
    intro j hj θ hθ
    refine Subtype.ext ?_
    rw [hX, LinearMap.sum_apply, Submodule.coe_sum]
    funext z
    rw [Finset.sum_apply]
    show _ = rho (NormalisedHeckeOperator₂ v ϖ j θ) z
    rw [rho_rel hbl C hcos hsat hϖ hθ j hj z, ← hsd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [ad, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
    obtain ⟨⟨hp1, hp2⟩, rfl⟩ := hp
    show A0 p.1 (B0 p.2 (rho θ)) z = _
    rw [← hs2, ← sc s hs hp1 hp2]
    simp only [A0, B0, min_eq_left hp1, min_eq_left hp2, LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    field_simp
  have key : ∀ (Gp : MvPolynomial ℕ ℂ) (θ : GL (Fin (i + l)) (v.adicCompletion k) → ℂ) (hθ : WW θ),
      (Ψ Gp ⟨rho θ, rho_inv hbl C hθ⟩ : G k i × G k l → ℂ) = rho (act (𝔥 (sg (i + l) Gp)) θ) := by
    intro Gp
    induction Gp using MvPolynomial.induction_on with
    | C c =>
      intro θ hθ
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
        MvPolynomial.algebraMap_eq, heckeAction_C H c hθ.2]
      rfl
    | add p r hp hr =>
      intro θ hθ
      rw [map_add, map_add, heckeAction_add₄ H _ _ hθ.2, LinearMap.add_apply, Submodule.coe_add, hp θ hθ, hr θ hθ]
      rfl
    | mul_X p j hp =>
      intro θ hθ
      rw [map_mul, map_mul, Module.End.mul_apply]
      by_cases hj : j ≤ i + l
      · rw [hXj j hj θ hθ, hp _ (hTn j hj θ hθ), sg_X_eq_X_of_le hj, H.mul _ _ θ hθ.2, H.gen j hj θ hθ.2]
      · have he : ad i l j = ∅ := by
          refine Finset.filter_eq_empty_iff.2 fun p hp => ?_
          simp only [Finset.mem_product, Finset.mem_range] at hp
          omega
        rw [hX, he, Finset.sum_empty, LinearMap.zero_apply, map_zero, sg_X_eq_zero_of_not_le hj, mul_zero, heckeAction_zero₄ H hθ.2]
        rfl
  rw [← key F θ hθ, hQ, Module.End.mul_apply]
  have hc : cA s i l i ≠ 0 := by simp [cA, hs]
  set S : Module.End ℂ (Inv v i l) := (cA s i l i)⁻¹ • A i with hS
  have hS1 : ∀ x : Inv v i l, (S x : G k i × G k l → ℂ) = sh (finitePlaceEmbedding v (blockScalarDiagonal i ϖ)) 1 x.1 := fun x => by
    show (cA s i l i)⁻¹ • A0 i x.1 = _
    simp only [A0, min_self, LinearMap.smul_apply, TA_top_eq_sh hcos hϖ x.2, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hpow : ∀ (n : ℕ) (x : Inv v i l), ((S ^ n) x : G k i × G k l → ℂ) = sh (finitePlaceEmbedding v (blockScalarDiagonal i ϖ) ^ n) 1 x.1 := by
    intro n
    induction n with
    | zero => intro x; funext z; simp [sh_apply]
    | succ n ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, ih, hS1]
      funext z
      simp only [sh_apply, mul_one, pow_succ, mul_assoc]
  have h0 : Polynomial.aeval (A i) (P.comp (Polynomial.C (cA s i l i)⁻¹ * Polynomial.X))
      (⟨rho θ, rho_inv hbl C hθ⟩ : Inv v i l) = 0 := by
    have e : Polynomial.aeval (A i) (Polynomial.C (cA s i l i)⁻¹ * Polynomial.X) = S := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hS, Algebra.smul_def]
    rw [Polynomial.aeval_comp, e, Polynomial.aeval_endomorphism, Polynomial.sum_def]
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    funext z
    rw [Finset.sum_apply]
    have := hP (bl (gv v z.1) (gv v z.2))
    rw [Polynomial.sum_def] at this
    refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) this
    rw [Submodule.coe_smul, hpow, Pi.smul_apply, rho_sh hbl C, smul_eq_mul]
  rw [h0, map_zero]
  rfl

theorem main : ConverseTheoremPreliminaries.St_base → SymmetricFunctions.LocalIwasawaDecomposition₃ → GodementJacquet.AllBlockMatrixIdentities → AdelicAnalysis.St_bas → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → GodementJacquet.St_sat → St_sym → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure →
    GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → HeckeKillsConstantTerm := by
  intro hb hiwa hbl _ hcm hsat hsym C hq1 _ _ _ _ _ _ _ k _ _ v i l ϖ 𝔥 P hϖ H
  have hq : 0 < q v := lt_of_lt_of_le two_pos ((hq1 k).1 v)
  have hs : ((√(q v) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  have hs2 : ((√(q v) : ℝ) : ℂ) ^ 2 = (q v : ℂ) := by exact_mod_cast Real.sq_sqrt hq.le
  have hc : cA (√(q v) : ℂ) i l i ≠ 0 := by simp [cA, hs]
  obtain ⟨F, Qt, hF, hR⟩ := hsym i l (P.comp (Polynomial.C (cA (√(q v) : ℂ) i l i)⁻¹ * Polynomial.X))
  refine ⟨sg (i + l) F, (cA (√(q v) : ℂ) i l i)⁻¹, inv_ne_zero hc, le_of_mem_vars_sg _ _, fun β hβ => ?_, fun θ hU hK hP => ?_⟩
  · rw [eval_sg_eq_eval_of_vanishing _ _ (fun j hj => by
      rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by omega)]; simp) F, hF β hβ]
    simp
  · have hW := act_WW_of_isHk H (sg (i + l) F) (⟨hU, hK⟩ : WW θ)
    have h0 := core hbl C hb.cos hcm hsat hϖ H hs hs2 P hR θ ⟨hU, hK⟩ hP
    funext g
    obtain ⟨t, ⟨y, κ, hy, hκ, hx0⟩, -⟩ := hiwa k v (i + l) ϖ hϖ g
    obtain ⟨X, a1, d1, -, -, rfl⟩ := ((hbl _ i l).uni y).1 hy
    rw [(hbl _ i l).dg, mul_assoc (uni X), ← (hbl _ i l).mul.2] at hx0
    rw [hx0, hW.2 κ hκ, hW.1]
    have := congrFun h0 (finitePlaceEmbedding v (a1 * dg fun a => ϖ ^ t (Fin.castAdd l a)), finitePlaceEmbedding v (d1 * dg fun a => ϖ ^ t (Fin.natAdd i a)))
    simp only [rho, ((C k i).jF v _).2.1, ((C k l).jF v _).2.1] at this
    exact this

end GeneralLinearForms.Proofs₂.SymmetricFunctionAnnihilation
