import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.VariableTruncation
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.HeckeRelation.CentralElement

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SymmetricFunctionAnnihilation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GodementJacquet.CentralPolynomialRelation

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i l : ℕ}

def WW (θ : GL (Fin (i + l)) (v.adicCompletion k) → ℂ) : Prop :=
  (∀ (x : Blk (i + l) i → v.adicCompletion k) g, θ (uni x * g) = θ g) ∧ IsRightSpherical v θ

def rho (θ : GL (Fin (i + l)) (v.adicCompletion k) → ℂ) : G k i × G k l → ℂ := fun z => θ (bl (gv v z.1) (gv v z.2))

theorem act_WW_of_isHk {ϖ 𝔥} (H : IsHeckeRealisation₂ (n := i + l) v ϖ 𝔥) (F) {θ} (h : WW θ) : WW (act (𝔥 F) θ) :=
  ⟨fun x g => by unfold act; simp only [mul_assoc, h.1], H.rk F θ h.2⟩

theorem heckeAction_zero₄ {n : ℕ} {ϖ 𝔥} (H : IsHeckeRealisation₂ (n := n) v ϖ 𝔥) {θ} (h : IsRightSpherical v θ) : act (𝔥 0) θ = 0 := by
  have h1 := H.lin 1 0 0 θ h
  simp only [smul_zero, add_zero, one_smul] at h1
  simpa using h1

theorem heckeAction_add₄ {n : ℕ} {ϖ 𝔥} (H : IsHeckeRealisation₂ (n := n) v ϖ 𝔥) (F F') {θ} (h : IsRightSpherical v θ) :
    act (𝔥 (F + F')) θ = act (𝔥 F) θ + act (𝔥 F') θ := by
  have h1 := H.lin 1 F F' θ h
  simpa only [one_smul] using h1

theorem heckeAction_C {n : ℕ} {ϖ 𝔥} (H : IsHeckeRealisation₂ (n := n) v ϖ 𝔥) (c : ℂ) {θ} (h : IsRightSpherical v θ) :
    act (𝔥 (MvPolynomial.C c)) θ = c • θ := by
  have h1 := H.lin c 1 0 θ h
  rw [heckeAction_zero₄ H h, H.one θ h, add_zero, add_zero] at h1
  rw [← h1]
  congr 2
  rw [MvPolynomial.smul_eq_C_mul, mul_one]

theorem rho_inv (hbl : AllBlockMatrixIdentities) (C : St_cmp) {θ : GL (Fin (i + l)) (v.adicCompletion k) → ℂ} (h : WW θ) :
    rho θ ∈ Inv v i l := fun κ hκ κ' hκ' a d => by
  show θ (bl (gv v (a * finitePlaceEmbedding v κ)) (gv v (d * finitePlaceEmbedding v κ'))) = θ (bl (gv v a) (gv v d))
  rw [map_mul, map_mul, ((C k i).jF v κ).2.1, ((C k l).jF v κ').2.1, (hbl _ i l).mul.2, h.2 _ (bl_mem_KO hbl hκ hκ')]

theorem rho_rel (hbl : AllBlockMatrixIdentities) (C : St_cmp) (hcos : St_cos) (hsat : St_sat) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    {θ : GL (Fin (i + l)) (v.adicCompletion k) → ℂ} (h : WW θ) (j : ℕ) (hj : j ≤ i + l) (z : G k i × G k l) :
    rho (NormalisedHeckeOperator₂ v ϖ j θ) z = ((√(q v) : ℂ) ^ (j * (i + l - j)))⁻¹ * ∑ p ∈ ad i l j, (q v : ℂ) ^ (p.1 * (l - p.2)) *
      TA v ϖ i l p.1 (RightHeckeOperator v ϖ i l p.2 (rho θ)) z := by
  have h1 := hsat k v i l ϖ (fun x => θ (bl (gv v z.1) (gv v z.2) * x)) hϖ (fun X y => by
      obtain ⟨X', hX'⟩ := exists_bl_mul_uni_eq_uni_mul_bl hbl (gv v z.1) (gv v z.2) X
      show θ (bl (gv v z.1) (gv v z.2) * (uni X * y)) = θ (bl (gv v z.1) (gv v z.2) * y)
      rw [← mul_assoc, hX', mul_assoc, h.1])
    (fun x hx y => by
      show θ (bl (gv v z.1) (gv v z.2) * (y * x)) = θ (bl (gv v z.1) (gv v z.2) * y)
      rw [← mul_assoc, h.2 x hx]) j hj
  show ((√(q v) : ℂ) ^ (j * (i + l - j)))⁻¹ * _ = _
  congr 1
  refine h1.trans (Finset.sum_congr rfl fun p hp => ?_)
  simp only [ad, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
  rw [TA_eq_sum_cosets, sum_oS_eq_finsum_orbit v ϖ hcos hϖ hp.1.1]
  simp only [TB_eq_sum_cosets, sum_oS_eq_finsum_orbit v ϖ hcos hϖ hp.1.2, rho, map_mul, ((C k i).jF v _).2.1, ((C k l).jF v _).2.1,
    (hbl _ i l).mul.2]

theorem rho_sh (hbl : AllBlockMatrixIdentities) (C : St_cmp) (ϖ : (v.adicCompletion k)ˣ)
    (θ : GL (Fin (i + l)) (v.adicCompletion k) → ℂ) (n : ℕ) (z : G k i × G k l) :
    sh (finitePlaceEmbedding v (blockScalarDiagonal i ϖ) ^ n) 1 (rho θ) z = θ ((blockScalarDiagonal i ϖ : GL (Fin (i + l)) _) ^ n * bl (gv v z.1) (gv v z.2)) := by
  rw [sh_apply, (hbl _ i l).diagonalEqBlock, bl_one_pow hbl, ← (hbl _ i l).mul.2, one_mul,
    (Commute.pow_left (show Commute (blockScalarDiagonal i ϖ) (gv v z.1) from GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃ ϖ _) n).eq]
  show θ (bl (gv v (z.1 * finitePlaceEmbedding v (blockScalarDiagonal i ϖ) ^ n)) (gv v (z.2 * 1))) = _
  rw [mul_one, map_mul, map_pow, ((C k i).jF v _).2.1]

end GeneralLinearForms.Proofs₂.SymmetricFunctionAnnihilation
