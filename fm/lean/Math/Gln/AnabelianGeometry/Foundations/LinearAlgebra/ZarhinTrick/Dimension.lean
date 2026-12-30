import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.Lagrangian

namespace PadicSections.G.IsotropicSubspaceDimension

open Matrix PadicSections.G.SkewFormOrthogonal PadicSections.G.MatrixActionLinear PadicSections.G.BilinearActionGram PadicSections.G.IsotropicSubspaceForm PadicSections.G.IsotropicAction
  PadicSections.G.LagrangianHalves

variable {F : Type} [Field F] [CharZero F] {n : Type} [Fintype n] [DecidableEq n]

def inc (U : Submodule F (n → F)) : (Fin 4 → U) →ₗ[F] (Fin 4 → n → F) :=
  LinearMap.pi (fun i => U.subtype ∘ₗ LinearMap.proj i)

omit [CharZero F] [Fintype n] [DecidableEq n] in
theorem inc_apply (U : Submodule F (n → F)) (p : Fin 4 → U) (i : Fin 4) :
    inc U p i = (p i : n → F) := rfl

def th (Ψ : Matrix n n F) (I : Matrix (Fin 4) (Fin 4) F) (W : Submodule F (n → F)) :
    ((Fin 4 → W) × (Fin 4 → Ψ.toBilin'.orthogonal W)) →ₗ[F]
      ((Fin 4 → n → F) × (Fin 4 → n → F)) :=
  (inc W ∘ₗ LinearMap.fst _ _ _ + inc _ ∘ₗ LinearMap.snd _ _ _).prod
    (matrixQuadrupleAction I ∘ₗ (inc W ∘ₗ LinearMap.fst _ _ _ - inc _ ∘ₗ LinearMap.snd _ _ _))

omit [CharZero F] in
theorem th_apply (Ψ : Matrix n n F) (I : Matrix (Fin 4) (Fin 4) F) (W : Submodule F (n → F))
    (p : (Fin 4 → W) × (Fin 4 → Ψ.toBilin'.orthogonal W)) :
    th Ψ I W p = (inc W p.1 + inc _ p.2, matrixQuadrupleAction I (inc W p.1 - inc _ p.2)) := rfl

omit [CharZero F] in
theorem range_th (Ψ : Matrix n n F) (I : Matrix (Fin 4) (Fin 4) F) (W : Submodule F (n → F)) :
    Set.range (th Ψ I W) = ZarhinPairSpace Ψ I W := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨inc W p.1, fun i => (p.1 i).2, inc _ p.2, fun i => ?_, rfl⟩
    exact (mem_orth Ψ W _).1 (p.2 i).2
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨(fun i => ⟨x i, hx i⟩, fun i => ⟨y i, (mem_orth Ψ W _).2 (hy i)⟩), ?_⟩
    rfl

theorem th_inj (Ψ : Matrix n n F) (I : Matrix (Fin 4) (Fin 4) F) (hI : I.transpose * I = -1)
    (W : Submodule F (n → F)) : Function.Injective (th Ψ I W) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  rw [th_apply, Prod.mk_eq_zero] at hp
  obtain ⟨h1, h2⟩ := hp
  have h3 : inc W p.1 - inc _ p.2 = 0 := by
    have := congrArg (matrixQuadrupleAction I.transpose) h2
    rw [tt_act I hI, map_zero] at this
    exact neg_eq_zero.1 this
  have h4 : (2 : F) • inc W p.1 = 0 := by
    rw [two_smul]
    calc inc W p.1 + inc W p.1 = (inc W p.1 + inc _ p.2) + (inc W p.1 - inc _ p.2) := by abel
      _ = 0 := by rw [h1, h3, add_zero]
  have h5 : inc W p.1 = 0 := (smul_eq_zero.1 h4).resolve_left two_ne_zero
  have h6 : inc _ p.2 = 0 := by rw [h5, zero_sub] at h3; exact neg_eq_zero.1 h3
  ext i j
  · exact congrFun (congrFun h5 i) j
  · exact congrFun (congrFun h6 i) j

theorem finrank_span_sp_eq_four_mul_card (Ψ : Matrix n n F) (hd : IsUnit Ψ.det) (I : Matrix (Fin 4) (Fin 4) F)
    (hI : I.transpose * I = -1) (W : Submodule F (n → F)) :
    Module.finrank F (Submodule.span F (ZarhinPairSpace Ψ I W)) = 4 * Fintype.card n := by
  rw [← range_th Ψ I W, ← LinearMap.coe_range, Submodule.span_eq,
    LinearMap.finrank_range_of_inj (th_inj Ψ I hI W), Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← mul_add, finrank_sum Ψ hd W]

end PadicSections.G.IsotropicSubspaceDimension
