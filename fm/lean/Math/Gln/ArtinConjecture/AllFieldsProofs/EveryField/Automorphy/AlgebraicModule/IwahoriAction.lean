import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.AlgebraicModule.Statements
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.Basic
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.LocalModules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.Action
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.AlgebraicModule.IwahoriRowAction
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory MonoidalCategory
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc

variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

def embeddingTensorMatrix (𝒲 : Emb p K → Loc.Weight N) (A : ∀ σ, Matrix (𝒲 σ).d (𝒲 σ).d (NormalClosureIntegers K)) :
    Matrix (∀ σ, (𝒲 σ).d) (∀ σ, (𝒲 σ).d) (NormalClosureIntegers K) := .of fun u v => ∏ σ, A σ (u σ) (v σ)

theorem tmat_const_one_eq_one (𝒲 : Emb p K → Loc.Weight N) : embeddingTensorMatrix 𝒲 (fun _ => 1) = 1 := by
  ext u v; simp [embeddingTensorMatrix, Matrix.one_apply, Finset.prod_boole, funext_iff]

theorem embeddingTensorMatrix_mul (𝒲 : Emb p K → Loc.Weight N) (A B : ∀ σ, Matrix (𝒲 σ).d (𝒲 σ).d (NormalClosureIntegers K)) :
    embeddingTensorMatrix 𝒲 (fun σ => A σ * B σ) = embeddingTensorMatrix 𝒲 A * embeddingTensorMatrix 𝒲 B := by
  ext u v; simp [embeddingTensorMatrix, Matrix.mul_apply, Finset.prod_univ_sum, Finset.prod_mul_distrib]

theorem norm_le_one [NeZero N] {g : GL (Fin N) K} (h : g ∈ An.iwahoriSubgroup₈ K N) (i j) : ‖g.val i j‖ ≤ 1 :=
  (mem_iwahori_iff₆.1 h).1.1 i j

theorem rows'_action [NeZero N] {R : Type} [CommRing R] (𝒲 : Emb p K → Loc.Weight N) (k : ℤ) (j : NormalClosureIntegers K →+* R) :
    (LocalMonoidModule.rows' 𝒲 k j).A 1 = 1 ∧ ∀ g ∈ An.iwahoriSubgroup₈ K N, ∀ h ∈ An.iwahoriSubgroup₈ K N,
      (LocalMonoidModule.rows' 𝒲 k j).A (g * h) = (LocalMonoidModule.rows' 𝒲 k j).A h * (LocalMonoidModule.rows' 𝒲 k j).A g := by
  have key {x : GL (Fin N) K} (h : x ∈ An.iwahoriSubgroup₈ K N) (σ : Emb p K) :
      (NormalClosureIntegers K).subtype.mapMatrix (x.val.map (integralEmbedding σ)) = σ.toRingHom.mapMatrix x.val :=
    Matrix.ext fun a b => coe_integralEmbedding σ (norm_le_one h a b)
  have inj : Function.Injective ((NormalClosureIntegers K).subtype.mapMatrix (m := Fin N)) :=
    Matrix.map_injective Subtype.val_injective
  have one (σ : Emb p K) : (1 : GL (Fin N) K).val.map (integralEmbedding σ) = 1 :=
    inj (by rw [key (one_mem _), Units.val_one, map_one, map_one])
  have mul {x y : GL (Fin N) K} (hx : x ∈ An.iwahoriSubgroup₈ K N) (hy : y ∈ An.iwahoriSubgroup₈ K N) (σ : Emb p K) :
      (x * y).val.map (integralEmbedding σ) = x.val.map (integralEmbedding σ) * y.val.map (integralEmbedding σ) :=
    inj (by rw [key (mul_mem hx hy), Units.val_mul, map_mul, map_mul, key hx, key hy])
  let T (x : GL (Fin N) K) := (embeddingTensorMatrix 𝒲 fun σ => (𝒲 σ).ρ (x.val.map (integralEmbedding σ))).map j
  let c (x : GL (Fin N) K) : R := j (normUnitPart (x.val.det ^ k))
  have T1 : T 1 = 1 := by
    simp only [T]; rw [show (fun σ => (𝒲 σ).ρ ((1 : GL (Fin N) K).val.map (integralEmbedding σ))) = fun _ => 1 from
      funext fun σ => by rw [one σ, map_one], tmat_const_one_eq_one, Matrix.map_one j (map_zero j) (map_one j)]
  have Tm {x y} (hx : x ∈ An.iwahoriSubgroup₈ K N) (hy : y ∈ An.iwahoriSubgroup₈ K N) : T (x * y) = T x * T y := by
    simp only [T]; rw [show (fun σ => (𝒲 σ).ρ ((x * y).val.map (integralEmbedding σ))) =
      fun σ => (𝒲 σ).ρ (x.val.map (integralEmbedding σ)) * (𝒲 σ).ρ (y.val.map (integralEmbedding σ)) from
      funext fun σ => by rw [mul hx hy σ, map_mul], embeddingTensorMatrix_mul, Matrix.map_mul]
  have c1 : c 1 = 1 := by simp [c]
  have cm (x y) : c (x * y) = c x * c y := by simp [c, Matrix.det_mul, mul_zpow, normUnitPart_mul]
  refine ⟨LinearMap.ext fun (r : (∀ σ, (𝒲 σ).d) → R) => ?_, fun g hg h hh => LinearMap.ext fun (r : (∀ σ, (𝒲 σ).d) → R) => ?_⟩
  · change c 1 • Matrix.vecMul r (T 1) = r
    rw [T1, c1, Matrix.vecMul_one, one_smul]
  · change c (g * h) • Matrix.vecMul r (T (g * h)) = c h • Matrix.vecMul (c g • Matrix.vecMul r (T g)) (T h)
    rw [Tm hg hh, cm, Matrix.smul_vecMul, Matrix.vecMul_vecMul, smul_smul, mul_comm]

end IwahoriRowAction

theorem algebraicModuleRowAction_holds : AlgebraicModuleRowAction := by
  intro p _ D 𝔫 V S δ ρ L _ 𝒱' j u
  exact IwahoriRowAction.rows'_action _ _ _

end ArtinAllFieldsProofs.EfAuto.AlgebraicModule
