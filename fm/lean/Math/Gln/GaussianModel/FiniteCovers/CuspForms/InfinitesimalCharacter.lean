import Gln.GaussianModel.FiniteCovers.CuspForms.DerivativesAtInfinity
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Existence
import Gln.GaussianModel.RankTwo.Automorphic.EigenformExistence.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FiniteCoverTheory.Forms
open GaussianFoundations.Ideles hiding near
open NumberField MeasureTheory Automorphic Automorphic.Vectors
open RankTwoForms.Statement (Eigenform)
open Statement (near HasExponents)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical

variable {F : Type} [Field F] [NumberField F]

theorem deriv_eq_sum {φ : GA F → ℂ} {τ s t} (h : HasExponents φ τ s t) (g) (i j : Fin 2) (x : F) :
    deriv (fun t : ℝ => near φ g (t • Matrix.single i j (mixedEmbedding F x))) 0 = ∑ σ : F →+* ℂ, σ x * Statement.lie σ i j φ g := by
  obtain ⟨L, d⟩ := (h.hasDerivs g).differentiableAt (by simp)
  obtain ⟨c, e⟩ := (Submodule.top_le_span_range_iff_forall_exists_fun ℂ).1 ((independent_embAt F).span_eq_top_of_card_eq_finrank
    (by rw [Module.finrank_linearMap_self, mixedEmbedding.finrank, Embeddings.card])).ge (L.1 ∘ₗ Matrix.singleLinearMap ℝ i j)
  replace e (y : mixedSpace F) : L (.single i j y) = ∑ σ, c σ * embAt σ y := by simpa using congr($e y).symm
  refine (deriv_near d (Matrix.single i j (mixedEmbedding F x))).trans ((e _).trans (Finset.sum_congr rfl fun σ _ => ?_))
  rw [lie_eq d, part, Matrix.smul_single, up_single, up_single, e, e, embAt_embedding, mul_comm]; congr 1
  have : ((InfinitePlace.mk σ).mult : ℂ) ≠ 0 := Nat.cast_ne_zero.2 InfinitePlace.mult_ne_zero
  simp only [embAt_atEmbedding, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_eq_mul,
    mul_one, map_one, Complex.conj_I]
  rw [eq_div_iff this]; ring_nf; simp only [Complex.I_sq]; ring

def valueAt (g : GA F) : Fn F →L[ℝ] ℂ := BoundedContinuousFunction.evalCLM ℝ g

theorem lie_smooth {φ : Fn F} (s : Smooth φ) (σ i j) : Statement.lie σ i j φ = lie σ (.single i j 1) φ := funext fun g => by
  refine (lie_eq (φ := φ) (g := g) ((valueAt g).hasFDerivAt.comp 1 (s.differentiableAt (by simp)).hasFDerivAt) i j).trans
    (.trans ?_ (lie_eq_part _ φ (BoundedContinuousFunction.evalCLM ℂ g).1).symm)
  simp only [s.der_eq]; rfl

theorem exists_hasExponents {f : Eigenform F} {R : Space f} {S φ} (m : R.Has S φ) (σ) : ∃ s t, HasExponents φ σ s t := by
  obtain ⟨r, sq⟩ := IsAlgClosed.exists_eq_mul_self (R.casimir σ + 1)
  refine ⟨(R.centre σ + r) / 2, (R.centre σ - r) / 2, fun g => ?_, fun g => ?_, fun g => ?_⟩
  · have d : ContDiffAt ℝ ∞ (slice φ g) 1 := (valueAt g).contDiff.comp_contDiffAt 1 m.smooth
    exact (ContDiffAt.comp (g := slice φ g) (f := fun A => 1 + ofEntries A) 0 (by simpa using d.of_le ENat.LEInfty.out)
      (contDiffAt_const.add (ofEntries (F := F)).contDiff.contDiffAt)).congr_of_eventuallyEq (near_eq g)
  · have := congr($(m.centre σ) g)
    rw [← Matrix.sum_single_one] at this
    simp [lie_smooth m.smooth] at this ⊢; linear_combination this
  · have := congr($(m.casimir σ) g)
    simp [casimir_eq, quadratic, m.centre] at this
    simp only [lie_smooth m.smooth, lie_smooth (smooth_lie _ _ _), Fin.sum_univ_two]; linear_combination (this + φ g * sq) / 2

theorem exists_exponents (f : Eigenform F) :
    ∃ f' : Eigenform F, f'.level = f.level ∧ f'.α = f.α ∧ f'.β = f.β ∧ ∀ σ, ∃ s t, HasExponents f'.φ σ s t := by
  obtain ⟨R, φ, m, e, y, n⟩ := Vectors.exists_space f
  refine ⟨{ f with
    φ, ne_zero := fun z => n (by simp [show φ = 0 from DFunLike.coe_injective z]), continuous := φ.continuous, bounded := ⟨_, φ.norm_coe_le_norm⟩
    left := e.left, central := e.central, right := fun g k m => e.right g ((mem_congruence_iff f.level_ne_bot).2 m), hecke := e.hecke
    cuspidal := fun μ _ g => ?_ }, rfl, rfl, rfl, exists_hasExponents m⟩
  obtain ⟨ν, _, h⟩ := (Existence.periodic_of_left e.left g).exists_haar (φ.continuous.comp' (Matrix.GeneralLinearGroup.continuous_upperRightHom.mul_const g))
  rw [μ.isAddInvariant_eq_smul_of_compactSpace ν, integral_smul_nnreal_measure, h.trans (e.cuspidal g), smul_zero]

end FiniteCoverTheory.Forms
