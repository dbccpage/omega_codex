import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.RieszSmoothing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CuspidalSubspaces.WhittakerTranslates

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityTransfer
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.WhittakerRays

section abs
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (e : R →ₙ+* S) (π : S →+* R)

theorem emb_val (x : GL (Fin n) R) : (emb e x).val = 1 + (x.val - 1).map e := rfl

theorem emb_comm (h1 : ∀ t a, e t * a = e (t * π a)) (h : GL (Fin n) S) (hh : GeneralLinearGroup.map π h = 1) (x : GL (Fin n) R) :
    h * emb e x = emb e x * h := by
  have hp : ∀ a b, π (h.val a b) = if a = b then 1 else 0 := fun a b => by
    have := congrArg (fun z : GL (Fin n) R => z.val a b) hh
    simpa [Matrix.one_apply] using this
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, emb_val, mul_add, add_mul, mul_one, one_mul]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, Matrix.map_apply]
  have l : ∀ c, h.val a c * e ((x.val - 1) c b) = if a = c then e ((x.val - 1) c b) else 0 := fun c => by
    rw [mul_comm, h1, hp]; split_ifs <;> simp
  have r : ∀ c, e ((x.val - 1) a c) * h.val c b = if c = b then e ((x.val - 1) a c) else 0 := fun c => by
    rw [h1, hp]; split_ifs <;> simp
  simp only [l, r, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem map_emb (h2 : ∀ t, π (e t) = t) (y : GL (Fin n) R) : GeneralLinearGroup.map π (emb e y) = y := by
  apply Units.ext
  ext a b
  show π ((emb e y).val a b) = y.val a b
  rw [emb_val]
  simp [Matrix.one_apply, h2, apply_ite π]

theorem map_matrixEmbedding_eq_one (h2 : ∀ t, π (e t) = 0) (y : GL (Fin n) R) : GeneralLinearGroup.map π (emb e y) = 1 := by
  apply Units.ext
  ext a b
  show π ((emb e y).val a b) = (1 : Matrix (Fin n) (Fin n) R) a b
  rw [emb_val]
  simp [Matrix.one_apply, h2, apply_ite π]

end abs

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
theorem infPart_infEmbedding (x : EE k) : pinf (infiniteInclusion x) = x := by
  exact RingEquiv.apply_symm_apply (InfiniteAdeleRing.ringEquiv_mixedSpace k) x

theorem infEmbedding_mul (x : EE k) (a : Ad k) : infiniteInclusion x * a = infiniteInclusion (x * pinf a) := by
  apply Prod.ext
  · show (InfiniteAdeleRing.ringEquiv_mixedSpace k).symm x * a.1 =
      (InfiniteAdeleRing.ringEquiv_mixedSpace k).symm (x * (InfiniteAdeleRing.ringEquiv_mixedSpace k) a.1)
    rw [map_mul, RingEquiv.symm_apply_apply]
  · show 0 * a.2 = 0
    exact zero_mul _

theorem ginf_jE_eq_self (x : GL (Fin n) (EE k)) : glInfiniteComponent (jE x : G k n) = x := map_emb infiniteInclusion pinf infPart_infEmbedding x

theorem mul_infGroupEmbedding_comm {h : G k n} (hh : glInfiniteComponent h = 1) (x : GL (Fin n) (EE k)) : h * jE x = jE x * h :=
  emb_comm infiniteInclusion pinf infEmbedding_mul h hh x

theorem placeProjection_placeInclusion (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x : GL (Fin n) 𝕜) : A.gI i (A.infinitePlaceEmbedding₃ i x) = x :=
  map_emb (A.s i) _ (fun t => by
    show A.E (A.E.symm (Pi.single i t)) i = t
    rw [RingEquiv.apply_symm_apply]; simp) x

theorem placeProjection_placeInclusion_of_ne (A : UniformInfinitePlaces k 𝕜 ι) {i j : ι} (h : j ≠ i) (x : GL (Fin n) 𝕜) : A.gI j (A.infinitePlaceEmbedding₃ i x) = 1 :=
  map_matrixEmbedding_eq_one (A.s i) _ (fun t => by
    show A.E (A.E.symm (Pi.single i t)) j = 0
    rw [RingEquiv.apply_symm_apply]; exact Pi.single_eq_of_ne h _) x

theorem IG_const_mul [MeasurableSpace 𝕜] (μ : Measure 𝕜) (K : ℂ) (H : GL (Fin n) 𝕜 → ℂ) :
    GeneralLinearIntegral μ (fun x => K * H x) = K * GeneralLinearIntegral μ H := by
  unfold GeneralLinearIntegral
  rw [← integral_const_mul]
  congr 1; funext z
  unfold ex0
  split_ifs <;> simp [mul_div_assoc]

end GeneralLinearForms.Proofs₂.AdmissibilityTransfer
