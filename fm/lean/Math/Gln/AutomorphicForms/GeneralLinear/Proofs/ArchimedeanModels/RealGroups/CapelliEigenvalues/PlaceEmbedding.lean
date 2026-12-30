import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.TransposeOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.MatrixEntries

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters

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

theorem map_matrixEmbedding_of_comp_eq_zero (h2 : ∀ t, π (e t) = 0) (y : GL (Fin n) R) : GeneralLinearGroup.map π (emb e y) = 1 := by
  apply Units.ext
  ext a b
  show π ((emb e y).val a b) = (1 : Matrix (Fin n) (Fin n) R) a b
  rw [emb_val]
  simp [Matrix.one_apply, h2, apply_ite π]

end abs

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def eA (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : 𝕜 →ₙ+* Ad k := infiniteInclusion.comp (A.s i)
def pA (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : Ad k →+* 𝕜 := ((Pi.evalRingHom (fun _ : ι => 𝕜) i).comp A.E.toRingHom).comp pinf

theorem archEmbedding_eq_matrixEmbedding (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x : GL (Fin n) 𝕜) : jA A i x = emb (eA A i) x := by
  apply Units.ext
  show (emb infiniteInclusion (emb (A.s i) x)).val = _
  rw [emb_val, emb_val, emb_val]
  ext a b
  simp [eA]

theorem archProjection_eq_map (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (g : G k n) : gA A i g = GeneralLinearGroup.map (pA A i) g := by
  apply Units.ext
  ext a b
  rfl

theorem infPart_infEmbedding_eq_self (x : EE k) : pinf (infiniteInclusion x) = x := by
  exact RingEquiv.apply_symm_apply (InfiniteAdeleRing.ringEquiv_mixedSpace k) x

theorem infEmbedding_mul_eq_infEmbedding (x : EE k) (a : Ad k) : infiniteInclusion x * a = infiniteInclusion (x * pinf a) := by
  apply Prod.ext
  · show (InfiniteAdeleRing.ringEquiv_mixedSpace k).symm x * a.1 =
      (InfiniteAdeleRing.ringEquiv_mixedSpace k).symm (x * (InfiniteAdeleRing.ringEquiv_mixedSpace k) a.1)
    rw [map_mul, RingEquiv.symm_apply_apply]
  · show 0 * a.2 = 0
    exact zero_mul _

theorem s_mul (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (t : 𝕜) (z : EE k) : A.s i t * z = A.s i (t * A.E z i) := by
  apply A.E.injective
  show A.E (A.E.symm (Pi.single i t) * z) = A.E (A.E.symm (Pi.single i (t * A.E z i)))
  rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  funext l
  by_cases h : l = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem archScalarEmbedding_mul (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (t : 𝕜) (a : Ad k) : eA A i t * a = eA A i (t * pA A i a) := by
  show infiniteInclusion (A.s i t) * a = infiniteInclusion (A.s i (t * A.E (pinf a) i))
  rw [infEmbedding_mul_eq_infEmbedding, s_mul]

theorem pA_eA_eq_ite (A : UniformInfinitePlaces k 𝕜 ι) (i l : ι) (t : 𝕜) : pA A i (eA A l t) = if l = i then t else 0 := by
  show A.E (pinf (infiniteInclusion (A.E.symm (Pi.single l t)))) i = _
  rw [infPart_infEmbedding_eq_self, RingEquiv.apply_symm_apply]
  split_ifs with h
  · subst h; simp
  · exact Pi.single_eq_of_ne (Ne.symm h) _

theorem comm_of (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (h : G k n) (hh : gA A i h = 1) (x : GL (Fin n) 𝕜) : h * jA A i x = jA A i x * h := by
  rw [archEmbedding_eq_matrixEmbedding]
  exact emb_comm _ (pA A i) (archScalarEmbedding_mul A i) h (by rw [← archProjection_eq_map]; exact hh) x

theorem archProjection_archEmbedding (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (y : GL (Fin n) 𝕜) : gA A i (jA A i y) = y := by
  rw [archProjection_eq_map, archEmbedding_eq_matrixEmbedding]
  exact map_emb _ _ (fun t => by rw [pA_eA_eq_ite, if_pos rfl]) y

theorem gA_jA_eq_one_of_ne (A : UniformInfinitePlaces k 𝕜 ι) {i l : ι} (h : l ≠ i) (y : GL (Fin n) 𝕜) : gA A i (jA A l y) = 1 := by
  rw [archProjection_eq_map, archEmbedding_eq_matrixEmbedding]
  exact map_matrixEmbedding_of_comp_eq_zero _ _ (fun t => by rw [pA_eA_eq_ite, if_neg h]) y

theorem jA_mul_comm_of_ne (A : UniformInfinitePlaces k 𝕜 ι) {i l : ι} (h : l ≠ i) (x y : GL (Fin n) 𝕜) : jA A l y * jA A i x = jA A i x * jA A l y :=
  comm_of A i _ (gA_jA_eq_one_of_ne A h y) x

theorem split (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (g' : G k n) : ∃ (y : GL (Fin n) 𝕜) (h : G k n), g' = h * jA A i y ∧ ∀ x, h * jA A i x = jA A i x * h := by
  refine ⟨gA A i g', g' * (jA A i (gA A i g'))⁻¹, by group, comm_of A i _ ?_⟩
  rw [map_mul, map_inv, archProjection_archEmbedding, mul_inv_cancel]

theorem continuous_placeInclusion_generalLinear (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : Continuous (A.infinitePlaceEmbedding₃ i : GL (Fin n) 𝕜 → GL (Fin n) (EE k)) :=
  GeneralLinearForms.Proofs₂.AdelicGroupComponents.cont_emb (A.s i) (A.conti.comp (by convert continuous_single (A := fun _ : ι => 𝕜) i))

end GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
