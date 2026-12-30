import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.EmbeddingDeterminant

open RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof
open GeneralLinearForms.Proofs₂.TwistCentralCharacter

variable {k : Type} [Field k] [NumberField k]

def iv (v : Pl k) : v.adicCompletion k →ₙ+* Ad k :=
  { toFun := fun x => (0, RestrictedProduct.single (fun w : Pl k => w.adicCompletionIntegers k) v x)
    map_zero' := Prod.ext rfl (RestrictedProduct.single_zero ..)
    map_add' := fun x y => Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)
    map_mul' := fun x y => Prod.ext (mul_zero _).symm (by
      refine Eq.trans ?_ (RestrictedProduct.single_mul ..); rw [RestrictedProduct.single_eq_same]) }

theorem jFin_def (v : Pl k) {n : ℕ} (h : GL (Fin n) (v.adicCompletion k)) : finitePlaceEmbedding v h = emb (iv v) h := rfl

theorem partialScalar_val_eq_diagonal {A : Type} [CommRing A] {n : ℕ} (i : ℕ) (u : Aˣ) :
    ((blockScalarDiagonal i u : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = diagonal fun a => if a.val < i then (u : A) else 1 := rfl

theorem det_jFin (v : Pl k) {n : ℕ} (h : GL (Fin n) (v.adicCompletion k)) :
    ((GeneralLinearGroup.det (finitePlaceEmbedding v h) : (Ad k)ˣ) : Ad k) = 1 + iv v ((h : Matrix (Fin n) (Fin n) _).det - 1) := by
  rw [GeneralLinearGroup.val_det_apply, jFin_def, det_emb]

theorem part2 (v : Pl k) {n : ℕ} (h : GL (Fin n) (v.adicCompletion k)) :
    (blockScalarDiagonal 1 (GeneralLinearGroup.det (finitePlaceEmbedding v h)) : G k 1) = finitePlaceEmbedding v (blockScalarDiagonal 1 (GeneralLinearGroup.det h)) := by
  apply Units.ext; ext a b; fin_cases a; fin_cases b
  have e1 : ((blockScalarDiagonal 1 (GeneralLinearGroup.det (finitePlaceEmbedding v h)) : G k 1) : Matrix (Fin 1) (Fin 1) (Ad k)) 0 0 =
      ((GeneralLinearGroup.det (finitePlaceEmbedding v h) : (Ad k)ˣ) : Ad k) := by simp [blockScalarDiagonal]
  simp only [Fin.zero_eta, Fin.isValue]
  rw [e1, det_jFin, jFin_def, emb_val]
  simp [blockScalarDiagonal]

theorem part3 (v : Pl k) {n : ℕ} (t : (v.adicCompletion k)ˣ) :
    (finitePlaceEmbedding v (blockScalarDiagonal n t) : G k n) = blockScalarDiagonal n (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1)) := by
  have key : ((GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1) : (Ad k)ˣ) : Ad k) = 1 + iv v (t - 1) := by
    rw [det_jFin]; simp [blockScalarDiagonal, det_fin_one]
  apply Units.ext; ext a b
  rw [jFin_def, emb_val]
  rw [partialScalar_val_eq_diagonal (n := n) n (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1)), key]
  simp only [blockScalarDiagonal]
  by_cases hab : a = b
  · subst hab; simp [diagonal, one_apply]
  · simp [diagonal, one_apply, hab]

theorem main : GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility := by
  intro k _ _ n v
  exact ⟨unif_exists v, part2 v, part3 v, fun h hh => dia_det_mem_KO v 1 1 h hh, fun h hh => dia_det_mem_KO v n n h hh,
    fun φ t hφ g => part6 v φ t hφ g⟩

end GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof
