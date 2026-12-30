import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinOperations.Restriction
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.RanksAndTraces
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Polynomial NumberField
noncomputable section
namespace ArtinGaloisProofs.ArtinFamilyOperations
open DworkFamily.St (Qb AbsGaloisRat Fld Gal)
open LocalCorrespondence (lf WD)

section units
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def kroneckerGL (a : GL ι ℂ) (b : GL κ ℂ) : GL (ι × κ) ℂ where
  val := Matrix.kroneckerMap (· * ·) a.val b.val
  inv := Matrix.kroneckerMap (· * ·) (a⁻¹).val (b⁻¹).val
  val_inv := by rw [← Matrix.mul_kronecker_mul, Units.mul_inv, Units.mul_inv, Matrix.one_kronecker_one]
  inv_val := by rw [← Matrix.mul_kronecker_mul, Units.inv_mul, Units.inv_mul, Matrix.one_kronecker_one]

theorem kroneckerGL_mul (a a' : GL ι ℂ) (b b' : GL κ ℂ) : kroneckerGL (a * a') (b * b') = kroneckerGL a b * kroneckerGL a' b' :=
  Units.ext (by simp [kroneckerGL, Matrix.mul_kronecker_mul])

def blockU (a : GL ι ℂ) (b : GL κ ℂ) : GL (ι ⊕ κ) ℂ where
  val := Matrix.fromBlocks a.val 0 0 b.val
  inv := Matrix.fromBlocks (a⁻¹).val 0 0 (b⁻¹).val
  val_inv := by rw [Matrix.fromBlocks_multiply]; simp
  inv_val := by rw [Matrix.fromBlocks_multiply]; simp

theorem blockU_mul (a a' : GL ι ℂ) (b b' : GL κ ℂ) : blockU (a * a') (b * b') = blockU a b * blockU a' b' :=
  Units.ext (by simp [blockU, Matrix.fromBlocks_multiply])

def reU (e : ι ≃ κ) : GL ι ℂ →* GL κ ℂ := Units.map (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv.toMonoidHom

theorem val_reindex_generalLinear (e : ι ≃ κ) (a : GL ι ℂ) : (reU e a).val = Matrix.reindex e e a.val := by
  simp [reU]

theorem trace_roots (M : Matrix ι ι ℂ) : M.trace = M.charpoly.roots.sum :=
  Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)

theorem trace_reindex (e : ι ≃ κ) (M : Matrix ι ι ℂ) : (Matrix.reindex e e M).trace = M.trace := by
  rw [trace_roots, trace_roots, Matrix.charpoly_reindex]

theorem roots_block (M : Matrix ι ι ℂ) (M' : Matrix κ κ ℂ) :
    (Matrix.fromBlocks M 0 0 M').charpoly.roots = M.charpoly.roots + M'.charpoly.roots := by
  rw [Matrix.charpoly_fromBlocks_zero₁₂, roots_mul]
  exact ((Matrix.charpoly_monic M).mul (Matrix.charpoly_monic M')).ne_zero

theorem cont_entry {S : Set AbsGaloisRat} {G : AbsGaloisRat → Matrix ι κ ℂ} (h : ContinuousOn G S) (a : ι) (b : κ) :
    ContinuousOn (fun g => G g a b) S :=
  (continuous_apply b).comp_continuousOn ((continuous_apply a).comp_continuousOn h)

theorem cont_kron {S : Set AbsGaloisRat} {G : AbsGaloisRat → Matrix ι ι ℂ} {G' : AbsGaloisRat → Matrix κ κ ℂ} (h : ContinuousOn G S)
    (h' : ContinuousOn G' S) : ContinuousOn (fun g => Matrix.kroneckerMap (· * ·) (G g) (G' g)) S :=
  continuousOn_pi.2 fun p => continuousOn_pi.2 fun q => (cont_entry h p.1 q.1).mul (cont_entry h' p.2 q.2)

theorem cont_re {S : Set AbsGaloisRat} {N : ℕ} (e : ι ≃ Fin N) {G : AbsGaloisRat → Matrix ι ι ℂ} (h : ContinuousOn G S) :
    ContinuousOn (fun g => Matrix.reindex e e (G g)) S :=
  (continuous_id.matrix_reindex e e).comp_continuousOn h
end units

section art
variable {F : Fld} {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ}

theorem rho_one (hρ : ArtinGalois.Aut.ArtinRep F ρ) : ρ 1 = 1 := by
  have := hρ.1 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at this
  have h2 : ρ 1 * ρ 1 = ρ 1 * 1 := by rw [← this, mul_one]
  exact (mul_left_cancel h2)

theorem cc_sq {c : AbsGaloisRat} {j : Qb →+* ℂ} (hcj : ∀ z, j (c z) = star (j z)) : c * c = 1 :=
  AlgEquiv.ext fun z => j.injective (by rw [AlgEquiv.mul_apply, hcj, hcj, star_star]; rfl)

theorem rho_inv (hρ : ArtinGalois.Aut.ArtinRep F ρ) {c : AbsGaloisRat} (hc : c ∈ Gal F) {j : Qb →+* ℂ}
    (hcj : ∀ z, j (c z) = star (j z)) : (ρ c).val * (ρ c).val = 1 := by
  rw [← Units.val_mul, ← hρ.1 c hc c hc, cc_sq hcj, rho_one hρ]; rfl
end art

theorem tensor_real_sign_parameter (S T : Multiset ℂ) (hS : ∀ z ∈ S, z = 1 ∨ z = -1) (hT : ∀ z ∈ T, z = 1 ∨ z = -1) :
    ArtinGalois.Par.tensorReal (S.map f0) (T.map f0) = (S.bind fun z => T.map (z * ·)).map f0 := by
  show ((S.map f0).bind fun (a : SymmetricPowerDeduction.RI × ℝ) => (T.map f0).bind fun (b : SymmetricPowerDeduction.RI × ℝ) =>
    (SymmetricPowerDeduction.RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)) = _
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun z hz => ?_
  rw [Multiset.bind_map, Multiset.map_map, ← Multiset.bind_singleton]
  refine Multiset.bind_congr fun z' hz' => ?_
  rcases hS z hz with rfl | rfl <;> rcases hT z' hz' with rfl | rfl <;>
    simp [f0, WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition] <;> norm_num

theorem bind_mul_eq_one_or_neg_one (S T : Multiset ℂ) (hS : ∀ z ∈ S, z = 1 ∨ z = -1) (hT : ∀ z ∈ T, z = 1 ∨ z = -1) :
    ∀ z ∈ S.bind (fun z => T.map (z * ·)), z = 1 ∨ z = -1 := by
  intro z hz
  simp only [Multiset.mem_bind, Multiset.mem_map] at hz
  obtain ⟨a, ha, b, hb, rfl⟩ := hz
  rcases hS a ha with rfl | rfl <;> rcases hT b hb with rfl | rfl <;> norm_num

theorem prod_card (S T : Multiset ℂ) : (S.bind fun z => T.map (z * ·)).card = S.card * T.card := by
  rw [Multiset.card_bind]; simp [Multiset.map_const', Multiset.sum_replicate]

theorem prod_sum (S T : Multiset ℂ) : (S.bind fun z => T.map (z * ·)).sum = S.sum * T.sum := by
  rw [Multiset.sum_bind]
  have : ∀ z, (T.map (z * ·)).sum = z * T.sum := fun z => by rw [Multiset.sum_map_mul_left, Multiset.map_id']
  simp_rw [this]
  rw [Multiset.sum_map_mul_right, Multiset.map_id']

end ArtinGaloisProofs.ArtinFamilyOperations
