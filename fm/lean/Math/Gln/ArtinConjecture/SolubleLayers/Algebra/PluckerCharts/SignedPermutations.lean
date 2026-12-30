import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs
namespace ArtinSoluble.SignedPerm
open Charts Matrix
variable {ι κ R R' : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]

variable (R) in
def equiv (π : Equiv.Perm κ) (ε : κ → ℤˣ) : (κ → R) ≃ₗ[R] κ → R where
  toFun v k := ε k • v (π k)
  invFun v k := ε (π.symm k) • v (π.symm k)
  map_add' a b := by ext; simp
  map_smul' a b := by ext; simp [mul_smul_comm]
  left_inv v := by ext; simp [smul_smul]
  right_inv v := by ext; simp [smul_smul]

@[simp] lemma equiv_apply (π : Equiv.Perm κ) (ε : κ → ℤˣ) (v : κ → R) (k : κ) : equiv R π ε v k = ε k • v (π k) := rfl

def vec (π : Equiv.Perm κ) (ε : κ → ℤˣ) (w : (ι → κ) → R) (a : ι → κ) : R := (∏ i, ε (a i)) • w (π ∘ a)

lemma space_eq_span (w : (ι → κ) → R) :
    space w = ⨆ (a : ι → κ) (j : ι), Submodule.span R {fun k => w (Function.update a j k)} := by
  simp only [space, colSpan, Matrix.range_mulVecLin, Submodule.span_range_eq_iSup]; rfl

theorem space_unit_mul (u : Rˣ) (w : (ι → κ) → R) : space (fun a => u * w a) = space w := by
  simp only [space_eq_span]
  exact iSup_congr fun a => iSup_congr fun j => Submodule.span_singleton_smul_eq u.isUnit fun k => w (Function.update a j k)

theorem space_vec (π : Equiv.Perm κ) (ε : κ → ℤˣ) (w : (ι → κ) → R) :
    space (vec π ε w) = (space w).map (equiv R π ε).toLinearMap := by
  simp only [space_eq_span, Submodule.map_iSup, Submodule.map_span, Set.image_singleton]
  refine (π.surjective.comp_left (α := ι)).iSup_congr _ fun a => iSup_congr fun j => ?_
  rw [← Submodule.span_singleton_group_smul_eq R (∏ i ∈ Finset.univ.erase j, ε (a i))]
  congr 2; ext k
  simp only [vec, Function.comp_update, LinearEquiv.coe_coe, Pi.smul_apply, equiv_apply, smul_smul]
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem pluck_graph (πs πf : Equiv.Perm ι) (ε : ι ⊕ ι → ℤˣ) (G G' : Matrix ι ι R)
    (h : ∀ z w, G' z w = (ε (.inr z) : ℤ) * (ε (.inl w) : ℤ) * G (πf z) (πs w)) :
    ∃ u : ℤˣ, ∀ a, pluckerVector₂ (frame ∅ G') a = u • vec (πs.sumCongr πf) ε (pluckerVector₂ (frame ∅ G)) a := by
  refine ⟨Equiv.Perm.sign πs * ∏ w, ε (.inl w), fun a => ?_⟩
  have : (frame ∅ G').submatrix a id = diagonal (fun i => ((ε (a i) : ℤ) : R)) *
      ((frame ∅ G).submatrix (πs.sumCongr πf ∘ a) id).submatrix id πs * diagonal fun w => ((ε (.inl w) : ℤ) : R) := by
    ext i w
    simp only [mul_diagonal, diagonal_mul, submatrix_apply, id, Function.comp]
    rcases a i with z | z
    · by_cases hz : z = w
      · subst hz; rcases Int.units_eq_one_or (ε (.inl z)) with e | e <;> simp [frame, e]
      · simp [frame, hz]
    · simp [frame, h]; ring
  simp only [pluckerVector₂, vec]
  rw [this, det_mul, det_mul, det_permute', det_diagonal, det_diagonal]
  simp [Units.smul_def]; ring

end ArtinSoluble.SignedPerm
