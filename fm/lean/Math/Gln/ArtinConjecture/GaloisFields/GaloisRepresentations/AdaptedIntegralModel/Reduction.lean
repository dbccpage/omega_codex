import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.MatricesNearIdentity
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
open AutomorphyLiftingStatement
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section resid
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def rd (x : Ql p) : kl p := if h : ‖x‖ ≤ 1 then IsLocalRing.residue (Ol p) ⟨x, mem_padicClosureIntegers_iff_norm_le_one₂.2 h⟩ else 0

theorem rd_coe₂ (o : Ol p) : rd (o : Ql p) = IsLocalRing.residue (Ol p) o := by
  rw [rd, dif_pos (mem_padicClosureIntegers_iff_norm_le_one₂.1 o.2)]

def toO (M : Matrix (Fin n) (Fin n) (Ql p)) (h : Int M) : Matrix (Fin n) (Fin n) (Ol p) :=
  fun i j => ⟨M i j, mem_padicClosureIntegers_iff_norm_le_one₂.2 (h i j)⟩

theorem toO_map_subtype (M : Matrix (Fin n) (Fin n) (Ql p)) (h : Int M) : (toO M h).map (Ol p).subtype = M := by
  ext i j; rfl

def rdM (M : Matrix (Fin n) (Fin n) (Ql p)) : Matrix (Fin n) (Fin n) (kl p) := M.map rd

theorem rdM_eq_map_residue (M : Matrix (Fin n) (Fin n) (Ql p)) (h : Int M) :
    rdM M = (toO M h).map (IsLocalRing.residue (Ol p)) := by
  ext i j
  rw [rdM, Matrix.map_apply, Matrix.map_apply]
  exact rd_coe₂ (toO M h i j)

theorem toO_mul {M N : Matrix (Fin n) (Fin n) (Ql p)} (hM : Int M) (hN : Int N) :
    toO (M * N) (hM.mul hN) = toO M hM * toO N hN := by
  apply Matrix.map_injective (f := (Ol p).subtype) Subtype.val_injective
  dsimp only
  rw [toO_map_subtype, Matrix.map_mul, toO_map_subtype, toO_map_subtype]

theorem rdM_mul {M N : Matrix (Fin n) (Fin n) (Ql p)} (hM : Int M) (hN : Int N) :
    rdM (M * N) = rdM M * rdM N := by
  rw [rdM_eq_map_residue _ (hM.mul hN), rdM_eq_map_residue _ hM, rdM_eq_map_residue _ hN, toO_mul hM hN, Matrix.map_mul]

theorem rdM_one : rdM (1 : Matrix (Fin n) (Fin n) (Ql p)) = 1 := by
  rw [rdM_eq_map_residue _ Int.one]
  have : toO (1 : Matrix (Fin n) (Fin n) (Ql p)) Int.one = 1 := by
    apply Matrix.map_injective (f := (Ol p).subtype) Subtype.val_injective
    dsimp only
    rw [toO_map_subtype, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [this, Matrix.map_one _ (map_zero _) (map_one _)]

theorem residue_sub_of_norm_le_one {x y : Ql p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : rd (x - y) = rd x - rd y := by
  have h : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rw [norm_neg]; exact hy))
  have e := rd_coe₂ (p := p) (⟨x, mem_padicClosureIntegers_iff_norm_le_one₂.2 hx⟩ - ⟨y, mem_padicClosureIntegers_iff_norm_le_one₂.2 hy⟩)
  rw [map_sub, ← rd_coe₂, ← rd_coe₂] at e
  exact e

theorem residue_eq_iff_norm_sub_lt_one₂ {x y : Ql p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : rd x = rd y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← residue_sub_of_norm_le_one hx hy]
  have h : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rw [norm_neg]; exact hy))
  have := LocalLiftingRing.res_iff (l := p) (x := ⟨x - y, mem_padicClosureIntegers_iff_norm_le_one₂.2 h⟩)
  rw [← rd_coe₂] at this
  exact this

theorem exists_rd_eq₂ (a : kl p) : ∃ x : Ql p, ‖x‖ ≤ 1 ∧ rd x = a := by
  obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective a
  exact ⟨o, mem_padicClosureIntegers_iff_norm_le_one₂.1 o.2, rd_coe₂ o⟩

theorem padicResidue_natCast₂ (m : ℕ) : rd (m : Ql p) = m := by
  have := rd_coe₂ (p := p) (m : Ol p)
  simpa using this

theorem rd_intCast_eq (m : ℤ) : rd (m : Ql p) = m := by
  have := rd_coe₂ (p := p) (m : Ol p)
  simpa using this

theorem nr_iff {M : Matrix (Fin n) (Fin n) (Ql p)} (h : Int M) : IsNearIdentity M ↔ rdM M = 1 := by
  constructor
  · intro hM
    ext i j
    simp only [rdM, Matrix.map_apply]
    have h1 : ‖(1 : Matrix (Fin n) (Fin n) (Ql p)) i j‖ ≤ 1 := Int.one i j
    have := (residue_eq_iff_norm_sub_lt_one₂ (h i j) h1).2 (by simpa [Matrix.sub_apply] using hM i j)
    rw [this]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq]; exact_mod_cast padicResidue_natCast₂ 1
    · simp only [Matrix.one_apply_ne hij]; exact_mod_cast padicResidue_natCast₂ 0
  · intro hM i j
    have h1 : ‖(1 : Matrix (Fin n) (Fin n) (Ql p)) i j‖ ≤ 1 := Int.one i j
    rw [Matrix.sub_apply, ← residue_eq_iff_norm_sub_lt_one₂ (h i j) h1]
    have e := congrFun (congrFun hM i) j
    simp only [rdM, Matrix.map_apply] at e
    rw [e]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq]; exact_mod_cast (padicResidue_natCast₂ 1).symm
    · simp only [Matrix.one_apply_ne hij]; exact_mod_cast (padicResidue_natCast₂ 0).symm

theorem rd_det_eq_det_rdM {M : Matrix (Fin n) (Fin n) (Ql p)} (h : Int M) : rd M.det = (rdM M).det := by
  rw [rdM_eq_map_residue _ h, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  conv_lhs => rw [← toO_map_subtype M h, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact rd_coe₂ _

theorem rd_charpoly_coeff {M : Matrix (Fin n) (Fin n) (Ql p)} (h : Int M) (i : ℕ) :
    rd (M.charpoly.coeff i) = (rdM M).charpoly.coeff i := by
  rw [rdM_eq_map_residue _ h, Matrix.charpoly_map, Polynomial.coeff_map]
  conv_lhs => rw [← toO_map_subtype M h, Matrix.charpoly_map, Polynomial.coeff_map]
  exact rd_coe₂ _

theorem charP_kl : CharP (kl p) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  have := padicResidue_natCast₂ (p := p) p
  rw [← this, rd, dif_pos LocalLiftingRing.norm_l.le]
  exact (LocalLiftingRing.res_iff).2 LocalLiftingRing.norm_l
end resid
end ArtinGaloisProofs.SchurConjugationElimination
