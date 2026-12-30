import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertSteps
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5_x2
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

theorem conjMatrix_mul₅ {n : ℕ} (M N : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (M * N) = Q.entrywiseConjugate M * Q.entrywiseConjugate N := by
  unfold QL.entrywiseConjugate; exact Matrix.map_mul (f := (Q.σ : Q.x.K →+* Q.x.K))

theorem act_mul {n : ℕ} (s A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.act s (A * B) = Q.act (Q.act s A) B := by
  simp only [QL.act, Matrix.mul_inv_rev, conjMatrix_mul₅, Matrix.mul_assoc]

theorem σf (a : Q.y.K) : Q.σ (Q.e.f a) = Q.e.f a := (Q.fix _).2 ⟨a, rfl⟩

theorem σδ : Q.σ Q.δv = -Q.δv := by
  unfold QL.δv; rw [Q.ext, G.δσ, map_neg]

theorem conjMatrix_map_base {a b : Type} (A : Matrix a b Q.y.K) : Q.entrywiseConjugate (A.map Q.e.f) = A.map Q.e.f := by
  ext i j; simp [QL.entrywiseConjugate, σf]

theorem act_one_fix {n : ℕ} (C M : Matrix (Fin n) (Fin n) Q.x.K) (hC : Q.entrywiseConjugate C = C) (hu : IsUnit C.det) :
    Q.act 1 (C * M) = Q.act 1 M := by
  rw [act_mul]
  have : Q.act 1 C = 1 := by simp only [QL.act, Matrix.mul_one, hC, nonsing_inv_mul C hu]
  rw [this]

def StrictUpperOfCoordinates {r : ℕ} (b : Tri r → Q.y.K) : Matrix (Fin r) (Fin r) Q.y.K := of fun i j => if h : i < j then b ⟨(i, j), h⟩ else 0

theorem pureUnipotent_eq_one_add_smul {r : ℕ} (b : Tri r → Q.y.K) : Q.unipotentQuotientRepresentative b = 1 + Q.δv • (StrictUpperOfCoordinates Q b).map Q.e.f := by
  refine Matrix.ext fun i j => ?_
  simp only [QL.unipotentQuotientRepresentative, StrictUpperOfCoordinates, of_apply, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul, one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg h, zero_add]
    by_cases h' : i < j
    · rw [dif_pos h', dif_pos h']
    · rw [dif_neg h', dif_neg h', map_zero, mul_zero]

def eqv {n r : ℕ} (h : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))

@[simp] theorem eqv_inl {n r : ℕ} (h : r ≤ n) (i : Fin r) : ((eqv h) (Sum.inl i)).val = i.val := by simp [eqv]
@[simp] theorem eqv_inr {n r : ℕ} (h : r ≤ n) (i : Fin (n - r)) : ((eqv h) (Sum.inr i)).val = r + i.val := by simp [eqv]

def nl (n r : ℕ) (Z : Matrix (Fin (n - r)) (Fin r) Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i j =>
  if i = j then 1 else if h : r ≤ i.val ∧ j.val < r then Z ⟨i.val - r, by omega⟩ ⟨j.val, h.2⟩ else 0

theorem nl_submatrix_eq_fromBlocks {n r : ℕ} (h : r ≤ n) (Z : Matrix (Fin (n - r)) (Fin r) Q.x.K) :
    (nl Q n r Z).submatrix (eqv h) (eqv h) = fromBlocks 1 0 Z 1 := by
  ext (i | i) (j | j) : 2 <;> simp only [nl, submatrix_apply, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, one_apply, Matrix.zero_apply, Fin.ext_iff, eqv_inl, eqv_inr]
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs with h1 h2 <;> first | omega | (congr 1 <;> ext <;> simp)
  · split_ifs <;> first | rfl | omega

theorem ul_submatrix_eq_fromBlocks {n r : ℕ} (h : r ≤ n) (A : Matrix (Fin r) (Fin r) Q.x.K) :
    (Q.ul n A).submatrix (eqv h) (eqv h) = fromBlocks A 0 0 1 := by
  ext (i | i) (j | j) : 2 <;> simp only [QL.ul, submatrix_apply, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, one_apply, Matrix.zero_apply, Fin.ext_iff, eqv_inl, eqv_inr]
  · rw [dif_pos ⟨i.2, j.2⟩]
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega

theorem lowerRightUnipotent_eq_fromBlocks {n r : ℕ} (h : r ≤ n) (u : Tri (n - r) → Q.y.K) :
    (Q.lrU n r u).submatrix (eqv h) (eqv h) = fromBlocks 1 0 0 (Q.unipotentQuotientRepresentative u) := by
  ext (i | i) (j | j) : 2 <;> simp only [QL.lrU, QL.unipotentQuotientRepresentative, submatrix_apply, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, one_apply, Matrix.zero_apply, Fin.ext_iff, eqv_inl, eqv_inr]
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs with h1 h2 h3 h4 h5 <;> first | rfl | omega | skip
    all_goals (congr 3; apply congrArg u; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp)

theorem sub_inj {n r : ℕ} (h : r ≤ n) {M N : Matrix (Fin n) (Fin n) Q.x.K}
    (H : M.submatrix (eqv h) (eqv h) = N.submatrix (eqv h) (eqv h)) : M = N :=
  Matrix.ext fun i j => by simpa using congrFun (congrFun H ((eqv h).symm i)) ((eqv h).symm j)

theorem sub_mul' {n r : ℕ} (h : r ≤ n) (M N : Matrix (Fin n) (Fin n) Q.x.K) :
    (M * N).submatrix (eqv h) (eqv h) = M.submatrix (eqv h) (eqv h) * N.submatrix (eqv h) (eqv h) :=
  (Matrix.submatrix_mul_equiv M N _ (eqv h) _).symm

theorem lowerUnipotent_mul₂ {n r : ℕ} (h : r ≤ n) (Z Z' : Matrix (Fin (n - r)) (Fin r) Q.x.K) :
    nl Q n r Z * nl Q n r Z' = nl Q n r (Z + Z') := by
  apply sub_inj Q h
  rw [sub_mul', nl_submatrix_eq_fromBlocks, nl_submatrix_eq_fromBlocks, nl_submatrix_eq_fromBlocks, fromBlocks_multiply]
  simp [add_comm]

theorem conjMatrix_lowerUnipotent {n r : ℕ} (Z : Matrix (Fin (n - r)) (Fin r) Q.x.K) :
    Q.entrywiseConjugate (nl Q n r Z) = nl Q n r (Z.map Q.σ) := by
  refine Matrix.ext fun i j => ?_
  simp only [QL.entrywiseConjugate, nl, map_apply, of_apply]
  split_ifs <;> simp

theorem isUnit_det_nl {n r : ℕ} (h : r ≤ n) (Z : Matrix (Fin (n - r)) (Fin r) Q.x.K) : IsUnit (nl Q n r Z).det := by
  have e : nl Q n r Z * nl Q n r (-Z) = 1 := by
    rw [lowerUnipotent_mul₂ Q h, add_neg_cancel]
    apply sub_inj Q h
    rw [nl_submatrix_eq_fromBlocks]; simp
  exact isUnit_iff_exists_inv.2 ⟨_, by rw [← det_mul, e, det_one]⟩

theorem nl_inv_eq_nl_neg {n r : ℕ} (h : r ≤ n) (Z : Matrix (Fin (n - r)) (Fin r) Q.x.K) : (nl Q n r Z)⁻¹ = nl Q n r (-Z) := by
  refine inv_eq_left_inv ?_
  rw [lowerUnipotent_mul₂ Q h, neg_add_cancel]
  apply sub_inj Q h
  rw [nl_submatrix_eq_fromBlocks]; simp

theorem section_eq_lowerUnipotent {n r : ℕ} (X : Fin (n - r) → Fin r → Q.y.K) :
    Q.sX n r X = nl Q n r ((2 * Q.δv) • (Matrix.of X).map Q.e.f) := by
  refine Matrix.ext fun i j => ?_
  simp only [QL.sX, nl, of_apply, Matrix.smul_apply, map_apply, smul_eq_mul]

theorem section_eq_act_lowerUnipotent {n r : ℕ} (h : r ≤ n) (X : Fin (n - r) → Fin r → Q.y.K) :
    Q.sX n r X = Q.act 1 (nl Q n r ((-Q.δv) • (Matrix.of X).map Q.e.f)) := by
  rw [section_eq_lowerUnipotent, QL.act, Matrix.mul_one, nl_inv_eq_nl_neg Q h, conjMatrix_lowerUnipotent, lowerUnipotent_mul₂ Q h]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_mul, map_neg, σδ, σf]
  ring

theorem upperLeft_mul₂ {n r : ℕ} (h : r ≤ n) (A B : Matrix (Fin r) (Fin r) Q.x.K) : Q.ul n (A * B) = Q.ul n A * Q.ul n B := by
  apply sub_inj Q h
  rw [sub_mul', ul_submatrix_eq_fromBlocks, ul_submatrix_eq_fromBlocks, ul_submatrix_eq_fromBlocks, fromBlocks_multiply]
  simp

def perm {n r : ℕ} (h : r ≤ n) : Fin n ≃ Fin n where
  toFun c := ⟨if c.val < r then c.val + (n - r) else c.val - r, by split_ifs <;> omega⟩
  invFun i := ⟨if n - r ≤ i.val then i.val - (n - r) else i.val + r, by split_ifs <;> omega⟩
  left_inv c := by
    apply Fin.ext; dsimp only; split_ifs <;> omega
  right_inv i := by
    apply Fin.ext; dsimp only; split_ifs <;> omega

theorem weylElement_eq_permMatrix₂ {n r : ℕ} (h : r ≤ n) : Q.ww n r = ((perm h).symm.toPEquiv).toMatrix := by
  refine Matrix.ext fun i c => ?_
  rw [PEquiv.toMatrix_toPEquiv_eq, submatrix_apply, one_apply]
  simp only [QL.ww, of_apply, perm, Equiv.coe_fn_symm_mk, Fin.ext_iff, id, Fin.val_mk]
  split_ifs <;> first | rfl | omega

theorem mul_weylElement_eq_weylElement_mul_submatrix {n r : ℕ} (h : r ≤ n) (M : Matrix (Fin n) (Fin n) Q.x.K) :
    M * Q.ww n r = Q.ww n r * M.submatrix (perm h) (perm h) := by
  rw [weylElement_eq_permMatrix₂ Q h, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul, Equiv.symm_symm]
  ext i j : 2; simp

theorem act_one_weylElement_mul {n r : ℕ} (h : r ≤ n) (M : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.act 1 (Q.ww n r * M) = Q.act 1 M := by
  refine act_one_fix Q _ _ ?_ ?_
  · refine Matrix.ext fun i j => ?_
    simp only [QL.entrywiseConjugate, map_apply, QL.ww, of_apply]; split_ifs <;> simp
  · rw [weylElement_eq_permMatrix₂ Q h, det_permutation]; exact (Units.isUnit _).map (Int.castRingHom Q.x.K)

end ArtinGaloisProofs.a5_x2
