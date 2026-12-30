import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIdentity.UnipotentCoordinates
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5_x2
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

theorem exists_d : ∃ d : Q.y.K, Q.e.f d = Q.δv * Q.δv := (Q.fix _).1 (by rw [map_mul, σδ]; ring)
def dF : Q.y.K := (exists_d Q).choose
theorem map_discriminant_eq_delta_mul_self : Q.e.f (dF Q) = Q.δv * Q.δv := (exists_d Q).choose_spec

def QuotientOffDiagonalBlock {r s : ℕ} (b : Tri r → Q.y.K) (X : Matrix (Fin s) (Fin r) Q.y.K) : Matrix (Fin s) (Fin r) Q.y.K :=
  -(X * (1 - dF Q • (StrictUpperOfCoordinates Q b * StrictUpperOfCoordinates Q b)))

theorem Yv_map_eq_neg_mul {r s : ℕ} (b : Tri r → Q.y.K) (X : Matrix (Fin s) (Fin r) Q.y.K) :
    (QuotientOffDiagonalBlock Q b X).map Q.e.f = -(X.map Q.e.f * (1 - (Q.δv * Q.δv) • ((StrictUpperOfCoordinates Q b).map Q.e.f * (StrictUpperOfCoordinates Q b).map Q.e.f))) := by
  refine Matrix.ext fun i j => ?_
  simp only [QuotientOffDiagonalBlock, map_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    map_neg, map_sum, map_mul, map_sub, one_apply, map_discriminant_eq_delta_mul_self]
  congr 1; refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem blk_alg {r s : ℕ} (δ : Q.x.K) (X : Matrix (Fin s) (Fin r) Q.x.K) (N : Matrix (Fin r) (Fin r) Q.x.K) :
    ((δ * δ) • (X * N) + (-δ) • X) * (1 + δ • N) = δ • -(X * (1 - (δ * δ) • (N * N))) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.mul_sub, smul_add, smul_neg, smul_sub, smul_smul, Matrix.mul_assoc, neg_smul]
  module

def ConjugatedQuotientCoords {n r : ℕ} (h : r ≤ n) (b : Tri r → Q.y.K) (u : Tri (n - r) → Q.y.K) (X : Matrix (Fin (n - r)) (Fin r) Q.y.K) :
    Tri n → Q.y.K := fun p =>
  if h1 : n - r ≤ p.1.1.val then
    b ⟨(⟨p.1.1.val - (n - r), by omega⟩, ⟨p.1.2.val - (n - r), by omega⟩),
      Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 p.2; omega)⟩
  else if h2 : p.1.2.val < n - r then
    u ⟨(⟨p.1.1.val, by omega⟩, ⟨p.1.2.val, h2⟩), Fin.mk_lt_mk.2 (Fin.lt_def.1 p.2)⟩
  else QuotientOffDiagonalBlock Q b X ⟨p.1.1.val, by omega⟩ ⟨p.1.2.val - (n - r), by omega⟩

theorem perm_inl {n r : ℕ} (h : r ≤ n) (i : Fin r) : (perm h (eqv h (Sum.inl i))).val = i.val + (n - r) := by
  simp [perm]
theorem perm_inr {n r : ℕ} (h : r ≤ n) (i : Fin (n - r)) : (perm h (eqv h (Sum.inr i))).val = i.val := by
  simp [perm]

theorem Th_blocks {n r : ℕ} (h : r ≤ n) (b : Tri r → Q.y.K) (u : Tri (n - r) → Q.y.K)
    (X : Matrix (Fin (n - r)) (Fin r) Q.y.K) :
    ((Q.unipotentQuotientRepresentative (ConjugatedQuotientCoords Q h b u X)).submatrix (perm h) (perm h)).submatrix (eqv h) (eqv h) =
      fromBlocks (Q.unipotentQuotientRepresentative b) 0 (Q.δv • (QuotientOffDiagonalBlock Q b X).map Q.e.f) (Q.unipotentQuotientRepresentative u) := by
  ext (i | i) (j | j) : 2 <;>
    simp only [submatrix_apply, QL.unipotentQuotientRepresentative, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Fin.ext_iff, Fin.lt_def,
      perm_inl, perm_inr, ConjugatedQuotientCoords]
  · split_ifs <;> first | rfl | omega | (simp only [Nat.add_sub_cancel, Fin.eta])
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | omega | (simp only [Nat.add_sub_cancel, Fin.eta])
  · split_ifs <;> first | rfl | omega | (simp only [Nat.add_sub_cancel, Fin.eta])

theorem core {n r : ℕ} (h : r ≤ n) (b : Tri r → Q.y.K) (u : Tri (n - r) → Q.y.K)
    (X : Matrix (Fin (n - r)) (Fin r) Q.y.K) :
    (Q.unipotentQuotientRepresentative (ConjugatedQuotientCoords Q h b u X)).submatrix (perm h) (perm h) =
      nl Q n r ((Q.δv * Q.δv) • (X * StrictUpperOfCoordinates Q b).map Q.e.f) *
        (nl Q n r ((-Q.δv) • X.map Q.e.f) * (Q.lrU n r u * Q.ul n (Q.unipotentQuotientRepresentative b))) := by
  apply sub_inj Q h
  rw [Th_blocks, sub_mul', sub_mul', sub_mul', nl_submatrix_eq_fromBlocks, nl_submatrix_eq_fromBlocks, lowerRightUnipotent_eq_fromBlocks, ul_submatrix_eq_fromBlocks, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  rw [Yv_map_eq_neg_mul, ← blk_alg, pureUnipotent_eq_one_add_smul, Matrix.map_mul, Matrix.add_mul]

theorem conjMatrix_lowerUnipotent_of_fixed {n r : ℕ} (c : Q.x.K) (hc : Q.σ c = c) (M : Matrix (Fin (n - r)) (Fin r) Q.y.K) :
    Q.entrywiseConjugate (nl Q n r (c • M.map Q.e.f)) = nl Q n r (c • M.map Q.e.f) := by
  rw [conjMatrix_lowerUnipotent]; congr 1
  refine Matrix.ext fun i j => ?_
  simp [hc, σf]

theorem point {n r : ℕ} (h : r ≤ n) (b : Tri r → Q.y.K) (u : Tri (n - r) → Q.y.K) (X : Fin (n - r) → Fin r → Q.y.K)
    (g : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.act 1 (Q.unipotentQuotientRepresentative (ConjugatedQuotientCoords Q h b u (Matrix.of X)) * (Q.ww n r * Q.ul n g)) =
      Q.act (Q.sX n r X) (Q.lrU n r u * Q.ul n (Q.unipotentQuotientRepresentative b * g)) := by
  rw [← Matrix.mul_assoc, mul_weylElement_eq_weylElement_mul_submatrix Q h, Matrix.mul_assoc, act_one_weylElement_mul Q h, core, Matrix.mul_assoc,
    act_one_fix Q _ _ (conjMatrix_lowerUnipotent_of_fixed Q _ (by rw [map_mul, σδ]; ring) _) (isUnit_det_nl Q h _), section_eq_act_lowerUnipotent Q h, ← act_mul,
    upperLeft_mul₂ Q h]
  simp only [Matrix.mul_assoc]

end ArtinGaloisProofs.a5_x2
